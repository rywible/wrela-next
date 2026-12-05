use super::compile::push_build;
use super::isa::*;
use super::regalloc::alloc_regs_with_pins;
use crate::ValueId;
use std::collections::HashSet;

/// Compiles a composite distance `BuildOp` DAG (`eff_keep == 1`) with `>= 4` bounded `MIN`/`SMIN`
/// children into a live hierarchical SAH BVH Tape v3 stream with `SKIP_IF_GT` headers!
pub(super) fn try_emit_bvh_tape_v3(
    live_ops: &[BuildOp],
    max_regs: u32,
) -> Option<(Vec<(u32, u32)>, Vec<(u32, ValueId)>, u32, u32, bool)> {
    use crate::tape::bvh::{
        BvhDagOp, BvhLeaf, MIN_BVH_CHILDREN, SahBvhNode, build_sah_bvh,
        emit_aabb_lower_bound_insts, infer_dag_bounds, pack_skip_if_gt,
    };
    let n = live_ops.len();
    if n < 64 {
        return None;
    }
    // Count uses across the entire DAG first.
    let root = (n - 1) as u32;
    let mut uses = vec![0u32; n];
    uses[root as usize] = 1;
    for op in live_ops {
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < n { uses[(op.a as usize) + off] += 1; }
                if is_two_vectors(op.code) && (op.b as usize) + off < n { uses[(op.b as usize) + off] += 1; }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < n { uses[(op.a as usize) + off] += 1; }
                if ar >= 2 && (op.b as usize) + off < n { uses[(op.b as usize) + off] += 1; }
                if op.code == IMAD && (op.t as usize) + off < n { uses[(op.t as usize) + off] += 1; }
            }
        } else {
            if ar >= 1 && (op.a as usize) < n { uses[op.a as usize] += 1; }
            if ar >= 2 && (op.b as usize) < n { uses[op.b as usize] += 1; }
            if ar == 3 && (op.t as usize) < n { uses[op.t as usize] += 1; }
        }
    }

    // Flatten a `MIN` / `SMIN` spine into ordered children `(node, blend_k)`.
    fn collect_cluster(
        ops: &[BuildOp],
        uses: &[u32],
        node: u32,
        is_root: bool,
        out: &mut Vec<(u32, f32)>,
        spine: &mut Vec<usize>,
    ) {
        let op = ops[node as usize];
        if (is_root || uses[node as usize] == 1)
            && (op.code == MIN || (op.code == SMIN && op.c.as_const().is_some()))
        {
            spine.push(node as usize);
            let k = if op.code == SMIN {
                f32::from_bits(op.c.const_or_zero().to_bits() & 0x7FFF_FFFE).max(0.0)
            } else {
                0.0
            };
            collect_cluster(ops, uses, op.a, false, out, spine);
            let before = out.len();
            collect_cluster(ops, uses, op.b, false, out, spine);
            for item in &mut out[before..] {
                item.1 = item.1.max(k);
            }
        } else {
            out.push((node, 0.0));
        }
    }

    // Unwrap outer `Matter::far_at` / `safe_masked_at` shell:
    //   `max(clamp(d_cluster, -scope, scope) * inv_steep, out_sphere)`
    // using a tiny BFS over wrapper ops (`COPY`, `ADD_C`, `MUL_C`, `MAX`, `MIN`, `MUL`, `SELECT`)
    // so we NEVER accidentally chase the later-emitted `out_sphere` instead of the geometry!
    let mut best_cluster: Vec<(u32, f32)> = Vec::new();
    let mut best_spine: Vec<usize> = Vec::new();
    let mut cluster_root = root;
    let mut bfs = std::collections::VecDeque::new();
    let mut bfs_seen: HashSet<u32> = HashSet::new();
    bfs.push_back(root);
    bfs_seen.insert(root);
    let mut steps = 0usize;
    while let Some(cur) = bfs.pop_front() {
        if steps >= 32 {
            break;
        }
        steps += 1;
        let mut c_try: Vec<(u32, f32)> = Vec::new();
        let mut s_try: Vec<usize> = Vec::new();
        collect_cluster(live_ops, &uses, cur, true, &mut c_try, &mut s_try);
        if c_try.len() >= MIN_BVH_CHILDREN && c_try.len() > best_cluster.len() {
            best_cluster = c_try;
            best_spine = s_try;
            cluster_root = cur;
            continue;
        }
        let op = live_ops[cur as usize];
        let mut push_cand = |idx: u32| {
            if (idx as usize) < n && bfs_seen.insert(idx) {
                bfs.push_back(idx);
            }
        };
        match op.code {
            COPY | ADD_C | MUL_C => push_cand(op.a),
            MAX | MIN | MUL => {
                push_cand(op.a);
                push_cand(op.b);
            }
            SELECT => {
                push_cand(op.b);
                push_cand(op.t);
            }
            _ => {}
        }
    }
    let cluster = best_cluster;
    let spine_nodes = best_spine;
    if cluster.len() < MIN_BVH_CHILDREN {
        return None;
    }
    let mut is_spine = vec![false; n];
    for &sn in &spine_nodes {
        is_spine[sn] = true;
    }
    // Find all post-cluster nodes reachable from `root` without crossing `cluster_root` into the cluster.
    let mut post_reach = vec![false; n];
    let mut post_stack = vec![root as usize];
    while let Some(u) = post_stack.pop() {
        if u == cluster_root as usize || post_reach[u] {
            continue;
        }
        post_reach[u] = true;
        let op = live_ops[u];
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < n { post_stack.push((op.a as usize) + off); }
                if is_two_vectors(op.code) && (op.b as usize) + off < n { post_stack.push((op.b as usize) + off); }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < n { post_stack.push((op.a as usize) + off); }
                if ar >= 2 && (op.b as usize) + off < n { post_stack.push((op.b as usize) + off); }
                if op.code == IMAD && (op.t as usize) + off < n { post_stack.push((op.t as usize) + off); }
            }
        } else {
            if ar >= 1 && (op.a as usize) < n { post_stack.push(op.a as usize); }
            if ar >= 2 && (op.b as usize) < n { post_stack.push(op.b as usize); }
            if ar == 3 && (op.t as usize) < n { post_stack.push(op.t as usize); }
        }
    }
    // Any `post_reach` node that depends (directly or transitively) on `cluster_root` runs AFTER
    // the BVH; all other `post_reach` nodes (like `out_sphere`, `scope`, `inv_steep`) are marked
    // shared so they run cleanly in the preamble!
    let mut depends_on_cluster = vec![false; n];
    depends_on_cluster[cluster_root as usize] = true;
    for u in 0..n {
        if !post_reach[u] {
            continue;
        }
        let op = live_ops[u];
        let ar = op_arity(op.code);
        let dep = (ar >= 1 && (op.a as usize) < n && depends_on_cluster[op.a as usize])
            || (ar >= 2 && (op.b as usize) < n && depends_on_cluster[op.b as usize])
            || (ar == 3 && (op.t as usize) < n && depends_on_cluster[op.t as usize]);
        if dep {
            depends_on_cluster[u] = true;
        }
    }
    // Never allow a post-tail node to depend on an interior spine node other than `cluster_root`.
    for u in 0..n {
        if post_reach[u] && is_spine[u] {
            return None;
        }
    }
    if cluster.len() < MIN_BVH_CHILDREN {
        return None;
    }

    // Infer exact sound 3D Chebyshev AABB lower bounds on all DAG nodes.
    let dag_view: Vec<BvhDagOp> = live_ops
        .iter()
        .map(|op| BvhDagOp { code: op.code, a: op.a, b: op.b, t: op.t, const_f32: op.c.as_const() })
        .collect();
    let bounds = infer_dag_bounds(&dag_view);

    // Compute reachable node bitset / count per child to separate `shared` preamble vs `exclusive` subgraphs.
    let num_c = cluster.len();
    let mut reach_count = vec![0u32; n];
    let mut reach_owner = vec![u32::MAX; n];
    let mut visited = vec![0u32; n];
    let mut stack: Vec<usize> = Vec::with_capacity(256);
    for (ci, &(cnode, _)) in cluster.iter().enumerate() {
        let tag = (ci + 1) as u32;
        stack.clear();
        stack.push(cnode as usize);
        while let Some(u) = stack.pop() {
            if visited[u] == tag {
                continue;
            }
            visited[u] = tag;
            reach_count[u] += 1;
            reach_owner[u] = ci as u32;
            let op = live_ops[u];
            let ar = op_arity(op.code);
            if is_vector_op(op.code) {
                for off in 0..3 {
                    if (op.a as usize) + off < n { stack.push((op.a as usize) + off); }
                    if is_two_vectors(op.code) && (op.b as usize) + off < n { stack.push((op.b as usize) + off); }
                }
            } else if is_pair_op(op.code) {
                for off in 0..2 {
                    if (op.a as usize) + off < n { stack.push((op.a as usize) + off); }
                    if ar >= 2 && (op.b as usize) + off < n { stack.push((op.b as usize) + off); }
                    if op.code == IMAD && (op.t as usize) + off < n { stack.push((op.t as usize) + off); }
                }
            } else {
                if ar >= 1 && (op.a as usize) < n { stack.push(op.a as usize); }
                if ar >= 2 && (op.b as usize) < n { stack.push(op.b as usize); }
                if ar == 3 && (op.t as usize) < n { stack.push(op.t as usize); }
            }
        }
    }

    // Any node shared by >= 2 children OR needed by the post-cluster wrapper (`out_sphere`, `scope`,
    // `inv_steep`) is placed in `shared`; propagate sharedness to its dependencies.
    let mut is_shared = vec![false; n];
    for u in 0..n {
        if reach_count[u] >= 2 || (post_reach[u] && !depends_on_cluster[u]) {
            is_shared[u] = true;
        }
    }
    for u in (0..n).rev() {
        if !is_shared[u] {
            continue;
        }
        let op = live_ops[u];
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < n { is_shared[(op.a as usize) + off] = true; }
                if is_two_vectors(op.code) && (op.b as usize) + off < n { is_shared[(op.b as usize) + off] = true; }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < n { is_shared[(op.a as usize) + off] = true; }
                if ar >= 2 && (op.b as usize) + off < n { is_shared[(op.b as usize) + off] = true; }
                if op.code == IMAD && (op.t as usize) + off < n { is_shared[(op.t as usize) + off] = true; }
            }
        } else {
            if ar >= 1 && (op.a as usize) < n { is_shared[op.a as usize] = true; }
            if ar >= 2 && (op.b as usize) < n { is_shared[op.b as usize] = true; }
            if ar == 3 && (op.t as usize) < n { is_shared[op.t as usize] = true; }
        }
    }

    // Collect exclusive nodes per child and identify bounded vs unbounded children.
    let mut excl_nodes: Vec<Vec<usize>> = vec![Vec::new(); num_c];
    for u in 0..n {
        if reach_count[u] == 1 && !is_shared[u] {
            excl_nodes[reach_owner[u] as usize].push(u);
        }
    }
    let mut bounded_leaves: Vec<BvhLeaf> = Vec::new();
    let mut unbounded_children: Vec<usize> = Vec::new();
    for (ci, &(cnode, bk)) in cluster.iter().enumerate() {
        if let Some(aabb) = bounds[cnode as usize]
            && excl_nodes[ci].len() >= 10
        {
            bounded_leaves.push(BvhLeaf { node: ci as u32, aabb, blend_k: bk });
        } else {
            unbounded_children.push(ci);
        }
    }
    if bounded_leaves.len() < MIN_BVH_CHILDREN {
        return None;
    }

    // Build shared preamble: always starts with raw `X(0), Y(0), Z(0)` in regs `0, 1, 2` for BVH tests.
    let mut pre_ops: Vec<BuildOp> = Vec::new();
    let rx_pre = push_build(&mut pre_ops, X, 0, 0, 0, ConstOrCap::Const(0.0));
    let ry_pre = push_build(&mut pre_ops, Y, 0, 0, 0, ConstOrCap::Const(0.0));
    let rz_pre = push_build(&mut pre_ops, Z, 0, 0, 0, ConstOrCap::Const(0.0));
    let mut global_to_pre = vec![u32::MAX; n];
    for u in 0..n {
        if is_shared[u] {
            let op = live_ops[u];
            let ar = op_arity(op.code);
            let na = if ar >= 1 && (op.a as usize) < n { global_to_pre[op.a as usize] } else { op.a };
            let nb = if ar >= 2 && (op.b as usize) < n { global_to_pre[op.b as usize] } else { op.b };
            let nt = if ar == 3 && (op.t as usize) < n { global_to_pre[op.t as usize] } else { op.t };
            if (ar >= 1 && na == u32::MAX) || (ar >= 2 && nb == u32::MAX) || (ar == 3 && nt == u32::MAX) {
                return None;
            }
            if is_vector_op(op.code)
                && ((op.a as usize) + 2 >= n
                    || global_to_pre[op.a as usize + 1] != na + 1
                    || global_to_pre[op.a as usize + 2] != na + 2)
            {
                return None;
            }
            if is_two_vectors(op.code)
                && ((op.b as usize) + 2 >= n
                    || global_to_pre[op.b as usize + 1] != nb + 1
                    || global_to_pre[op.b as usize + 2] != nb + 2)
            {
                return None;
            }
            if is_pair_op(op.code)
                && ((op.a as usize) + 1 >= n || global_to_pre[op.a as usize + 1] != na + 1)
            {
                return None;
            }
            global_to_pre[u] = push_build(&mut pre_ops, op.code, na, nb, nt, op.c);
        }
    }
    // Pin `rx_pre, ry_pre, rz_pre` + any shared node referenced by any child so their registers
    // remain live across the entire BVH!
    let mut pre_pinned = vec![false; pre_ops.len()];
    pre_pinned[rx_pre as usize] = true;
    pre_pinned[ry_pre as usize] = true;
    pre_pinned[rz_pre as usize] = true;
    for u in 0..n {
        if !is_shared[u] && reach_count[u] == 1 {
            let op = live_ops[u];
            let ar = op_arity(op.code);
            let mut mark = |dep: usize| {
                if dep < n && is_shared[dep] {
                    pre_pinned[global_to_pre[dep] as usize] = true;
                }
            };
            if is_vector_op(op.code) {
                for off in 0..3 {
                    mark(op.a as usize + off);
                    if is_two_vectors(op.code) { mark(op.b as usize + off); }
                }
            } else if is_pair_op(op.code) {
                for off in 0..2 {
                    mark(op.a as usize + off);
                    if ar >= 2 { mark(op.b as usize + off); }
                    if op.code == IMAD { mark(op.t as usize + off); }
                }
            } else {
                if ar >= 1 { mark(op.a as usize); }
                if ar >= 2 { mark(op.b as usize); }
                if ar == 3 { mark(op.t as usize); }
            }
        }
    }
    for &(cnode, _) in &cluster {
        if is_shared[cnode as usize] {
            pre_pinned[global_to_pre[cnode as usize] as usize] = true;
        }
    }
    // Pin any preamble node read by post-cluster tail ops (`out_sphere`, `scope`, `inv_steep`).
    for u in 0..n {
        if post_reach[u] && depends_on_cluster[u] {
            let op = live_ops[u];
            let ar = op_arity(op.code);
            if ar >= 1 && (op.a as usize) < n && is_shared[op.a as usize] {
                pre_pinned[global_to_pre[op.a as usize] as usize] = true;
            }
            if ar >= 2 && (op.b as usize) < n && is_shared[op.b as usize] {
                pre_pinned[global_to_pre[op.b as usize] as usize] = true;
            }
            if ar == 3 && (op.t as usize) < n && is_shared[op.t as usize] {
                pre_pinned[global_to_pre[op.t as usize] as usize] = true;
            }
        }
    }
    // Allocate preamble registers (marking every pinned node live until end of preamble).
    let (pre_phys, pre_peak) = alloc_regs_with_pins(&pre_ops, &pre_pinned, max_regs)?;
    let rx = pre_phys[rx_pre as usize];
    let ry = pre_phys[ry_pre as usize];
    let rz = pre_phys[rz_pre as usize];
    let best_reg = pre_peak;
    let bvh_tmp = pre_peak + 1;
    let bvh_acc = pre_peak + 2;
    let child_base_reg = pre_peak + 3;
    if child_base_reg + 16 >= max_regs {
        return None;
    }

    // Helper: compile one child `ci`'s exclusive subgraph into packed instructions using regs
    // `[child_base_reg .. max_regs)` and returning `(insts, cap_patches, child_out_reg, child_peak)`.
    let compile_child = |ci: usize| -> Option<(Vec<(u32, u32)>, Vec<(u32, ValueId)>, u32, u32)> {
        let cnode = cluster[ci].0 as usize;
        if is_shared[cnode] {
            let reg = pre_phys[global_to_pre[cnode] as usize];
            return Some((Vec::new(), Vec::new(), reg, 0));
        }
        let ex = &excl_nodes[ci];
        let mut local_idx = vec![u32::MAX; n];
        for (li, &u) in ex.iter().enumerate() {
            local_idx[u] = li as u32;
        }
        // Build local `BuildOp`s where shared refs stay flagged via `SENTINEL` and resolved after regalloc.
        let mut local_ops: Vec<BuildOp> = Vec::with_capacity(ex.len());
        let mut ext_a: Vec<Option<u32>> = vec![None; ex.len()];
        let mut ext_b: Vec<Option<u32>> = vec![None; ex.len()];
        let mut ext_t: Vec<Option<u32>> = vec![None; ex.len()];
        for (li, &u) in ex.iter().enumerate() {
            let op = live_ops[u];
            let ar = op_arity(op.code);
            let map_dep = |dep: u32, ext_slot: &mut Option<u32>| -> Option<u32> {
                let du = dep as usize;
                if du >= n {
                    return Some(dep);
                }
                if is_shared[du] {
                    *ext_slot = Some(pre_phys[global_to_pre[du] as usize]);
                    Some(u32::MAX)
                } else {
                    let l = local_idx[du];
                    if l == u32::MAX { None } else { Some(l) }
                }
            };
            // Vector/pair operands reading from shared preamble must stay contiguous in `pre_phys`;
            // verify contiguity if shared.
            let la = if ar >= 1 { map_dep(op.a, &mut ext_a[li])? } else { op.a };
            let lb = if ar >= 2 { map_dep(op.b, &mut ext_b[li])? } else { op.b };
            let lt = if ar == 3 { map_dep(op.t, &mut ext_t[li])? } else { op.t };
            if is_vector_op(op.code) {
                if ext_a[li].is_some() {
                    let p0 = pre_phys[global_to_pre[op.a as usize] as usize];
                    let p1 = pre_phys[global_to_pre[op.a as usize + 1] as usize];
                    let p2 = pre_phys[global_to_pre[op.a as usize + 2] as usize];
                    if p1 != p0 + 1 || p2 != p0 + 2 {
                        return None;
                    }
                } else if (op.a as usize) + 2 >= n
                    || local_idx[op.a as usize + 1] != la + 1
                    || local_idx[op.a as usize + 2] != la + 2
                {
                    return None;
                }
            }
            if is_two_vectors(op.code) {
                if ext_b[li].is_some() {
                    let p0 = pre_phys[global_to_pre[op.b as usize] as usize];
                    let p1 = pre_phys[global_to_pre[op.b as usize + 1] as usize];
                    let p2 = pre_phys[global_to_pre[op.b as usize + 2] as usize];
                    if p1 != p0 + 1 || p2 != p0 + 2 {
                        return None;
                    }
                } else if (op.b as usize) + 2 >= n
                    || local_idx[op.b as usize + 1] != lb + 1
                    || local_idx[op.b as usize + 2] != lb + 2
                {
                    return None;
                }
            }
            if is_pair_op(op.code) {
                if ext_a[li].is_some() || ext_b[li].is_some() || ext_t[li].is_some() {
                    return None;
                }
                if (op.a as usize) + 1 >= n || local_idx[op.a as usize + 1] != la + 1 {
                    return None;
                }
                if ar >= 2 && ((op.b as usize) + 1 >= n || local_idx[op.b as usize + 1] != lb + 1) {
                    return None;
                }
                if op.code == IMAD && ((op.t as usize) + 1 >= n || local_idx[op.t as usize + 1] != lt + 1) {
                    return None;
                }
            }
            local_ops.push(BuildOp { code: op.code, a: la, b: lb, t: lt, c: op.c });
        }
        let avail = max_regs.saturating_sub(child_base_reg);
        let out_li = local_idx[cnode];
        if out_li == u32::MAX {
            return None;
        }
        let mut pins = vec![false; local_ops.len()];
        pins[out_li as usize] = true;
        let (lphys, lpeak) = alloc_regs_with_pins(&local_ops, &pins, avail)?;
        let mut insts = Vec::with_capacity(local_ops.len());
        let mut patches = Vec::new();
        for (li, &op) in local_ops.iter().enumerate() {
            let ar = op_arity(op.code);
            let dst = child_base_reg + lphys[li];
            let pa = if ar >= 1 { ext_a[li].unwrap_or_else(|| child_base_reg + lphys[op.a as usize]) } else { 0 };
            let pb = if ar >= 2 { ext_b[li].unwrap_or_else(|| child_base_reg + lphys[op.b as usize]) } else { 0 };
            let pt = if ar == 3 { ext_t[li].unwrap_or_else(|| child_base_reg + lphys[op.t as usize]) } else { 0 };
            if let ConstOrCap::Cap(vid) = op.c {
                patches.push((insts.len() as u32, vid));
            }
            insts.push(pack_inst64_v3(op, dst, pa, pb, pt));
        }
        Some((insts, patches, child_base_reg + lphys[out_li as usize], lpeak))
    };

    // Pre-compile every child cleanly so we know exact sizes and peak registers.
    let mut compiled_children: Vec<(Vec<(u32, u32)>, Vec<(u32, ValueId)>, u32)> = Vec::with_capacity(num_c);
    let mut max_child_peak = 0u32;
    for ci in 0..num_c {
        let (c_insts, c_patches, c_out, c_peak) = compile_child(ci)?;
        max_child_peak = max_child_peak.max(c_peak);
        compiled_children.push((c_insts, c_patches, c_out));
    }
    let total_peak = child_base_reg + max_child_peak;
    if total_peak > max_regs {
        return None;
    }

    // Build SAH binary BVH over `bounded_leaves`.
    let allow_reorder = cluster.iter().all(|&(_, bk)| bk == 0.0);
    let root_bvh = build_sah_bvh(&mut bounded_leaves, allow_reorder);

    // Emit preamble + unbounded children + hierarchical SAH BVH with `SKIP_IF_GT`!
    let mut insts: Vec<(u32, u32)> = Vec::with_capacity(n + 256);
    let mut cap_patches: Vec<(u32, ValueId)> = Vec::new();
    for (pi, &op) in pre_ops.iter().enumerate() {
        let ar = op_arity(op.code);
        let dst = pre_phys[pi];
        let pa = if ar >= 1 { pre_phys[op.a as usize] } else { 0 };
        let pb = if ar >= 2 { pre_phys[op.b as usize] } else { 0 };
        let pt = if ar == 3 { pre_phys[op.t as usize] } else { 0 };
        if let ConstOrCap::Cap(vid) = op.c {
            cap_patches.push((insts.len() as u32, vid));
        }
        insts.push(pack_inst64_v3(op, dst, pa, pb, pt));
    }

    let emit_combine = |out: &mut Vec<(u32, u32)>, best_r: u32, child_r: u32, blend_k: f32, first: &mut bool| {
        if *first {
            *first = false;
            if child_r != best_r {
                let cp = BuildOp { code: COPY, a: 0, b: 0, t: 0, c: ConstOrCap::Const(0.0) };
                out.push(pack_inst64_v3(cp, best_r, child_r, 0, 0));
            }
        } else if blend_k > 0.0 {
            let sm = BuildOp { code: SMIN, a: 0, b: 0, t: 0, c: ConstOrCap::Const(blend_k) };
            out.push(pack_inst64_v3(sm, best_r, best_r, child_r, 0));
        } else {
            let mn = BuildOp { code: MIN, a: 0, b: 0, t: 0, c: ConstOrCap::Const(0.0) };
            out.push(pack_inst64_v3(mn, best_r, best_r, child_r, 0));
        }
    };

    let mut is_first = true;
    for ci in unbounded_children {
        let (ref c_insts, ref c_patches, c_out) = compiled_children[ci];
        let base = insts.len() as u32;
        insts.extend_from_slice(c_insts);
        for &(pidx, vid) in c_patches {
            cap_patches.push((base + pidx, vid));
        }
        emit_combine(&mut insts, best_reg, c_out, cluster[ci].1, &mut is_first);
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_bvh_rec(
        node: &SahBvhNode,
        compiled: &[(Vec<(u32, u32)>, Vec<(u32, ValueId)>, u32)],
        cluster: &[(u32, f32)],
        rx: u32,
        ry: u32,
        rz: u32,
        best_reg: u32,
        tmp_reg: u32,
        acc_reg: u32,
        is_first: &mut bool,
        out: &mut Vec<(u32, u32)>,
        patches: &mut Vec<(u32, ValueId)>,
        emit_combine: &dyn Fn(&mut Vec<(u32, u32)>, u32, u32, f32, &mut bool),
    ) {
        match node {
            SahBvhNode::Leaf(leaf) => {
                let ci = leaf.node as usize;
                let (ref c_insts, ref c_patches, c_out) = compiled[ci];
                if *is_first {
                    let base = out.len() as u32;
                    out.extend_from_slice(c_insts);
                    for &(pidx, vid) in c_patches {
                        patches.push((base + pidx, vid));
                    }
                    emit_combine(out, best_reg, c_out, cluster[ci].1, is_first);
                } else {
                    let mut body = Vec::with_capacity(c_insts.len() + 1);
                    let mut body_patches = Vec::with_capacity(c_patches.len());
                    body.extend_from_slice(c_insts);
                    body_patches.extend_from_slice(c_patches);
                    emit_combine(&mut body, best_reg, c_out, cluster[ci].1, is_first);
                    if body.len() >= 20 && body.len() <= 0xFFFF {
                        emit_aabb_lower_bound_insts(out, leaf.aabb, rx, ry, rz, tmp_reg, acc_reg);
                        out.push(pack_skip_if_gt(body.len() as u32, acc_reg, best_reg, leaf.blend_k));
                    }
                    let base = out.len() as u32;
                    out.extend_from_slice(&body);
                    for (pidx, vid) in body_patches {
                        patches.push((base + pidx, vid));
                    }
                }
            }
            SahBvhNode::Internal { aabb, max_k, left, right } => {
                if *is_first {
                    emit_bvh_rec(left, compiled, cluster, rx, ry, rz, best_reg, tmp_reg, acc_reg, is_first, out, patches, emit_combine);
                    emit_bvh_rec(right, compiled, cluster, rx, ry, rz, best_reg, tmp_reg, acc_reg, is_first, out, patches, emit_combine);
                } else {
                    let mut sub = Vec::new();
                    let mut sub_patches = Vec::new();
                    emit_bvh_rec(left, compiled, cluster, rx, ry, rz, best_reg, tmp_reg, acc_reg, is_first, &mut sub, &mut sub_patches, emit_combine);
                    emit_bvh_rec(right, compiled, cluster, rx, ry, rz, best_reg, tmp_reg, acc_reg, is_first, &mut sub, &mut sub_patches, emit_combine);
                    if sub.len() >= 24 && sub.len() <= 0xFFFF {
                        emit_aabb_lower_bound_insts(out, *aabb, rx, ry, rz, tmp_reg, acc_reg);
                        out.push(pack_skip_if_gt(sub.len() as u32, acc_reg, best_reg, *max_k));
                    }
                    let base = out.len() as u32;
                    out.extend_from_slice(&sub);
                    for (pidx, vid) in sub_patches {
                        patches.push((base + pidx, vid));
                    }
                }
            }
        }
    }

    emit_bvh_rec(
        &root_bvh,
        &compiled_children,
        &cluster,
        rx,
        ry,
        rz,
        best_reg,
        bvh_tmp,
        bvh_acc,
        &mut is_first,
        &mut insts,
        &mut cap_patches,
        &emit_combine,
    );

    // Emit post-cluster wrapper ops (`clamp(d_cluster, -scope, scope) * inv_steep`, `max(v, out_sphere)`)
    // reading `best_reg` for `cluster_root` and writing the final scalar distance back into `best_reg`!
    let mut post_reg: Vec<u32> = vec![u32::MAX; n];
    post_reg[cluster_root as usize] = best_reg;
    let mut next_post_tmp = child_base_reg;
    for u in 0..n {
        if post_reach[u] && depends_on_cluster[u] {
            let op = live_ops[u];
            if is_vector_op(op.code) || is_pair_op(op.code) {
                return None;
            }
            let ar = op_arity(op.code);
            let resolve_post = |dep: u32| -> Option<u32> {
                let du = dep as usize;
                if du >= n {
                    return Some(dep);
                }
                if post_reg[du] != u32::MAX {
                    Some(post_reg[du])
                } else if is_shared[du] {
                    Some(pre_phys[global_to_pre[du] as usize])
                } else {
                    None
                }
            };
            let pa = if ar >= 1 { resolve_post(op.a)? } else { 0 };
            let pb = if ar >= 2 { resolve_post(op.b)? } else { 0 };
            let pt = if ar == 3 { resolve_post(op.t)? } else { 0 };
            let dst = if u == root as usize {
                best_reg
            } else {
                let r = next_post_tmp;
                next_post_tmp += 1;
                if next_post_tmp > max_regs {
                    return None;
                }
                r
            };
            if let ConstOrCap::Cap(vid) = op.c {
                cap_patches.push((insts.len() as u32, vid));
            }
            insts.push(pack_inst64_v3(op, dst, pa, pb, pt));
            post_reg[u] = dst;
        }
    }
    let final_peak = total_peak.max(next_post_tmp);

    if insts.len() > 12_288 {
        return None;
    }
    let has_int = live_ops.iter().any(|op| op.code >= IADD && is_pair_op(op.code));
    Some((insts, cap_patches, best_reg, final_peak, has_int))
}

