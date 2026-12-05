use super::isa::*;

/// Sethi-Ullman / Strahler minimum-register DAG list scheduler in Rust (replaces the old Wrela
/// runtime `schedule_min_regs` at build time!).
pub(super) fn schedule_min_regs(ops: Vec<BuildOp>, eff_keep: u32) -> Vec<BuildOp> {
    let n = ops.len();
    if n <= 4 || eff_keep == 0 || eff_keep as usize > n {
        return ops;
    }
    let mut group_len = vec![1usize; n];
    let mut is_cont = vec![false; n];
    for op in &ops {
        if is_vector_op(op.code) {
            let a = op.a as usize;
            if a + 2 < n {
                group_len[a] = group_len[a].max(3);
            }
            if is_two_vectors(op.code) {
                let b = op.b as usize;
                if b + 2 < n {
                    group_len[b] = group_len[b].max(3);
                }
            }
        } else if is_pair_op(op.code) {
            let a = op.a as usize;
            if a + 1 < n {
                group_len[a] = group_len[a].max(2);
            }
            if op_arity(op.code) >= 2 {
                let b = op.b as usize;
                if b + 1 < n {
                    group_len[b] = group_len[b].max(2);
                }
            }
            if op.code == IMAD {
                let t = op.t as usize;
                if t + 1 < n {
                    group_len[t] = group_len[t].max(2);
                }
            }
        }
    }
    let keep_start = n - eff_keep as usize;
    if eff_keep > 1 {
        group_len[keep_start] = group_len[keep_start].max(eff_keep as usize);
    }
    let mut gi = 0usize;
    while gi < n {
        let mut gl = group_len[gi];
        let mut k = 1usize;
        while k < gl && gi + k < n {
            gl = gl.max(k + group_len[gi + k]);
            k += 1;
        }
        group_len[gi] = gl.min(n - gi);
        for off in 1..group_len[gi] {
            is_cont[gi + off] = true;
        }
        gi += group_len[gi];
    }

    let mut head_of = vec![0usize; n];
    let mut gid_of = vec![0usize; n];
    let mut g_start = Vec::new();
    let mut g_len = Vec::new();
    let mut cur_head = 0usize;
    for i in 0..n {
        if !is_cont[i] {
            cur_head = i;
            let gid = g_start.len();
            g_start.push(i);
            g_len.push(group_len[i]);
            gid_of[i] = gid;
        } else {
            gid_of[i] = gid_of[cur_head];
        }
        head_of[i] = cur_head;
    }
    let ng = g_start.len();
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); ng];
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); ng];
    let add_edge = |pg: usize, cg: usize, preds: &mut [Vec<usize>], succs: &mut [Vec<usize>]| {
        if pg != cg && !preds[cg].contains(&pg) {
            preds[cg].push(pg);
            succs[pg].push(cg);
        }
    };
    for cg in 0..ng {
        let s = g_start[cg];
        for off in 0..g_len[cg] {
            let op = ops[s + off];
            let ar = op_arity(op.code);
            if is_vector_op(op.code) {
                for k in 0..3 {
                    let u = op.a as usize + k;
                    if u < n { add_edge(gid_of[u], cg, &mut preds, &mut succs); }
                }
                if is_two_vectors(op.code) {
                    for k in 0..3 {
                        let u = op.b as usize + k;
                        if u < n { add_edge(gid_of[u], cg, &mut preds, &mut succs); }
                    }
                }
            } else if is_pair_op(op.code) {
                for k in 0..2 {
                    let u = op.a as usize + k;
                    if u < n { add_edge(gid_of[u], cg, &mut preds, &mut succs); }
                }
                if ar >= 2 {
                    for k in 0..2 {
                        let u = op.b as usize + k;
                        if u < n { add_edge(gid_of[u], cg, &mut preds, &mut succs); }
                    }
                }
                if op.code == IMAD {
                    for k in 0..2 {
                        let u = op.t as usize + k;
                        if u < n { add_edge(gid_of[u], cg, &mut preds, &mut succs); }
                    }
                }
            } else {
                if ar >= 1 && (op.a as usize) < n { add_edge(gid_of[op.a as usize], cg, &mut preds, &mut succs); }
                if ar >= 2 && (op.b as usize) < n { add_edge(gid_of[op.b as usize], cg, &mut preds, &mut succs); }
                if ar == 3 && (op.t as usize) < n { add_edge(gid_of[op.t as usize], cg, &mut preds, &mut succs); }
            }
        }
    }
    let keep_gid = gid_of[keep_start];
    // Strahler / Sethi-Ullman demand bottom-up (groups are already topologically ordered).
    let mut strahler = vec![1u32; ng];
    for g in 0..ng {
        let mut mx = 0u32;
        let mut cnt = 0u32;
        for &pg in &preds[g] {
            let sp = strahler[pg];
            if sp > mx {
                mx = sp;
                cnt = 1;
            } else if sp == mx {
                cnt += 1;
            }
        }
        strahler[g] = if mx == 0 {
            g_len[g] as u32
        } else if cnt > 1 {
            mx + 1
        } else {
            mx.max(g_len[g] as u32)
        };
    }

    // Top-down post-order Sethi-Ullman DFS from the output root `keep_gid`!
    // Evaluates the heaviest subtree (highest Strahler number) completely down to one register
    // before opening sibling subtrees, preventing breadth-first `CONST` bursts that exhaust regs.
    let mut visited = vec![false; ng];
    let mut order: Vec<usize> = Vec::with_capacity(ng);
    let mut stack: Vec<(usize, bool)> = Vec::with_capacity(ng);
    stack.push((keep_gid, false));
    while let Some((g, expanded)) = stack.pop() {
        if expanded {
            order.push(g);
            continue;
        }
        if visited[g] {
            continue;
        }
        visited[g] = true;
        stack.push((g, true));
        let mut ps = preds[g].clone();
        // Push in ASCENDING Strahler order so DESCENDING (hardest subtree first) pops first!
        ps.sort_by(|&a, &b| strahler[a].cmp(&strahler[b]).then_with(|| b.cmp(&a)));
        for pg in ps {
            if !visited[pg] {
                stack.push((pg, false));
            }
        }
    }
    if order.len() != ng {
        // Fallback: preserve topological order for any disconnected nodes (rare after DCE).
        for g in 0..ng {
            if !visited[g] {
                order.push(g);
            }
        }
    }

    let mut old_to_new = vec![0u32; n];
    let mut out = Vec::with_capacity(n);
    for &g in &order {
        let s = g_start[g];
        for off in 0..g_len[g] {
            old_to_new[s + off] = out.len() as u32;
            out.push(ops[s + off]);
        }
    }
    for op in &mut out {
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            if (op.a as usize) < n { op.a = old_to_new[op.a as usize]; }
            if is_two_vectors(op.code) && (op.b as usize) < n { op.b = old_to_new[op.b as usize]; }
        } else if is_pair_op(op.code) {
            if (op.a as usize) < n { op.a = old_to_new[op.a as usize]; }
            if ar >= 2 && (op.b as usize) < n { op.b = old_to_new[op.b as usize]; }
            if op.code == IMAD && (op.t as usize) < n { op.t = old_to_new[op.t as usize]; }
        } else {
            if ar >= 1 && (op.a as usize) < n { op.a = old_to_new[op.a as usize]; }
            if ar >= 2 && (op.b as usize) < n { op.b = old_to_new[op.b as usize]; }
            if ar == 3 && (op.t as usize) < n { op.t = old_to_new[op.t as usize]; }
        }
    }
    out
}


pub(super) fn alloc_regs_linear_scan(ops: &[BuildOp], eff_keep: usize, max_regs: u32) -> (Vec<u32>, u32) {
    let n = ops.len();
    let mut last_use: Vec<usize> = (0..n).collect();
    let mut span_end: Vec<usize> = (0..n).collect();
    let keep_start = n - eff_keep;
    if eff_keep > 0 {
        for j in keep_start..n {
            last_use[j] = n;
        }
        if eff_keep > 1 {
            span_end[keep_start] = span_end[keep_start].max(n - 1);
        }
    }
    for (i, op) in ops.iter().enumerate() {
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            let a = op.a as usize;
            if a + 2 < n {
                for off in 0..3 { last_use[a + off] = last_use[a + off].max(i); }
                span_end[a] = span_end[a].max(a + 2);
            }
            if is_two_vectors(op.code) {
                let b = op.b as usize;
                if b + 2 < n {
                    for off in 0..3 { last_use[b + off] = last_use[b + off].max(i); }
                    span_end[b] = span_end[b].max(b + 2);
                }
            }
        } else if is_pair_op(op.code) {
            let a = op.a as usize;
            if a + 1 < n {
                last_use[a] = last_use[a].max(i);
                last_use[a + 1] = last_use[a + 1].max(i);
                span_end[a] = span_end[a].max(a + 1);
            }
            if ar >= 2 {
                let b = op.b as usize;
                if b + 1 < n {
                    last_use[b] = last_use[b].max(i);
                    last_use[b + 1] = last_use[b + 1].max(i);
                    span_end[b] = span_end[b].max(b + 1);
                }
            }
            if op.code == IMAD {
                let t = op.t as usize;
                if t + 1 < n {
                    last_use[t] = last_use[t].max(i);
                    last_use[t + 1] = last_use[t + 1].max(i);
                    span_end[t] = span_end[t].max(t + 1);
                }
            }
        } else {
            if ar >= 1 && (op.a as usize) < n { last_use[op.a as usize] = last_use[op.a as usize].max(i); }
            if ar >= 2 && (op.b as usize) < n { last_use[op.b as usize] = last_use[op.b as usize].max(i); }
            if ar == 3 && (op.t as usize) < n { last_use[op.t as usize] = last_use[op.t as usize].max(i); }
        }
    }

    let cap_r = (max_regs as usize).max(32);
    let mut phys = vec![0u32; n];
    let mut reg_free_at = vec![0usize; cap_r];
    let mut peak_regs = 0u32;
    let mut i = 0usize;
    while i < n {
        let mut end = span_end[i];
        let mut k = i;
        while k <= end && k < n {
            end = end.max(span_end[k]);
            k += 1;
        }
        let gl = end - i + 1;
        let mut found = 0usize;
        let mut ok = false;
        let mut r = 0usize;
        while r + gl <= cap_r {
            let mut fits = true;
            for off in 0..gl {
                // Slot `r + off` is written at instruction `i + off`; any older value in `r + off`
                // whose `last_use <= i + off` is read before or at `i + off` and is safe to reuse.
                if reg_free_at[r + off] > i + off {
                    fits = false;
                    break;
                }
            }
            if fits {
                found = r;
                ok = true;
                break;
            }
            r += 1;
        }
        if !ok {
            found = cap_r.saturating_sub(gl);
        }
        peak_regs = peak_regs.max((found + gl) as u32);
        for off in 0..gl {
            phys[i + off] = (found + off) as u32;
            reg_free_at[found + off] = last_use[i + off].max(i + gl - 1);
        }
        i += gl;
    }
    (phys, peak_regs)
}

/// Rematerializes long-lived 0-arity ops (`CONST`, `X`, `Y`, `Z`, `WX..WZ`) whose operand
/// distance exceeds `max_span` (skipping protected vector/pair bases) so long sequential loops
/// like `WorldEdits` do not keep dozens of constants live across iterations.
pub(super) fn remat_long_zero_arity(ops: &[BuildOp], eff_keep: usize, max_span: usize) -> Vec<BuildOp> {
    let n = ops.len();
    let keep_start = n.saturating_sub(eff_keep);
    let mut protected = vec![false; n];
    for op in ops {
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < n { protected[(op.a as usize) + off] = true; }
                if is_two_vectors(op.code) && (op.b as usize) + off < n {
                    protected[(op.b as usize) + off] = true;
                }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < n { protected[(op.a as usize) + off] = true; }
                if op_arity(op.code) >= 2 && (op.b as usize) + off < n {
                    protected[(op.b as usize) + off] = true;
                }
                if op.code == IMAD && (op.t as usize) + off < n {
                    protected[(op.t as usize) + off] = true;
                }
            }
        }
    }
    let mut out: Vec<BuildOp> = Vec::with_capacity(n + 256);
    let mut map: Vec<u32> = vec![0; n];
    let mut recent: Vec<Option<u32>> = vec![None; n];
    let resolve = |old_idx: u32,
                   cur_pos: usize,
                   ops: &[BuildOp],
                   protected: &[bool],
                   map: &[u32],
                   recent: &mut [Option<u32>],
                   out: &mut Vec<BuildOp>|
     -> u32 {
        let oi = old_idx as usize;
        if oi >= ops.len() {
            return old_idx;
        }
        let sop = ops[oi];
        if op_arity(sop.code) == 0 && !protected[oi] && cur_pos > oi + max_span {
            if let Some(prev_new) = recent[oi]
                && out.len() <= (prev_new as usize) + max_span
            {
                return prev_new;
            }
            let ni = out.len() as u32;
            out.push(sop);
            recent[oi] = Some(ni);
            ni
        } else {
            map[oi]
        }
    };
    for i in 0..n {
        let op = ops[i];
        let ar = op_arity(op.code);
        if i >= keep_start {
            // Keep final outputs contiguous! Resolve their operands before emitting them.
            if i == keep_start {
                let mut resolved_keep: Vec<BuildOp> = Vec::with_capacity(eff_keep);
                for j in keep_start..n {
                    let kop = ops[j];
                    let kar = op_arity(kop.code);
                    let ka = if kar >= 1 { resolve(kop.a, j, ops, &protected, &map, &mut recent, &mut out) } else { kop.a };
                    let kb = if kar >= 2 { resolve(kop.b, j, ops, &protected, &map, &mut recent, &mut out) } else { kop.b };
                    let kt = if kar == 3 { resolve(kop.t, j, ops, &protected, &map, &mut recent, &mut out) } else { kop.t };
                    resolved_keep.push(BuildOp { code: kop.code, a: ka, b: kb, t: kt, c: kop.c });
                }
                for (off, kop) in resolved_keep.into_iter().enumerate() {
                    map[keep_start + off] = out.len() as u32;
                    out.push(kop);
                }
            }
            break;
        }
        if is_vector_op(op.code) || is_pair_op(op.code) {
            let na = if ar >= 1 && (op.a as usize) < n { map[op.a as usize] } else { op.a };
            let nb = if ar >= 2 && (op.b as usize) < n { map[op.b as usize] } else { op.b };
            let nt = if ar == 3 && (op.t as usize) < n { map[op.t as usize] } else { op.t };
            map[i] = out.len() as u32;
            out.push(BuildOp { code: op.code, a: na, b: nb, t: nt, c: op.c });
        } else if protected[i] {
            let na = if ar >= 1 && (op.a as usize) < n { map[op.a as usize] } else { op.a };
            let nb = if ar >= 2 && (op.b as usize) < n { map[op.b as usize] } else { op.b };
            let nt = if ar == 3 && (op.t as usize) < n { map[op.t as usize] } else { op.t };
            map[i] = out.len() as u32;
            out.push(BuildOp { code: op.code, a: na, b: nb, t: nt, c: op.c });
        } else {
            let na = if ar >= 1 { resolve(op.a, i, ops, &protected, &map, &mut recent, &mut out) } else { op.a };
            let nb = if ar >= 2 { resolve(op.b, i, ops, &protected, &map, &mut recent, &mut out) } else { op.b };
            let nt = if ar == 3 { resolve(op.t, i, ops, &protected, &map, &mut recent, &mut out) } else { op.t };
            map[i] = out.len() as u32;
            out.push(BuildOp { code: op.code, a: na, b: nb, t: nt, c: op.c });
        }
    }
    // Strip any original 0-arity op that is now dead after rematerialization via quick backward DCE.
    let m = out.len();
    let mut live = vec![false; m];
    for j in m.saturating_sub(eff_keep)..m {
        live[j] = true;
    }
    for i in (0..m).rev() {
        if !live[i] { continue; }
        let op = out[i];
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < m { live[(op.a as usize) + off] = true; }
                if is_two_vectors(op.code) && (op.b as usize) + off < m { live[(op.b as usize) + off] = true; }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < m { live[(op.a as usize) + off] = true; }
                if ar >= 2 && (op.b as usize) + off < m { live[(op.b as usize) + off] = true; }
                if op.code == IMAD && (op.t as usize) + off < m { live[(op.t as usize) + off] = true; }
            }
        } else {
            if ar >= 1 && (op.a as usize) < m { live[op.a as usize] = true; }
            if ar >= 2 && (op.b as usize) < m { live[op.b as usize] = true; }
            if ar == 3 && (op.t as usize) < m { live[op.t as usize] = true; }
        }
    }
    let mut compacted = Vec::with_capacity(m);
    let mut cmap = vec![0u32; m];
    for i in 0..m {
        if live[i] {
            let op = out[i];
            let ar = op_arity(op.code);
            let na = if ar >= 1 && (op.a as usize) < m { cmap[op.a as usize] } else { op.a };
            let nb = if ar >= 2 && (op.b as usize) < m { cmap[op.b as usize] } else { op.b };
            let nt = if ar == 3 && (op.t as usize) < m { cmap[op.t as usize] } else { op.t };
            cmap[i] = compacted.len() as u32;
            compacted.push(BuildOp { code: op.code, a: na, b: nb, t: nt, c: op.c });
        }
    }
    compacted
}


pub(super) fn alloc_regs_with_pins(ops: &[BuildOp], pinned: &[bool], max_regs: u32) -> Option<(Vec<u32>, u32)> {
    let n = ops.len();
    let mut last_use: Vec<usize> = (0..n).collect();
    let mut span_end: Vec<usize> = (0..n).collect();
    for i in 0..n {
        if pinned[i] {
            last_use[i] = n;
        }
    }
    for (i, op) in ops.iter().enumerate() {
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            let a = op.a as usize;
            if a + 2 < n {
                for off in 0..3 { last_use[a + off] = last_use[a + off].max(i); }
                span_end[a] = span_end[a].max(a + 2);
            }
            if is_two_vectors(op.code) {
                let b = op.b as usize;
                if b + 2 < n {
                    for off in 0..3 { last_use[b + off] = last_use[b + off].max(i); }
                    span_end[b] = span_end[b].max(b + 2);
                }
            }
        } else if is_pair_op(op.code) {
            let a = op.a as usize;
            if a + 1 < n {
                last_use[a] = last_use[a].max(i);
                last_use[a + 1] = last_use[a + 1].max(i);
                span_end[a] = span_end[a].max(a + 1);
            }
            if ar >= 2 {
                let b = op.b as usize;
                if b + 1 < n {
                    last_use[b] = last_use[b].max(i);
                    last_use[b + 1] = last_use[b + 1].max(i);
                    span_end[b] = span_end[b].max(b + 1);
                }
            }
            if op.code == IMAD {
                let t = op.t as usize;
                if t + 1 < n {
                    last_use[t] = last_use[t].max(i);
                    last_use[t + 1] = last_use[t + 1].max(i);
                    span_end[t] = span_end[t].max(t + 1);
                }
            }
        } else {
            if ar >= 1 && (op.a as usize) < n { last_use[op.a as usize] = last_use[op.a as usize].max(i); }
            if ar >= 2 && (op.b as usize) < n { last_use[op.b as usize] = last_use[op.b as usize].max(i); }
            if ar == 3 && (op.t as usize) < n { last_use[op.t as usize] = last_use[op.t as usize].max(i); }
        }
    }
    let cap_r = max_regs as usize;
    let mut phys = vec![0u32; n];
    let mut reg_free_at = vec![0usize; cap_r];
    let mut peak_regs = 0u32;
    let mut i = 0usize;
    while i < n {
        let mut end = span_end[i];
        let mut k = i;
        while k <= end && k < n {
            end = end.max(span_end[k]);
            k += 1;
        }
        let gl = end - i + 1;
        let mut found = None;
        let mut r = 0usize;
        while r + gl <= cap_r {
            let mut fits = true;
            for off in 0..gl {
                if reg_free_at[r + off] > i {
                    fits = false;
                    break;
                }
            }
            if fits {
                found = Some(r);
                break;
            }
            r += 1;
        }
        let f = found?;
        peak_regs = peak_regs.max((f + gl) as u32);
        for off in 0..gl {
            phys[i + off] = (f + off) as u32;
            reg_free_at[f + off] = last_use[i + off].max(i + gl - 1);
        }
        i += gl;
    }
    Some((phys, peak_regs))
}

