//! Shared O(1) IR index over Structured SSA functions (`IrIndex`).
//!
//! Computes value definitions (`DefKind`), use lists, region tree parentage, and dominance depth
//! in one linear walk over a [`Function`] body so optimization, fact propagation, and scheduling
//! passes stop rescanning nested [`Block`] trees repeatedly.

use crate::*;

/// Identifies a lexical [`Block`] region inside a [`Function`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegionId(pub u32);

impl RegionId {
    pub const ROOT: RegionId = RegionId(0);
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// Kind of a lexical region in the region tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegionKind {
    FunctionBody,
    IfThen,
    IfElse,
    LoopBody,
    LoopContinuing,
}

/// Metadata for one lexical [`Block`] region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegionInfo {
    pub id: RegionId,
    pub parent: Option<RegionId>,
    /// Index of the parent statement in `parent` (if any).
    pub parent_stmt: usize,
    pub kind: RegionKind,
    /// Nesting depth (`0` for function body).
    pub depth: u32,
    /// Loop nesting depth (`0` outside loops).
    pub loop_depth: u32,
    /// Pre-order DFS entry timestamp for O(1) region dominance queries.
    pub dfs_in: u32,
    /// Pre-order DFS exit timestamp.
    pub dfs_out: u32,
}

/// How an SSA [`ValueId`] is defined.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefKind {
    /// Defined by `Stmt::Let(v, _)` at `(region, stmt_idx)`.
    Let { region: RegionId, stmt_idx: usize },
    /// Defined as the `result_idx`-th result of `Stmt::If` at `(region, stmt_idx)`.
    IfResult { region: RegionId, stmt_idx: usize, result_idx: usize },
    /// Defined as the `arg_idx`-th `iter_arg` parameter of `Stmt::Loop` at `(parent_region, stmt_idx)`,
    /// scoped to `body_region` (and its `continuing` sibling).
    LoopIterArg {
        parent_region: RegionId,
        stmt_idx: usize,
        body_region: RegionId,
        arg_idx: usize,
    },
    /// Defined as the `result_idx`-th exit result of `Stmt::Loop` at `(region, stmt_idx)`.
    LoopResult { region: RegionId, stmt_idx: usize, result_idx: usize },
}

/// A single use site of an SSA [`ValueId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UseSite {
    pub region: RegionId,
    pub stmt_idx: usize,
}

/// Precomputed O(1) structural index of a [`Function`].
#[derive(Clone, Debug)]
pub struct IrIndex {
    pub regions: Vec<RegionInfo>,
    /// Definition metadata per `ValueId` (`None` for unused/deleted value slots).
    pub defs: Vec<Option<DefKind>>,
    /// All use sites per `ValueId`.
    pub uses: Vec<Vec<UseSite>>,
    /// Number of reads of each `LocalId` (loads / places).
    pub local_reads: Vec<u32>,
    /// Number of writes to each `LocalId` (stores).
    pub local_writes: Vec<u32>,
    /// Whether each `LocalId` has its address taken (`Addr`, `Run`, or by-ref `Arg::Place`).
    pub local_addressed: Vec<bool>,
}

impl IrIndex {
    /// Builds an [`IrIndex`] for `f` in a single linear pass.
    pub fn build(f: &Function) -> Self {
        let mut idx = IrIndex {
            regions: Vec::new(),
            defs: vec![None; f.values.len()],
            uses: vec![Vec::new(); f.values.len()],
            local_reads: vec![0; f.locals.len()],
            local_writes: vec![0; f.locals.len()],
            local_addressed: vec![false; f.locals.len()],
        };
        let mut clock = 0u32;
        idx.index_region(&f.body, None, 0, RegionKind::FunctionBody, 0, 0, &mut clock);
        idx
    }

    #[allow(clippy::too_many_arguments)]
    fn index_region(
        &mut self,
        b: &[Stmt],
        parent: Option<RegionId>,
        parent_stmt: usize,
        kind: RegionKind,
        depth: u32,
        loop_depth: u32,
        clock: &mut u32,
    ) -> RegionId {
        let id = RegionId(self.regions.len() as u32);
        let dfs_in = *clock;
        *clock += 1;
        self.regions.push(RegionInfo {
            id,
            parent,
            parent_stmt,
            kind,
            depth,
            loop_depth,
            dfs_in,
            dfs_out: dfs_in,
        });
        for (stmt_idx, s) in b.iter().enumerate() {
            let site = UseSite { region: id, stmt_idx };
            s.for_each_value(&mut |v| {
                if let Some(list) = self.uses.get_mut(v.index()) {
                    list.push(site);
                }
            });
            match s {
                Stmt::Store(p, _) => {
                    if let Some(l) = p.root_local()
                        && let Some(c) = self.local_writes.get_mut(l.index())
                    {
                        *c += 1;
                    }
                }
                Stmt::Let(_, e) | Stmt::Eval(e) => {
                    self.record_expr_locals(e);
                }
                _ => {}
            }
            match s {
                Stmt::Let(v, _) => {
                    if let Some(slot) = self.defs.get_mut(v.index()) {
                        *slot = Some(DefKind::Let { region: id, stmt_idx });
                    }
                }
                Stmt::If { then, else_, results, .. } => {
                    self.index_region(
                        then,
                        Some(id),
                        stmt_idx,
                        RegionKind::IfThen,
                        depth + 1,
                        loop_depth,
                        clock,
                    );
                    self.index_region(
                        else_,
                        Some(id),
                        stmt_idx,
                        RegionKind::IfElse,
                        depth + 1,
                        loop_depth,
                        clock,
                    );
                    for (result_idx, &r) in results.iter().enumerate() {
                        if let Some(slot) = self.defs.get_mut(r.index()) {
                            *slot = Some(DefKind::IfResult { region: id, stmt_idx, result_idx });
                        }
                    }
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    let body_region = self.index_region(
                        body,
                        Some(id),
                        stmt_idx,
                        RegionKind::LoopBody,
                        depth + 1,
                        loop_depth + 1,
                        clock,
                    );
                    for (arg_idx, &(_, param)) in iter_args.iter().enumerate() {
                        if let Some(slot) = self.defs.get_mut(param.index()) {
                            *slot = Some(DefKind::LoopIterArg {
                                parent_region: id,
                                stmt_idx,
                                body_region,
                                arg_idx,
                            });
                        }
                    }
                    self.index_region(
                        continuing,
                        Some(id),
                        stmt_idx,
                        RegionKind::LoopContinuing,
                        depth + 1,
                        loop_depth + 1,
                        clock,
                    );
                    for (result_idx, &r) in results.iter().enumerate() {
                        if let Some(slot) = self.defs.get_mut(r.index()) {
                            *slot = Some(DefKind::LoopResult { region: id, stmt_idx, result_idx });
                        }
                    }
                }
                _ => {}
            }
        }
        let dfs_out = *clock;
        *clock += 1;
        self.regions[id.index()].dfs_out = dfs_out;
        id
    }

    fn record_expr_locals(&mut self, e: &Expr) {
        match e {
            Expr::Load(p) | Expr::ArrayLength(p) => {
                if let Some(l) = p.root_local()
                    && let Some(c) = self.local_reads.get_mut(l.index())
                {
                    *c += 1;
                }
            }
            Expr::Addr(p) | Expr::Run(p) | Expr::Atomic(_, p, _) => {
                if let Some(l) = p.root_local()
                    && let Some(a) = self.local_addressed.get_mut(l.index())
                {
                    *a = true;
                }
            }
            Expr::Call(_, args) => {
                for a in args {
                    if let Arg::Place(p) = a
                        && let Some(l) = p.root_local()
                        && let Some(a_flag) = self.local_addressed.get_mut(l.index())
                    {
                        *a_flag = true;
                    }
                }
            }
            _ => {}
        }
    }

    /// Number of uses of `v`.
    pub fn use_count(&self, v: ValueId) -> usize {
        self.uses.get(v.index()).map_or(0, Vec::len)
    }

    /// The region in which `v` is defined (and its `stmt_idx` inside that region; for
    /// `LoopIterArg`, `body_region` at index `0` before the first body statement).
    pub fn def_site(&self, v: ValueId) -> Option<(RegionId, usize)> {
        match (*self.defs.get(v.index())?)? {
            DefKind::Let { region, stmt_idx }
            | DefKind::IfResult { region, stmt_idx, .. }
            | DefKind::LoopResult { region, stmt_idx, .. } => Some((region, stmt_idx)),
            DefKind::LoopIterArg { body_region, .. } => Some((body_region, 0)),
        }
    }

    /// Loop nesting depth of the region defining `v`.
    pub fn loop_depth_of(&self, v: ValueId) -> u32 {
        self.def_site(v).map_or(0, |(r, _)| self.regions[r.index()].loop_depth)
    }

    /// Whether region `a` encloses (or equals) region `b` in O(1) time.
    pub fn region_encloses(&self, a: RegionId, b: RegionId) -> bool {
        let ra = self.regions[a.index()];
        let rb = self.regions[b.index()];
        ra.dfs_in <= rb.dfs_in && rb.dfs_out <= ra.dfs_out
    }

    /// Whether the definition of `a` dominates the definition of `b` in Structured SSA.
    pub fn dominates(&self, a: ValueId, b: ValueId) -> bool {
        if a == b {
            return true;
        }
        let Some(da) = self.defs.get(a.index()).copied().flatten() else {
            return false;
        };
        let Some((rb, sb)) = self.def_site(b) else {
            return false;
        };
        match da {
            DefKind::LoopIterArg { body_region, parent_region, stmt_idx, .. } => {
                // `iter_arg` dominates the loop body and its sibling `continuing` block.
                if self.region_encloses(body_region, rb) {
                    return true;
                }
                // Check if `rb` is inside the loop's `continuing` sibling.
                let mut cur = Some(rb);
                while let Some(r) = cur {
                    let info = self.regions[r.index()];
                    if info.parent == Some(parent_region)
                        && info.parent_stmt == stmt_idx
                        && info.kind == RegionKind::LoopContinuing
                    {
                        return true;
                    }
                    cur = info.parent;
                }
                false
            }
            DefKind::Let { region: ra, stmt_idx: sa }
            | DefKind::IfResult { region: ra, stmt_idx: sa, .. }
            | DefKind::LoopResult { region: ra, stmt_idx: sa, .. } => {
                if ra == rb {
                    return sa < sb;
                }
                if !self.region_encloses(ra, rb) {
                    return false;
                }
                // Walk up from `rb` to the direct child of `ra` and check statement order.
                let mut cur = rb;
                while let Some(p) = self.regions[cur.index()].parent {
                    if p == ra {
                        return sa < self.regions[cur.index()].parent_stmt;
                    }
                    cur = p;
                }
                false
            }
        }
    }
}
