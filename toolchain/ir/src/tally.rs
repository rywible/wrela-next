//! A counting build's tally: each invocation adds
//! up the work it does, as the work count counts it (`crate::work`), and as it returns adds its
//! sum into its pipeline's two words of the debug flag's buffer (`crate::fuel::flag`), the low
//! word and the carries out of it, so the host can read how much work each pipeline did in a
//! frame: what a pass costs in a usual frame, not the bound of its every invocation.
//!
//! The sum is the work of each stretch of code that ran: a straight run of statements adds its
//! own work where it ends (before a branch, a loop, a `break`, a `continue` or a `return`, and at
//! the end of its block), a branch's test is its run's, each pass of a loop adds its body's and
//! its continuing's runs, and a call adds nothing itself: the function it calls adds its own.
//! Each invocation also adds one to its pipeline's count of invocations (the next two words): a
//! fragment shader's are the fragments it shaded, which the cost model prices beside the work.
//! And each subgroup's stream (the last pair of words): where a run's work is added, the first
//! of the subgroup's lanes that ran it adds it again, once for them all, to its share of the
//! stream, which it adds as it leaves. A subgroup runs every stretch any of its lanes takes, as
//! often as the one that takes it most, so a pass whose lanes diverge (one marches far while the
//! rest are done, or each takes another branch) costs its stream times the subgroup's width, not
//! its lanes' sum.
//! A fragment shader adds its sum before a `discard` too: a discarded invocation goes on only as
//! a helper, whose writes (the tally's among them) are dropped.
//! So the tally is the count's work of the path the invocation took, exactly as the count would
//! weigh that path alone. A vertex shader can't write storage: its work isn't tallied.

use crate::work::ExprWork;
use crate::*;

/// The flag buffer's words a pipeline's tally takes: its work's low word and the carries out of
/// it, then its invocations' (`wrela_abi::TALLY_WORDS`).
pub use wrela_abi::TALLY_WORDS;

/// The first of pipeline `code`'s words in the flag buffer (`code` from 1; word 0 is the flag).
pub fn tally_word(code: u32) -> u32 {
    1 + (code - 1) * TALLY_WORDS
}

/// Adds the tally to module `m`, whose flag is at `binding`, for pipeline `code` (from 1).
/// Whether any entry point is tallied (a module of vertex shaders alone isn't).
pub fn add_tally(m: &mut Module, binding: u32, code: u32) -> bool {
    let vertex: std::collections::HashSet<FuncId> = m
        .entry_points
        .iter()
        .filter(|e| matches!(e.stage, Stage::Vertex { .. }))
        .flat_map(|e| visit::reachable(m, e.function, &[]))
        .collect();
    if m.entry_points.iter().all(|e| vertex.contains(&e.function)) {
        return false;
    }
    let u32_ty = m.types.u32();
    let bool_ty = m.types.bool();
    let sum = m.add_resource(Resource {
        name: "wrela_tally".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let simd = m.add_resource(Resource {
        name: "wrela_tally_stream".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let mem = m.add_resource(Resource {
        name: "wrela_tally_mem".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let tex = m.add_resource(Resource {
        name: "wrela_tally_tex".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let atom = m.add_resource(Resource {
        name: "wrela_tally_atom".into(),
        binding: u32::MAX,
        kind: ResourceKind::Private,
        ty: u32_ty,
    });
    let flag = fuel::flag(m, binding);
    let w = Words { sum, simd, mem, tex, atom, flag, code, u: u32_ty, bt: bool_ty };
    // Each statement's own work and dynamic memory/tex/atomic counts, from an unchanged copy.
    let costs: Vec<Vec<StmtCost>> = {
        let snapshot = m.clone();
        let mut w = ExprWork::new(&snapshot);
        snapshot
            .functions
            .iter()
            .map(|f| {
                let mut out = Vec::new();
                own_costs(&snapshot, &mut w, f, &f.body, &mut out);
                out
            })
            .collect()
    };
    for (i, cs) in costs.into_iter().enumerate() {
        if vertex.contains(&FuncId(i as u32)) {
            continue;
        }
        let mut f = std::mem::take(&mut m.functions[i]);
        let mut body = std::mem::take(&mut f.body);
        let mut t = Tally { f: &mut f, w, costs: cs.into_iter() };
        t.block(&mut body);
        f.body = body;
        m.functions[i] = f;
    }
    let entries: Vec<FuncId> = m.entry_points.iter().map(|e| e.function).collect();
    for e in entries {
        if vertex.contains(&e) {
            continue;
        }
        let f = &mut m.functions[e.index()];
        let mut body = std::mem::take(&mut f.body);
        add_on_return(f, &mut body, w);
        if !matches!(body.last(), Some(Stmt::Return(_))) {
            let mut tail = Vec::new();
            add_sum(f, &mut tail, w);
            body.append(&mut tail);
        }
        let mut start = Vec::new();
        let zero = f.let_(&mut start, u32_ty, Expr::Const(Const::U32(0)));
        start.push(Stmt::Store(Place::root(PlaceRoot::Resource(sum)), zero));
        start.push(Stmt::Store(Place::root(PlaceRoot::Resource(simd)), zero));
        start.push(Stmt::Store(Place::root(PlaceRoot::Resource(mem)), zero));
        start.push(Stmt::Store(Place::root(PlaceRoot::Resource(tex)), zero));
        start.push(Stmt::Store(Place::root(PlaceRoot::Resource(atom)), zero));
        start.append(&mut body);
        f.body = start;
    }
    true
}

#[derive(Clone, Copy, Default)]
struct StmtCost {
    work: u64,
    mem_bytes: u64,
    tex_ops: u64,
    atomic_ops: u64,
}

impl StmtCost {
    fn add_assign(&mut self, o: StmtCost) {
        self.work = self.work.saturating_add(o.work);
        self.mem_bytes = self.mem_bytes.saturating_add(o.mem_bytes);
        self.tex_ops = self.tex_ops.saturating_add(o.tex_ops);
        self.atomic_ops = self.atomic_ops.saturating_add(o.atomic_ops);
    }

    fn is_zero(self) -> bool {
        self.work == 0 && self.mem_bytes == 0 && self.tex_ops == 0 && self.atomic_ops == 0
    }
}

fn storage_place_bytes(m: &Module, p: &Place) -> u64 {
    if let PlaceRoot::Resource(r) = p.root
        && let Some(res) = m.resources.get(r.index())
        && matches!(res.kind, ResourceKind::StorageRead | ResourceKind::StorageReadWrite)
    {
        return u64::from(crate::layout::layout(&m.types, res.ty).size.max(4));
    }
    0
}

/// The own work and memory/texture/atomic counts of each statement of `b` and the blocks in it,
/// in the order [`Tally::block`] walks them.
fn own_costs(m: &Module, w: &mut ExprWork<'_>, f: &Function, b: &[Stmt], out: &mut Vec<StmtCost>) {
    for s in b {
        let c = match s {
            Stmt::Let(_, e) | Stmt::Eval(e) => match e {
                Expr::Call(..) => StmtCost::default(),
                Expr::Load(p) => StmtCost {
                    work: w.of(f, e).unwrap_or(0),
                    mem_bytes: storage_place_bytes(m, p),
                    tex_ops: 0,
                    atomic_ops: 0,
                },
                Expr::Texture(..) | Expr::TextureStore(..) => StmtCost {
                    work: w.of(f, e).unwrap_or(0),
                    mem_bytes: 0,
                    tex_ops: 1,
                    atomic_ops: 0,
                },
                Expr::Atomic(_, p, _) => StmtCost {
                    work: w.of(f, e).unwrap_or(0),
                    mem_bytes: storage_place_bytes(m, p),
                    tex_ops: 0,
                    atomic_ops: 1,
                },
                _ => StmtCost { work: w.of(f, e).unwrap_or(0), ..StmtCost::default() },
            },
            Stmt::Store(p, _) => StmtCost {
                work: store_cost(m, p),
                mem_bytes: storage_place_bytes(m, p),
                tex_ops: 0,
                atomic_ops: 0,
            },
            Stmt::If { .. } => StmtCost { work: work::OP, ..StmtCost::default() },
            _ => StmtCost::default(),
        };
        out.push(c);
        match s {
            Stmt::If { then, else_, .. } => {
                own_costs(m, w, f, then, out);
                own_costs(m, w, f, else_, out);
            }
            Stmt::Loop { body, continuing } => {
                own_costs(m, w, f, body, out);
                own_costs(m, w, f, continuing, out);
            }
            _ => {}
        }
    }
}

/// A store's own cost, as the work count counts it: its index, and a write of storage or
/// workgroup memory.
fn store_cost(m: &Module, p: &Place) -> u64 {
    let index = if p.has_index() { work::OP } else { 0 };
    index
        + match &p.root {
            PlaceRoot::Resource(r) => match m.resources[r.index()].kind {
                ResourceKind::StorageReadWrite => work::MEMORY,
                ResourceKind::Workgroup => work::SHARED,
                _ => 0,
            },
            PlaceRoot::Ptr(_) | PlaceRoot::Param(_) => work::MEMORY,
            _ => 0,
        }
}

/// What the tally writes to: the invocation's own sum, subgroup stream, dynamic storage bytes,
/// texture ops, atomic ops, the flag buffer, pipeline code, and the types `u32` and `bool`.
#[derive(Clone, Copy)]
struct Words {
    sum: ResourceId,
    simd: ResourceId,
    mem: ResourceId,
    tex: ResourceId,
    atom: ResourceId,
    flag: ResourceId,
    code: u32,
    u: TypeId,
    bt: TypeId,
}

/// Writes the runs' additions into one function's body.
struct Tally<'a> {
    f: &'a mut Function,
    w: Words,
    costs: std::vec::IntoIter<StmtCost>,
}

impl Tally<'_> {
    /// `b` with each straight run's work added where the run ends.
    fn block(&mut self, b: &mut Block) {
        let old = std::mem::take(b);
        let mut run = StmtCost::default();
        for mut s in old {
            let own = self.costs.next().unwrap_or_default();
            match &mut s {
                Stmt::If { then, else_, .. } => {
                    run.add_assign(own);
                    self.flush(b, &mut run);
                    self.block(then);
                    self.block(else_);
                }
                Stmt::Loop { body, continuing } => {
                    self.flush(b, &mut run);
                    self.block(body);
                    self.block(continuing);
                }
                Stmt::Break | Stmt::Continue | Stmt::Return(_) | Stmt::Trap => {
                    self.flush(b, &mut run);
                }
                // The invocation's sum and count, before it's a helper whose writes are dropped.
                Stmt::Eval(Expr::Discard) => {
                    self.flush(b, &mut run);
                    add_sum(self.f, b, self.w);
                }
                _ => run.add_assign(own),
            }
            b.push(s);
        }
        self.flush(b, &mut run);
    }

    fn add_private(&mut self, b: &mut Block, res: ResourceId, delta: u64) {
        if delta == 0 {
            return;
        }
        let u = self.w.u;
        let at = Place::root(PlaceRoot::Resource(res));
        let was = self.f.let_(b, u, Expr::Load(at.clone()));
        let add = self.f.let_(b, u, Expr::Const(Const::U32(delta.min(u64::from(u32::MAX)) as u32)));
        let now = self.f.let_(b, u, Expr::Binary(BinOp::Add, was, add));
        b.push(Stmt::Store(at, now));
    }

    /// `sum += run.work` (and `mem`, `tex`, `atom`), and `stream += run.work` in the first
    /// active lane of each subgroup.
    fn flush(&mut self, b: &mut Block, run: &mut StmtCost) {
        if run.is_zero() {
            return;
        }
        let Words { sum, simd, mem, tex, atom, u, bt, .. } = self.w;
        if run.work > 0 {
            let at = Place::root(PlaceRoot::Resource(sum));
            let was = self.f.let_(b, u, Expr::Load(at.clone()));
            let add = self
                .f
                .let_(b, u, Expr::Const(Const::U32(run.work.min(u64::from(u32::MAX)) as u32)));
            let now = self.f.let_(b, u, Expr::Binary(BinOp::Add, was, add));
            b.push(Stmt::Store(at, now));
            let one = self.f.let_(b, u, Expr::Const(Const::U32(1)));
            let before = self.f.let_(b, u, Expr::Subgroup(SubgroupOp::ExclusiveAdd, vec![one]));
            let zero = self.f.let_(b, u, Expr::Const(Const::U32(0)));
            let first = self.f.let_(b, bt, Expr::Binary(BinOp::Eq, before, zero));
            let mut lead = Vec::new();
            let at = Place::root(PlaceRoot::Resource(simd));
            let had = self.f.let_(&mut lead, u, Expr::Load(at.clone()));
            let more = self.f.let_(&mut lead, u, Expr::Binary(BinOp::Add, had, add));
            lead.push(Stmt::Store(at, more));
            b.push(Stmt::If { cond: first, then: lead, else_: Vec::new() });
        }
        self.add_private(b, mem, run.mem_bytes);
        self.add_private(b, tex, run.tex_ops);
        self.add_private(b, atom, run.atomic_ops);
        *run = StmtCost::default();
    }
}

/// Before each `return` in `b` (an entry point's), [`add_sum`].
fn add_on_return(f: &mut Function, b: &mut Block, w: Words) {
    let old = std::mem::take(b);
    for mut s in old {
        match &mut s {
            Stmt::If { then, else_, .. } => {
                add_on_return(f, then, w);
                add_on_return(f, else_, w);
            }
            Stmt::Loop { body, .. } => add_on_return(f, body, w),
            Stmt::Return(_) => add_sum(f, b, w),
            _ => {}
        }
        b.push(s);
    }
}

/// `value` into the flag's words `k` and `k + 1` of the pipeline's: atomically to the low, its
/// carry to the high.
fn add_wide(f: &mut Function, out: &mut Block, w: Words, k: u32, value: ValueId) {
    let Words { flag, code, u, bt, .. } = w;
    let lo = f.let_(out, u, Expr::Const(Const::U32(tally_word(code) + k)));
    let at = Place { root: PlaceRoot::Resource(flag), path: vec![Proj::Index(lo)] };
    let old = f.let_(out, u, Expr::Atomic(AtomicOp::Add, at, vec![value]));
    let new = f.let_(out, u, Expr::Binary(BinOp::Add, old, value));
    let wrapped = f.let_(out, bt, Expr::Binary(BinOp::Lt, new, old));
    let mut then = Vec::new();
    let hi = f.let_(&mut then, u, Expr::Const(Const::U32(tally_word(code) + k + 1)));
    let one = f.let_(&mut then, u, Expr::Const(Const::U32(1)));
    let at_hi = Place { root: PlaceRoot::Resource(flag), path: vec![Proj::Index(hi)] };
    then.push(Stmt::Eval(Expr::Atomic(AtomicOp::Add, at_hi, vec![one])));
    out.push(Stmt::If { cond: wrapped, then, else_: Vec::new() });
}

/// Adds the invocation's work, count, subgroup stream, dynamic storage bytes, texture ops, and
/// atomic ops into its pipeline's 12 words in the flag buffer.
fn add_sum(f: &mut Function, out: &mut Block, w: Words) {
    let s = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.sum))));
    add_wide(f, out, w, 0, s);
    let one = f.let_(out, w.u, Expr::Const(Const::U32(1)));
    add_wide(f, out, w, 2, one);
    let g = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.simd))));
    add_wide(f, out, w, 4, g);
    let mb = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.mem))));
    add_wide(f, out, w, 6, mb);
    let tx = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.tex))));
    add_wide(f, out, w, 8, tx);
    let at = f.let_(out, w.u, Expr::Load(Place::root(PlaceRoot::Resource(w.atom))));
    add_wide(f, out, w, 10, at);
}
