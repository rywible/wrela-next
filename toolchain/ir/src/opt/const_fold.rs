use super::locals::address_taken;
use crate::*;
use std::collections::HashMap;

// ---- branches on constants (CPU) ------------------------------------------------------------

/// Replaces each `if` whose condition is a constant `bool` with the branch it takes. Code
/// behind `if debug_build()` is then not in a release build, and neither are the functions
/// only it calls (a failed `assert`'s formatted values, std's checks of declared bounds). A
/// condition read from a local that only known values were stored in is known too: `a && b`
/// and `a || b` hold their value in one, so `if test_build() && counting` is folded as well.
/// Whether anything folded.
///
/// `a && b` and `a || b` on values (both evaluated) fold where one side's value settles the
/// result, a comparison of two integer or finite float constants folds to its result
/// (`len() == N`, `FACTS.lip < 1e12`), and reads of read-only constant data fields
/// (`FACTS.may_transmit`) fold to their constant scalars. Nothing else is folded: wasm-opt folds
/// the CPU's remaining arithmetic.
pub(super) fn fold_constant_branches(m: &Module, f: &mut Function) -> bool {
    let taken = address_taken(f);
    let body = std::mem::take(&mut f.body);
    let mut fold = Fold {
        m,
        values: HashMap::new(),
        ints: HashMap::new(),
        floats: HashMap::new(),
        renames: HashMap::new(),
        changed: false,
    };
    let mut new_body = fold.block(body, &mut HashMap::new(), &taken);
    if !fold.renames.is_empty() {
        let renames = &fold.renames;
        visit::walk_mut(&mut new_body, &mut |s| {
            s.for_each_value_mut(&mut |v| {
                let mut cur = *v;
                while let Some(&next) = renames.get(&cur) {
                    if next == cur {
                        break;
                    }
                    cur = next;
                }
                *v = cur;
            });
        });
    }
    f.body = new_body;
    fold.changed
}

/// An integer constant's value, widened, with its scalar.
fn int_const(c: &Const) -> Option<(Scalar, i128)> {
    Some(match *c {
        Const::I32(x) => (Scalar::I32, i128::from(x)),
        Const::U32(x) => (Scalar::U32, i128::from(x)),
        Const::I64(x) => (Scalar::I64, i128::from(x)),
        Const::U64(x) => (Scalar::U64, i128::from(x)),
        Const::Small(s, x) => (s, i128::from(x)),
        _ => return None,
    })
}

/// A finite float constant's value, widened, with its scalar.
fn float_const(c: &Const) -> Option<(Scalar, f64)> {
    match *c {
        Const::F32(x) if x.is_finite() => Some((Scalar::F32, f64::from(x))),
        Const::F64(x) if x.is_finite() => Some((Scalar::F64, x)),
        Const::F16(x) if x.is_finite() => Some((Scalar::F16, f64::from(x))),
        _ => None,
    }
}

/// Reads a scalar constant out of read-only module data at `p`, if `p` reaches one statically.
fn const_data_at(m: &Module, p: &Place, ints: &HashMap<ValueId, (Scalar, i128)>) -> Option<Const> {
    let PlaceRoot::Data(d) = p.root else { return None };
    if m.state == Some(d) || m.writable.contains(&d) {
        return None;
    }
    let data = m.data.get(d.index())?;
    let mut cur = &data.value;
    let mut ty = data.ty;
    for proj in &p.path {
        match proj {
            Proj::Field(k) => match (m.types.get(ty), cur) {
                (TypeDef::Struct { fields, .. }, ConstValue::Parts(ps)) => {
                    cur = ps.get(*k as usize)?;
                    ty = fields.get(*k as usize)?.1;
                }
                (TypeDef::Enum { .. }, ConstValue::Variant(v, payload)) => {
                    if *k == 0 {
                        return Some(Const::U32(m.types.tag(ty, *v)));
                    }
                    if *k == 1 + *v {
                        cur = payload.as_deref()?;
                        ty = m.types.field(ty, *k)?;
                    } else {
                        return None;
                    }
                }
                _ => return None,
            },
            Proj::Comp(c) => match (m.types.get(ty), cur) {
                (TypeDef::Vector(..), ConstValue::Parts(ps)) => {
                    cur = ps.get(usize::from(*c))?;
                    ty = m.types.part(ty, u32::from(*c))?;
                }
                _ => return None,
            },
            Proj::Index(iv) => {
                let &(_, idx) = ints.get(iv)?;
                let idx = usize::try_from(idx).ok()?;
                match (m.types.get(ty), cur) {
                    (TypeDef::Array(e, _), ConstValue::Parts(ps)) => {
                        cur = ps.get(idx)?;
                        ty = *e;
                    }
                    (TypeDef::Array(e, _), ConstValue::Bytes(bs)) => {
                        let &b = bs.get(idx)?;
                        if matches!(m.types.get(*e), TypeDef::Scalar(Scalar::U8)) {
                            return Some(Const::Small(Scalar::U8, i64::from(b)));
                        }
                        return None;
                    }
                    (TypeDef::Vector(..), ConstValue::Parts(ps)) => {
                        cur = ps.get(idx)?;
                        ty = m.types.part(ty, idx as u32)?;
                    }
                    _ => return None,
                }
            }
        }
    }
    match cur {
        ConstValue::Scalar(c) => Some(c.clone()),
        _ => None,
    }
}

/// What [`fold_constant_branches`] knows: the `bool` values known, the integer and finite float
/// constants, and whether it folded anything.
struct Fold<'m> {
    m: &'m Module,
    values: HashMap<ValueId, bool>,
    ints: HashMap<ValueId, (Scalar, i128)>,
    floats: HashMap<ValueId, (Scalar, f64)>,
    renames: HashMap<ValueId, ValueId>,
    changed: bool,
}

impl Fold<'_> {
    fn resolve_val(&self, mut v: ValueId) -> ValueId {
        while let Some(&next) = self.renames.get(&v) {
            if next == v {
                break;
            }
            v = next;
        }
        v
    }

    fn propagate_known(&mut self, dst: ValueId, src: ValueId) {
        let src = self.resolve_val(src);
        if let Some(&b) = self.values.get(&src) {
            self.values.insert(dst, b);
        }
        if let Some(&iv) = self.ints.get(&src) {
            self.ints.insert(dst, iv);
        }
        if let Some(&fv) = self.floats.get(&src) {
            self.floats.insert(dst, fv);
        }
    }
    fn record_const(&mut self, v: ValueId, c: &Const) {
        if let Const::Bool(b) = *c {
            self.values.insert(v, b);
        } else if let Some(k) = int_const(c) {
            self.ints.insert(v, k);
        } else if let Some(f) = float_const(c) {
            self.floats.insert(v, f);
        }
    }

    /// The value of `op` on `a` and `b`, where they settle it.
    fn binary(&self, op: BinOp, a: ValueId, b: ValueId) -> Option<bool> {
        let (x, y) = (self.values.get(&a).copied(), self.values.get(&b).copied());
        match op {
            BinOp::And if x == Some(false) || y == Some(false) => return Some(false),
            BinOp::And => return x.zip(y).map(|(x, y)| x && y),
            BinOp::Or if x == Some(true) || y == Some(true) => return Some(true),
            BinOp::Or => return x.zip(y).map(|(x, y)| x || y),
            BinOp::Eq if x.is_some() && y.is_some() => return Some(x == y),
            BinOp::Ne if x.is_some() && y.is_some() => return Some(x != y),
            _ => {}
        }
        if let (Some(&(sa, x)), Some(&(sb, y))) = (self.ints.get(&a), self.ints.get(&b))
            && sa == sb
        {
            return Some(match op {
                BinOp::Eq => x == y,
                BinOp::Ne => x != y,
                BinOp::Lt => x < y,
                BinOp::Le => x <= y,
                BinOp::Gt => x > y,
                BinOp::Ge => x >= y,
                _ => return None,
            });
        }
        if let (Some(&(sa, x)), Some(&(sb, y))) = (self.floats.get(&a), self.floats.get(&b))
            && sa == sb
        {
            return Some(match op {
                BinOp::Eq => x == y,
                BinOp::Ne => x != y,
                BinOp::Lt => x < y,
                BinOp::Le => x <= y,
                BinOp::Gt => x > y,
                BinOp::Ge => x >= y,
                _ => return None,
            });
        }
        None
    }

    /// Folds `b`. `self.values` are the `bool` values known; `locals` the `bool` each local
    /// holds where that's known (a local whose address isn't `taken`, which only its own stores
    /// write).
    fn block(&mut self, b: Block, locals: &mut HashMap<LocalId, bool>, taken: &[bool]) -> Block {
        let mut out = Vec::with_capacity(b.len());
        for mut s in b {
            if !self.renames.is_empty() {
                s.for_each_value_mut(&mut |v| {
                    let mut cur = *v;
                    while let Some(&next) = self.renames.get(&cur) {
                        if next == cur {
                            break;
                        }
                        cur = next;
                    }
                    *v = cur;
                });
            }
            match s {
                Stmt::Let(v, Expr::Const(c)) => {
                    self.record_const(v, &c);
                    out.push(Stmt::Let(v, Expr::Const(c)));
                }
                Stmt::Let(v, Expr::Unary(UnOp::Neg, x))
                    if let Some(&(s, f)) = self.floats.get(&x) =>
                {
                    let nf = -f;
                    let c = match s {
                        Scalar::F32 => Const::F32(nf as f32),
                        Scalar::F64 => Const::F64(nf),
                        Scalar::F16 => Const::F16(nf as f32),
                        _ => unreachable!(),
                    };
                    self.floats.insert(v, (s, nf));
                    self.changed = true;
                    out.push(Stmt::Let(v, Expr::Const(c)));
                }
                Stmt::Let(v, Expr::Binary(op, a, b)) if let Some(c) = self.binary(op, a, b) => {
                    self.values.insert(v, c);
                    self.changed = true;
                    out.push(Stmt::Let(v, Expr::Const(Const::Bool(c))));
                }
                Stmt::Let(v, Expr::Unary(UnOp::Not, x)) if self.values.contains_key(&x) => {
                    let c = !self.values[&x];
                    self.values.insert(v, c);
                    self.changed = true;
                    out.push(Stmt::Let(v, Expr::Const(Const::Bool(c))));
                }
                Stmt::Let(v, Expr::Select { cond, if_true, if_false })
                    if let Some(&c) = self.values.get(&cond) =>
                {
                    let chosen = if c { if_true } else { if_false };
                    if let Some(&bval) = self.values.get(&chosen) {
                        self.values.insert(v, bval);
                        self.changed = true;
                        out.push(Stmt::Let(v, Expr::Const(Const::Bool(bval))));
                    } else if let Some(&(sc, iv)) = self.ints.get(&chosen) {
                        self.ints.insert(v, (sc, iv));
                        let cval = match sc {
                            Scalar::I32 => Const::I32(iv as i32),
                            Scalar::U32 => Const::U32(iv as u32),
                            Scalar::I64 => Const::I64(iv as i64),
                            Scalar::U64 => Const::U64(iv as u64),
                            s => Const::Small(s, iv as i64),
                        };
                        self.changed = true;
                        out.push(Stmt::Let(v, Expr::Const(cval)));
                    } else if let Some(&(sc, fv)) = self.floats.get(&chosen) {
                        self.floats.insert(v, (sc, fv));
                        let cval = match sc {
                            Scalar::F32 => Const::F32(fv as f32),
                            Scalar::F64 => Const::F64(fv),
                            Scalar::F16 => Const::F16(fv as f32),
                            _ => unreachable!(),
                        };
                        self.changed = true;
                        out.push(Stmt::Let(v, Expr::Const(cval)));
                    } else {
                        out.push(Stmt::Let(v, Expr::Select { cond, if_true, if_false }));
                    }
                }
                Stmt::Let(v, Expr::Load(p))
                    if p.path.is_empty()
                        && let Some(&c) = p.root_local().and_then(|l| locals.get(&l)) =>
                {
                    self.values.insert(v, c);
                    self.changed = true;
                    out.push(Stmt::Let(v, Expr::Const(Const::Bool(c))));
                }
                Stmt::Let(v, Expr::Load(ref p))
                    if let Some(c) = const_data_at(self.m, p, &self.ints) =>
                {
                    self.record_const(v, &c);
                    self.changed = true;
                    out.push(Stmt::Let(v, Expr::Const(c)));
                }
                Stmt::Store(p, v) => {
                    if let Some(l) = p.root_local() {
                        match self.values.get(&v) {
                            Some(&c) if p.path.is_empty() && !taken[l.index()] => {
                                locals.insert(l, c);
                            }
                            _ => {
                                locals.remove(&l);
                            }
                        }
                    }
                    out.push(Stmt::Store(p, v));
                }
                Stmt::If { cond, then, else_, results } => {
                    match self.values.get(&cond).copied() {
                        Some(c) => {
                            self.changed = true;
                            let taken_branch = if c { then } else { else_ };
                            let mut folded = self.block(taken_branch, locals, taken);
                            if !results.is_empty()
                                && matches!(folded.last(), Some(Stmt::Yield(ys)) if ys.len() == results.len())
                            {
                                if let Some(Stmt::Yield(ys)) = folded.pop() {
                                    for (&rv, yv) in results.iter().zip(ys.into_iter()) {
                                        let yv = self.resolve_val(yv);
                                        self.propagate_known(rv, yv);
                                        self.renames.insert(rv, yv);
                                    }
                                }
                            }
                            out.extend(folded);
                        }
                        None => {
                            // A local is known after the `if` where both branches leave it the same.
                            let mut on_else = locals.clone();
                            let then = self.block(then, locals, taken);
                            let else_ = self.block(else_, &mut on_else, taken);
                            locals.retain(|l, c| on_else.get(l) == Some(c));
                            if !results.is_empty()
                                && let (Some(Stmt::Yield(ty)), Some(Stmt::Yield(ey))) =
                                    (then.last(), else_.last())
                                && ty.len() == results.len()
                                && ey.len() == results.len()
                            {
                                for (i, &rv) in results.iter().enumerate() {
                                    let tv = self.resolve_val(ty[i]);
                                    let ev = self.resolve_val(ey[i]);
                                    if let (Some(&bt), Some(&be)) =
                                        (self.values.get(&tv), self.values.get(&ev))
                                        && bt == be
                                    {
                                        self.values.insert(rv, bt);
                                    }
                                    if let (Some(&it), Some(&ie)) =
                                        (self.ints.get(&tv), self.ints.get(&ev))
                                        && it == ie
                                    {
                                        self.ints.insert(rv, it);
                                    }
                                    if let (Some(&ft), Some(&fe)) =
                                        (self.floats.get(&tv), self.floats.get(&ev))
                                        && ft.0 == fe.0
                                        && ft.1.to_bits() == fe.1.to_bits()
                                    {
                                        self.floats.insert(rv, ft);
                                    }
                                }
                            }
                            out.push(Stmt::If { cond, then, else_, results });
                        }
                    }
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    // A local the loop stores to holds what the pass before left, in it and
                    // after it: unknown.
                    let mut stored = Vec::new();
                    for b in [&body, &continuing] {
                        visit::walk(b, &mut |s| {
                            if let Stmt::Store(p, _) = s
                                && let Some(l) = p.root_local()
                            {
                                stored.push(l);
                            }
                        });
                    }
                    stored.iter().for_each(|l| {
                        locals.remove(l);
                    });
                    let body = self.block(body, locals, taken);
                    // The continuing block is reached by each `continue` too, not only from the
                    // body's end, so what the body's end knows of them isn't known there.
                    stored.iter().for_each(|l| {
                        locals.remove(l);
                    });
                    let continuing = self.block(continuing, locals, taken);
                    stored.iter().for_each(|l| {
                        locals.remove(l);
                    });
                    out.push(Stmt::Loop { iter_args, body, continuing, results });
                }
                s => out.push(s),
            }
            // What follows a branch that always leaves the block never runs.
            if matches!(
                out.last(),
                Some(Stmt::Return(_) | Stmt::Break(_) | Stmt::Continue(_) | Stmt::Trap)
            ) {
                break;
            }
        }
        out
    }
}

