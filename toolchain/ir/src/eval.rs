//! Structured SSA IR Reference Interpreter (`docs/plans/compiler-architecture.md` Phase 11).
//!
//! Executes unoptimized and optimized `wrela_ir` functions directly in Rust with exact IEEE-754
//! semantics, optional GPU flush-to-zero (FTZ) subnormal modeling, and explicit NaN tracking.
//! Powers automated translation validation and cross-target differential fuzzing in [`crate::verify_opt`].

use crate::*;

const MAX_LOOP_ITERS: usize = 65_536;

/// Floating-point evaluation mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalMode {
    /// Strict IEEE-754 round-to-nearest-even with subnormals preserved (CPU / WASM / `@strict`).
    CpuIeee,
    /// GPU flush-to-zero on subnormal `f32` results (`|x| < f32::MIN_POSITIVE -> ±0.0`).
    GpuFtz,
}

/// Runtime value inside the IR reference interpreter.
#[derive(Clone, Debug, PartialEq)]
pub enum EvalValue {
    Bool(bool),
    I32(i32),
    U32(u32),
    F32(f32),
    F64(f64),
    Vec(Vec<EvalValue>),
    Array(Vec<EvalValue>),
    Struct(Vec<EvalValue>),
}

impl EvalValue {
    pub fn as_bool(&self) -> Result<bool> {
        match self {
            EvalValue::Bool(b) => Ok(*b),
            _ => Err(Error::internal("eval: expected bool")),
        }
    }

    pub fn as_f32(&self) -> Result<f32> {
        match self {
            EvalValue::F32(x) => Ok(*x),
            _ => Err(Error::internal("eval: expected f32")),
        }
    }

    pub fn as_i32(&self) -> Result<i32> {
        match self {
            EvalValue::I32(x) => Ok(*x),
            _ => Err(Error::internal("eval: expected i32")),
        }
    }

    pub fn as_u32(&self) -> Result<u32> {
        match self {
            EvalValue::U32(x) => Ok(*x),
            _ => Err(Error::internal("eval: expected u32")),
        }
    }

    pub fn vec3(x: f32, y: f32, z: f32) -> Self {
        EvalValue::Vec(vec![EvalValue::F32(x), EvalValue::F32(y), EvalValue::F32(z)])
    }

    pub fn vec4(a: f32, b: f32, c: f32, d: f32) -> Self {
        EvalValue::Vec(vec![
            EvalValue::F32(a),
            EvalValue::F32(b),
            EvalValue::F32(c),
            EvalValue::F32(d),
        ])
    }

    /// Bit-exact equality (distinguishing `-0.0` vs `+0.0`, treating any two `NaN`s as equal).
    pub fn bit_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (EvalValue::Bool(a), EvalValue::Bool(b)) => a == b,
            (EvalValue::I32(a), EvalValue::I32(b)) => a == b,
            (EvalValue::U32(a), EvalValue::U32(b)) => a == b,
            (EvalValue::F32(a), EvalValue::F32(b)) => {
                (a.is_nan() && b.is_nan()) || (a.to_bits() == b.to_bits())
            }
            (EvalValue::F64(a), EvalValue::F64(b)) => {
                (a.is_nan() && b.is_nan()) || (a.to_bits() == b.to_bits())
            }
            (EvalValue::Vec(a), EvalValue::Vec(b))
            | (EvalValue::Array(a), EvalValue::Array(b))
            | (EvalValue::Struct(a), EvalValue::Struct(b)) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.bit_eq(y))
            }
            _ => false,
        }
    }

    /// Maximum element-wise absolute difference between two numeric values (returns `None` on
    /// NaN/Inf mismatch or type mismatch).
    pub fn max_abs_diff(&self, other: &Self) -> Option<f64> {
        match (self, other) {
            (EvalValue::Bool(a), EvalValue::Bool(b)) => Some(if a == b { 0.0 } else { f64::INFINITY }),
            (EvalValue::I32(a), EvalValue::I32(b)) => Some((i64::from(*a) - i64::from(*b)).abs() as f64),
            (EvalValue::U32(a), EvalValue::U32(b)) => Some((i64::from(*a) - i64::from(*b)).abs() as f64),
            (EvalValue::F32(a), EvalValue::F32(b)) => {
                if a.is_nan() && b.is_nan() {
                    Some(0.0)
                } else if a.is_infinite() && b.is_infinite() && a.signum() == b.signum() {
                    Some(0.0)
                } else if !a.is_finite() || !b.is_finite() {
                    None
                } else {
                    Some((f64::from(*a) - f64::from(*b)).abs())
                }
            }
            (EvalValue::F64(a), EvalValue::F64(b)) => {
                if a.is_nan() && b.is_nan() {
                    Some(0.0)
                } else if !a.is_finite() || !b.is_finite() {
                    None
                } else {
                    Some((a - b).abs())
                }
            }
            (EvalValue::Vec(a), EvalValue::Vec(b))
            | (EvalValue::Array(a), EvalValue::Array(b))
            | (EvalValue::Struct(a), EvalValue::Struct(b)) => {
                if a.len() != b.len() {
                    return None;
                }
                let mut mx = 0.0f64;
                for (x, y) in a.iter().zip(b.iter()) {
                    mx = mx.max(x.max_abs_diff(y)?);
                }
                Some(mx)
            }
            _ => None,
        }
    }
}

/// Output of evaluating an IR function.
#[derive(Clone, Debug)]
pub struct EvalOutcome {
    pub value: Option<EvalValue>,
    pub saw_nan: bool,
}

enum Flow {
    Next,
    Return(Option<EvalValue>),
    Yield(Vec<EvalValue>),
    Break(Vec<EvalValue>),
    Continue(Vec<EvalValue>),
}

/// Evaluates function `f` in `m` with `args` under `mode`.
pub fn eval_function(
    m: &Module,
    f: FuncId,
    args: &[EvalValue],
    mode: EvalMode,
) -> Result<EvalOutcome> {
    let func = &m.functions[f.index()];
    if args.len() != func.params.len() {
        return Err(Error::internal(format!(
            "eval `{}`: expected {} args, got {}",
            func.name,
            func.params.len(),
            args.len()
        )));
    }
    let mut vals: Vec<Option<EvalValue>> = vec![None; func.values.len()];
    let mut locals: Vec<EvalValue> = func.locals.iter().map(|l| zero_of(&m.types, l.ty)).collect();
    let mut params = args.to_vec();
    let mut saw_nan = false;

    let mut ctx = EvalCtx { m, vals: &mut vals, locals: &mut locals, params: &mut params, mode, saw_nan: &mut saw_nan };
    let flow = ctx.eval_block(&func.body)?;
    let value = match flow {
        Flow::Return(v) => v,
        Flow::Next => None,
        _ => return Err(Error::internal("eval: unexpected control flow at function top level")),
    };
    Ok(EvalOutcome { value, saw_nan })
}

struct EvalCtx<'a> {
    m: &'a Module,
    vals: &'a mut [Option<EvalValue>],
    locals: &'a mut [EvalValue],
    params: &'a mut [EvalValue],
    mode: EvalMode,
    saw_nan: &'a mut bool,
}

impl EvalCtx<'_> {
    fn norm_f32(&mut self, x: f32) -> f32 {
        if x.is_nan() {
            *self.saw_nan = true;
            return x;
        }
        if self.mode == EvalMode::GpuFtz && x != 0.0 && x.abs() < f32::MIN_POSITIVE {
            0.0f32.copysign(x)
        } else {
            x
        }
    }

    fn get(&self, v: ValueId) -> Result<EvalValue> {
        self.vals
            .get(v.index())
            .and_then(|o| o.clone())
            .ok_or_else(|| Error::internal(format!("eval: undefined value v{}", v.0)))
    }

    fn eval_block(&mut self, b: &Block) -> Result<Flow> {
        for s in b {
            match s {
                Stmt::At(_) => {}
                Stmt::Let(v, e) => {
                    if let Some(val) = self.eval_expr(e)? {
                        self.vals[v.index()] = Some(val);
                    }
                }
                Stmt::Eval(e) => {
                    let _ = self.eval_expr(e)?;
                }
                Stmt::Store(place, val_id) => {
                    let val = self.get(*val_id)?;
                    self.store_place(place, val)?;
                }
                Stmt::If { cond, then, else_, results } => {
                    let c = self.get(*cond)?.as_bool()?;
                    let branch = if c { then } else { else_ };
                    match self.eval_block(branch)? {
                        Flow::Next => {}
                        Flow::Yield(ys) => {
                            if ys.len() != results.len() {
                                return Err(Error::internal("eval: If yield arity mismatch"));
                            }
                            for (&r, y) in results.iter().zip(ys) {
                                self.vals[r.index()] = Some(y);
                            }
                        }
                        other => return Ok(other),
                    }
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    for &(iv, ia) in iter_args {
                        self.vals[ia.index()] = Some(self.get(iv)?);
                    }
                    let mut iters = 0usize;
                    loop {
                        iters += 1;
                        if iters > MAX_LOOP_ITERS {
                            return Err(Error::internal("eval: loop exceeded fuel"));
                        }
                        match self.eval_block(body)? {
                            Flow::Next => {}
                            Flow::Yield(next_args) | Flow::Continue(next_args) => {
                                if !continuing.is_empty() {
                                    match self.eval_block(continuing)? {
                                        Flow::Next => {
                                            for (&(_, ia), nv) in iter_args.iter().zip(next_args) {
                                                self.vals[ia.index()] = Some(nv);
                                            }
                                        }
                                        Flow::Yield(c_args) => {
                                            for (&(_, ia), nv) in iter_args.iter().zip(c_args) {
                                                self.vals[ia.index()] = Some(nv);
                                            }
                                        }
                                        Flow::Break(bvals) => {
                                            for (&r, bv) in results.iter().zip(bvals) {
                                                self.vals[r.index()] = Some(bv);
                                            }
                                            break;
                                        }
                                        Flow::Return(rv) => return Ok(Flow::Return(rv)),
                                        Flow::Continue(_) => {}
                                    }
                                } else {
                                    for (&(_, ia), nv) in iter_args.iter().zip(next_args) {
                                        self.vals[ia.index()] = Some(nv);
                                    }
                                }
                                continue;
                            }
                            Flow::Break(bvals) => {
                                for (&r, bv) in results.iter().zip(bvals) {
                                    self.vals[r.index()] = Some(bv);
                                }
                                break;
                            }
                            Flow::Return(rv) => return Ok(Flow::Return(rv)),
                        }
                        if !continuing.is_empty() {
                            match self.eval_block(continuing)? {
                                Flow::Next => {}
                                Flow::Yield(c_args) => {
                                    for (&(_, ia), nv) in iter_args.iter().zip(c_args) {
                                        self.vals[ia.index()] = Some(nv);
                                    }
                                }
                                Flow::Break(bvals) => {
                                    for (&r, bv) in results.iter().zip(bvals) {
                                        self.vals[r.index()] = Some(bv);
                                    }
                                    break;
                                }
                                Flow::Return(rv) => return Ok(Flow::Return(rv)),
                                Flow::Continue(_) => {}
                            }
                        }
                    }
                }
                Stmt::Yield(ys) => {
                    let vs: Result<Vec<EvalValue>> = ys.iter().map(|v| self.get(*v)).collect();
                    return Ok(Flow::Yield(vs?));
                }
                Stmt::Break(bs) => {
                    let vs: Result<Vec<EvalValue>> = bs.iter().map(|v| self.get(*v)).collect();
                    return Ok(Flow::Break(vs?));
                }
                Stmt::Continue(cs) => {
                    let vs: Result<Vec<EvalValue>> = cs.iter().map(|v| self.get(*v)).collect();
                    return Ok(Flow::Continue(vs?));
                }
                Stmt::Return(v) => {
                    let rv = match v {
                        Some(id) => Some(self.get(*id)?),
                        None => None,
                    };
                    return Ok(Flow::Return(rv));
                }
                Stmt::Trap => return Err(Error::internal("eval: hit Stmt::Trap")),
            }
        }
        Ok(Flow::Next)
    }

    fn load_place(&self, p: &Place) -> Result<EvalValue> {
        let mut cur = match &p.root {
            PlaceRoot::Local(l) => self.locals[l.index()].clone(),
            PlaceRoot::Param(i) => self.params[*i as usize].clone(),
            _ => return Err(Error::internal("eval: unsupported place root")),
        };
        for proj in &p.path {
            cur = match proj {
                Proj::Field(k) => extract_index(&cur, *k as usize)?,
                Proj::Index(iv) => {
                    let idx = match self.get(*iv)? {
                        EvalValue::I32(i) => i as usize,
                        EvalValue::U32(u) => u as usize,
                        _ => return Err(Error::internal("eval: non-int index")),
                    };
                    extract_index(&cur, idx)?
                }
                _ => cur,
            };
        }
        Ok(cur)
    }

    fn store_place(&mut self, p: &Place, val: EvalValue) -> Result<()> {
        let indices: Vec<usize> = p
            .path
            .iter()
            .filter_map(|proj| match proj {
                Proj::Field(k) => Some(Ok(*k as usize)),
                Proj::Index(iv) => Some(match self.get(*iv) {
                    Ok(EvalValue::I32(i)) => Ok(i as usize),
                    Ok(EvalValue::U32(u)) => Ok(u as usize),
                    _ => Err(Error::internal("eval: non-int store index")),
                }),
                _ => None,
            })
            .collect::<Result<Vec<_>>>()?;
        let root = match &p.root {
            PlaceRoot::Local(l) => &mut self.locals[l.index()],
            PlaceRoot::Param(i) => &mut self.params[*i as usize],
            _ => return Err(Error::internal("eval: unsupported store root")),
        };
        write_at_path(root, &indices, val)
    }

    fn eval_expr(&mut self, e: &Expr) -> Result<Option<EvalValue>> {
        let v = match e {
            Expr::Const(c) => match c {
                Const::Bool(b) => EvalValue::Bool(*b),
                Const::I32(x) => EvalValue::I32(*x),
                Const::U32(x) => EvalValue::U32(*x),
                Const::F32(x) => EvalValue::F32(self.norm_f32(*x)),
                Const::F16(x) => EvalValue::F32(self.norm_f32(*x)),
                Const::F64(x) => EvalValue::F64(*x),
                Const::I64(x) => EvalValue::I32(*x as i32),
                Const::U64(x) => EvalValue::U32(*x as u32),
                Const::Small(_, x) => EvalValue::I32(*x as i32),
            },
            Expr::Zero(t) => zero_of(&self.m.types, *t),
            Expr::Param(i) => self.params[*i as usize].clone(),
            Expr::Load(p) => self.load_place(p)?,
            Expr::Unary(op, a) => {
                let va = self.get(*a)?;
                self.eval_unary(*op, va)?
            }
            Expr::Binary(op, a, b) => {
                let (va, vb) = (self.get(*a)?, self.get(*b)?);
                self.eval_binary(*op, va, vb)?
            }
            Expr::Select { cond, if_true, if_false } => {
                let c = self.get(*cond)?.as_bool()?;
                if c { self.get(*if_true)? } else { self.get(*if_false)? }
            }
            Expr::Splat(a, n) => {
                let va = self.get(*a)?;
                EvalValue::Vec(vec![va; *n as usize])
            }
            Expr::Swizzle(a, comps) => {
                let va = self.get(*a)?;
                let mut out = Vec::with_capacity(comps.len());
                for &c in comps {
                    out.push(extract_index(&va, c as usize)?);
                }
                EvalValue::Vec(out)
            }
            Expr::Extract(a, k) => {
                let va = self.get(*a)?;
                extract_index(&va, *k as usize)?
            }
            Expr::ExtractDyn(a, i) => {
                let va = self.get(*a)?;
                let idx = match self.get(*i)? {
                    EvalValue::I32(x) => x as usize,
                    EvalValue::U32(x) => x as usize,
                    _ => return Err(Error::internal("eval: ExtractDyn index")),
                };
                extract_index(&va, idx)?
            }
            Expr::Construct(ty, xs) => {
                let parts: Result<Vec<EvalValue>> = xs.iter().map(|x| self.get(*x)).collect();
                let parts = parts?;
                match self.m.types.get(*ty) {
                    TypeDef::Vector(..) => {
                        let mut flat = Vec::new();
                        for p in parts {
                            match p {
                                EvalValue::Vec(vs) => flat.extend(vs),
                                other => flat.push(other),
                            }
                        }
                        EvalValue::Vec(flat)
                    }
                    TypeDef::Array(..) => EvalValue::Array(parts),
                    TypeDef::Struct { .. } => EvalValue::Struct(parts),
                    _ => EvalValue::Struct(parts),
                }
            }
            Expr::Convert(a, s) => {
                let va = self.get(*a)?;
                self.eval_convert(va, *s)?
            }
            Expr::Bitcast(a, s) => {
                let va = self.get(*a)?;
                let bits = match va {
                    EvalValue::F32(x) => x.to_bits(),
                    EvalValue::I32(x) => x as u32,
                    EvalValue::U32(x) => x,
                    _ => return Err(Error::internal("eval: unsupported bitcast input")),
                };
                match s {
                    Scalar::F32 => EvalValue::F32(self.norm_f32(f32::from_bits(bits))),
                    Scalar::I32 => EvalValue::I32(bits as i32),
                    Scalar::U32 => EvalValue::U32(bits),
                    _ => return Err(Error::internal("eval: unsupported bitcast target")),
                }
            }
            Expr::Builtin(b, xs) => {
                let args: Result<Vec<EvalValue>> = xs.iter().map(|x| self.get(*x)).collect();
                self.eval_builtin(*b, &args?)?
            }
            Expr::Call(fid, xs) => {
                let args: Result<Vec<EvalValue>> = xs
                    .iter()
                    .map(|x| match x {
                        Arg::Value(v) => self.get(*v),
                        Arg::Place(p) => self.load_place(p),
                    })
                    .collect();
                let res = eval_function(self.m, *fid, &args?, self.mode)?;
                if res.saw_nan {
                    *self.saw_nan = true;
                }
                return Ok(res.value);
            }
            Expr::Barrier => return Ok(None),
            _ => return Err(Error::internal(format!("eval: unsupported expr {e:?}"))),
        };
        Ok(Some(v))
    }

    fn eval_unary(&mut self, op: UnOp, a: EvalValue) -> Result<EvalValue> {
        match (op, a) {
            (UnOp::Neg, EvalValue::F32(x)) => Ok(EvalValue::F32(self.norm_f32(-x))),
            (UnOp::Neg, EvalValue::F64(x)) => Ok(EvalValue::F64(-x)),
            (UnOp::Neg, EvalValue::I32(x)) => Ok(EvalValue::I32(x.wrapping_neg())),
            (UnOp::Not, EvalValue::Bool(b)) => Ok(EvalValue::Bool(!b)),
            (UnOp::Not, EvalValue::I32(x)) => Ok(EvalValue::I32(!x)),
            (UnOp::Not, EvalValue::U32(x)) => Ok(EvalValue::U32(!x)),
            (op, EvalValue::Vec(xs)) => {
                let out: Result<Vec<_>> = xs.into_iter().map(|x| self.eval_unary(op, x)).collect();
                Ok(EvalValue::Vec(out?))
            }
            _ => Err(Error::internal("eval: unsupported unary op")),
        }
    }

    fn eval_binary(&mut self, op: BinOp, a: EvalValue, b: EvalValue) -> Result<EvalValue> {
        match (a, b) {
            (EvalValue::Vec(xs), EvalValue::Vec(ys)) if xs.len() == ys.len() => {
                let out: Result<Vec<_>> = xs
                    .into_iter()
                    .zip(ys)
                    .map(|(x, y)| self.eval_binary(op, x, y))
                    .collect();
                Ok(EvalValue::Vec(out?))
            }
            (EvalValue::F32(x), EvalValue::F32(y)) => {
                let out = match op {
                    BinOp::Add => EvalValue::F32(self.norm_f32(x + y)),
                    BinOp::Sub => EvalValue::F32(self.norm_f32(x - y)),
                    BinOp::Mul => EvalValue::F32(self.norm_f32(x * y)),
                    BinOp::Div => EvalValue::F32(self.norm_f32(x / y)),
                    BinOp::Rem => EvalValue::F32(self.norm_f32(x % y)),
                    BinOp::Eq => EvalValue::Bool(x == y),
                    BinOp::Ne => EvalValue::Bool(x != y),
                    BinOp::Lt => EvalValue::Bool(x < y),
                    BinOp::Le => EvalValue::Bool(x <= y),
                    BinOp::Gt => EvalValue::Bool(x > y),
                    BinOp::Ge => EvalValue::Bool(x >= y),
                    _ => return Err(Error::internal(format!("eval: bad f32 op {op:?}"))),
                };
                Ok(out)
            }
            (EvalValue::I32(x), EvalValue::I32(y)) => Ok(match op {
                BinOp::Add | BinOp::WrappingAdd => EvalValue::I32(x.wrapping_add(y)),
                BinOp::Sub | BinOp::WrappingSub => EvalValue::I32(x.wrapping_sub(y)),
                BinOp::Mul | BinOp::WrappingMul => EvalValue::I32(x.wrapping_mul(y)),
                BinOp::Div => EvalValue::I32(if y == 0 { 0 } else { x.wrapping_div(y) }),
                BinOp::Rem => EvalValue::I32(if y == 0 { 0 } else { x.wrapping_rem(y) }),
                BinOp::BitAnd => EvalValue::I32(x & y),
                BinOp::BitOr => EvalValue::I32(x | y),
                BinOp::BitXor => EvalValue::I32(x ^ y),
                BinOp::Eq => EvalValue::Bool(x == y),
                BinOp::Ne => EvalValue::Bool(x != y),
                BinOp::Lt => EvalValue::Bool(x < y),
                BinOp::Le => EvalValue::Bool(x <= y),
                BinOp::Gt => EvalValue::Bool(x > y),
                BinOp::Ge => EvalValue::Bool(x >= y),
                _ => return Err(Error::internal(format!("eval: bad i32 op {op:?}"))),
            }),
            (EvalValue::U32(x), EvalValue::U32(y)) => Ok(match op {
                BinOp::Add | BinOp::WrappingAdd => EvalValue::U32(x.wrapping_add(y)),
                BinOp::Sub | BinOp::WrappingSub => EvalValue::U32(x.wrapping_sub(y)),
                BinOp::Mul | BinOp::WrappingMul => EvalValue::U32(x.wrapping_mul(y)),
                BinOp::Div => EvalValue::U32(if y == 0 { 0 } else { x / y }),
                BinOp::Rem => EvalValue::U32(if y == 0 { 0 } else { x % y }),
                BinOp::BitAnd => EvalValue::U32(x & y),
                BinOp::BitOr => EvalValue::U32(x | y),
                BinOp::BitXor => EvalValue::U32(x ^ y),
                BinOp::Shl => EvalValue::U32(x.wrapping_shl(y)),
                BinOp::Shr => EvalValue::U32(x.wrapping_shr(y)),
                BinOp::Eq => EvalValue::Bool(x == y),
                BinOp::Ne => EvalValue::Bool(x != y),
                BinOp::Lt => EvalValue::Bool(x < y),
                BinOp::Le => EvalValue::Bool(x <= y),
                BinOp::Gt => EvalValue::Bool(x > y),
                BinOp::Ge => EvalValue::Bool(x >= y),
                _ => return Err(Error::internal(format!("eval: bad u32 op {op:?}"))),
            }),
            (EvalValue::Bool(x), EvalValue::Bool(y)) => Ok(match op {
                BinOp::And | BinOp::BitAnd => EvalValue::Bool(x && y),
                BinOp::Or | BinOp::BitOr => EvalValue::Bool(x || y),
                BinOp::BitXor | BinOp::Ne => EvalValue::Bool(x ^ y),
                BinOp::Eq => EvalValue::Bool(x == y),
                _ => return Err(Error::internal(format!("eval: bad bool op {op:?}"))),
            }),
            _ => Err(Error::internal(format!("eval: mismatched binary operands for {op:?}"))),
        }
    }

    fn eval_convert(&mut self, a: EvalValue, s: Scalar) -> Result<EvalValue> {
        match a {
            EvalValue::Vec(xs) => {
                let out: Result<Vec<_>> = xs.into_iter().map(|x| self.eval_convert(x, s)).collect();
                Ok(EvalValue::Vec(out?))
            }
            EvalValue::F32(x) => Ok(match s {
                Scalar::F32 => EvalValue::F32(self.norm_f32(x)),
                Scalar::F16 => EvalValue::F32(f32_from_f16_bits(f16_bits_from_f32(x))),
                Scalar::F64 => EvalValue::F64(f64::from(x)),
                Scalar::I32 => EvalValue::I32(x as i32),
                Scalar::U32 => EvalValue::U32(x as u32),
                _ => return Err(Error::internal("eval: unsupported f32 convert")),
            }),
            EvalValue::I32(x) => Ok(match s {
                Scalar::F32 => EvalValue::F32(x as f32),
                Scalar::U32 => EvalValue::U32(x as u32),
                Scalar::I32 => EvalValue::I32(x),
                _ => return Err(Error::internal("eval: unsupported i32 convert")),
            }),
            EvalValue::U32(x) => Ok(match s {
                Scalar::F32 => EvalValue::F32(x as f32),
                Scalar::I32 => EvalValue::I32(x as i32),
                Scalar::U32 => EvalValue::U32(x),
                _ => return Err(Error::internal("eval: unsupported u32 convert")),
            }),
            _ => Err(Error::internal("eval: unsupported convert")),
        }
    }

    fn eval_builtin(&mut self, b: Builtin, args: &[EvalValue]) -> Result<EvalValue> {
        // Vector reductions first:
        match b {
            Builtin::Dot => {
                let (EvalValue::Vec(xs), EvalValue::Vec(ys)) = (&args[0], &args[1]) else {
                    return Err(Error::internal("eval: dot expects vec"));
                };
                let mut acc = 0.0f32;
                for (x, y) in xs.iter().zip(ys.iter()) {
                    let prod = self.norm_f32(x.as_f32()? * y.as_f32()?);
                    acc = self.norm_f32(acc + prod);
                }
                return Ok(EvalValue::F32(acc));
            }
            Builtin::Length => {
                let EvalValue::Vec(xs) = &args[0] else {
                    return Ok(EvalValue::F32(self.norm_f32(args[0].as_f32()?.abs())));
                };
                let mut acc = 0.0f32;
                for x in xs {
                    let v = x.as_f32()?;
                    let sq = self.norm_f32(v * v);
                    acc = self.norm_f32(acc + sq);
                }
                return Ok(EvalValue::F32(self.norm_f32(acc.sqrt())));
            }
            Builtin::Distance => {
                let (EvalValue::Vec(xs), EvalValue::Vec(ys)) = (&args[0], &args[1]) else {
                    return Err(Error::internal("eval: distance expects vec"));
                };
                let mut acc = 0.0f32;
                for (x, y) in xs.iter().zip(ys.iter()) {
                    let d = self.norm_f32(x.as_f32()? - y.as_f32()?);
                    let sq = self.norm_f32(d * d);
                    acc = self.norm_f32(acc + sq);
                }
                return Ok(EvalValue::F32(self.norm_f32(acc.sqrt())));
            }
            Builtin::Normalize => {
                let EvalValue::Vec(xs) = &args[0] else {
                    return Err(Error::internal("eval: normalize expects vec"));
                };
                let mut acc = 0.0f32;
                for x in xs {
                    let v = x.as_f32()?;
                    acc = self.norm_f32(acc + v * v);
                }
                let inv = self.norm_f32(1.0 / acc.sqrt());
                let out = xs.iter().map(|x| Ok(EvalValue::F32(self.norm_f32(x.as_f32()? * inv)))).collect::<Result<Vec<_>>>()?;
                return Ok(EvalValue::Vec(out));
            }
            Builtin::Pack2x16Float => {
                let EvalValue::Vec(xs) = &args[0] else {
                    return Err(Error::internal("eval: pack2x16float expects vec2<f32>"));
                };
                let lo = u32::from(f16_bits_from_f32(xs[0].as_f32()?));
                let hi = u32::from(f16_bits_from_f32(xs[1].as_f32()?));
                return Ok(EvalValue::U32(lo | (hi << 16)));
            }
            Builtin::Unpack2x16Float => {
                let bits = args[0].as_u32()?;
                let x = f32_from_f16_bits((bits & 0xFFFF) as u16);
                let y = f32_from_f16_bits((bits >> 16) as u16);
                return Ok(EvalValue::Vec(vec![
                    EvalValue::F32(self.norm_f32(x)),
                    EvalValue::F32(self.norm_f32(y)),
                ]));
            }
            Builtin::Pack4x8Unorm => {
                let EvalValue::Vec(xs) = &args[0] else {
                    return Err(Error::internal("eval: pack4x8unorm expects vec4<f32>"));
                };
                let mut packed = 0u32;
                for (i, x) in xs.iter().take(4).enumerate() {
                    let q = (x.as_f32()?.clamp(0.0, 1.0) * 255.0 + 0.5).floor() as u32;
                    packed |= (q & 0xFF) << (i * 8);
                }
                return Ok(EvalValue::U32(packed));
            }
            Builtin::Unpack4x8Unorm => {
                let bits = args[0].as_u32()?;
                let mut out = Vec::with_capacity(4);
                for i in 0..4 {
                    let lane = ((bits >> (i * 8)) & 0xFF) as f32 / 255.0;
                    out.push(EvalValue::F32(self.norm_f32(lane)));
                }
                return Ok(EvalValue::Vec(out));
            }
            _ => {}
        }

        // Element-wise vector map:
        if let Some(EvalValue::Vec(first)) = args.first() {
            let n = first.len();
            let mut out = Vec::with_capacity(n);
            for k in 0..n {
                let lane_args: Vec<EvalValue> = args
                    .iter()
                    .map(|a| match a {
                        EvalValue::Vec(vs) => vs[k].clone(),
                        other => other.clone(),
                    })
                    .collect();
                out.push(self.eval_builtin(b, &lane_args)?);
            }
            return Ok(EvalValue::Vec(out));
        }

        // Scalar element-wise builtins:
        let f = |i: usize| args[i].as_f32();
        let r = match b {
            Builtin::Abs => f(0)?.abs(),
            Builtin::Sqrt => f(0)?.sqrt(),
            Builtin::Min => f(0)?.min(f(1)?),
            Builtin::Max => f(0)?.max(f(1)?),
            Builtin::Clamp => f(0)?.max(f(1)?).min(f(2)?),
            Builtin::Saturate => f(0)?.clamp(0.0, 1.0),
            Builtin::Mix => {
                let (a, b_, t) = (f(0)?, f(1)?, f(2)?);
                a + (b_ - a) * t
            }
            Builtin::Floor => f(0)?.floor(),
            Builtin::Ceil => f(0)?.ceil(),
            Builtin::Trunc => f(0)?.trunc(),
            Builtin::Fract => f(0)? - f(0)?.floor(),
            Builtin::Sin => f(0)?.sin(),
            Builtin::Cos => f(0)?.cos(),
            Builtin::Exp => f(0)?.exp(),
            Builtin::Log => f(0)?.ln(),
            Builtin::Pow => f(0)?.powf(f(1)?),
            Builtin::Sign => {
                let x = f(0)?;
                if x > 0.0 { 1.0 } else if x < 0.0 { -1.0 } else { 0.0 }
            }
            Builtin::Step => if f(1)? < f(0)? { 0.0 } else { 1.0 },
            Builtin::Smoothstep => {
                let (e0, e1, x) = (f(0)?, f(1)?, f(2)?);
                let t = ((x - e0) / (e1 - e0)).clamp(0.0, 1.0);
                t * t * (3.0 - 2.0 * t)
            }
            _ => return Err(Error::internal(format!("eval: unsupported builtin {b:?}"))),
        };
        Ok(EvalValue::F32(self.norm_f32(r)))
    }
}

fn extract_index(v: &EvalValue, idx: usize) -> Result<EvalValue> {
    match v {
        EvalValue::Vec(xs) | EvalValue::Array(xs) | EvalValue::Struct(xs) => {
            xs.get(idx).cloned().ok_or_else(|| Error::internal("eval: extract index out of range"))
        }
        _ => Err(Error::internal("eval: extract from scalar")),
    }
}

fn write_at_path(slot: &mut EvalValue, path: &[usize], val: EvalValue) -> Result<()> {
    if path.is_empty() {
        *slot = val;
        return Ok(());
    }
    match slot {
        EvalValue::Vec(xs) | EvalValue::Array(xs) | EvalValue::Struct(xs) => {
            let next = xs.get_mut(path[0]).ok_or_else(|| Error::internal("eval: store OOB"))?;
            write_at_path(next, &path[1..], val)
        }
        _ => Err(Error::internal("eval: store into scalar")),
    }
}

fn zero_of(types: &Types, ty: TypeId) -> EvalValue {
    match types.get(ty) {
        TypeDef::Scalar(Scalar::Bool) => EvalValue::Bool(false),
        TypeDef::Scalar(Scalar::I32 | Scalar::I64) => EvalValue::I32(0),
        TypeDef::Scalar(Scalar::U32 | Scalar::U64) => EvalValue::U32(0),
        TypeDef::Scalar(Scalar::F32 | Scalar::F16) => EvalValue::F32(0.0),
        TypeDef::Scalar(Scalar::F64) => EvalValue::F64(0.0),
        TypeDef::Vector(s, n) => {
            let st = match s {
                Scalar::Bool => EvalValue::Bool(false),
                Scalar::I32 => EvalValue::I32(0),
                Scalar::U32 => EvalValue::U32(0),
                Scalar::F32 | Scalar::F16 => EvalValue::F32(0.0),
                Scalar::F64 => EvalValue::F64(0.0),
                _ => EvalValue::U32(0),
            };
            EvalValue::Vec(vec![st; *n as usize])
        }
        TypeDef::Array(et, n) => EvalValue::Array(vec![zero_of(types, *et); *n as usize]),
        TypeDef::Struct { fields, .. } => {
            EvalValue::Struct(fields.iter().map(|(_, ft)| zero_of(types, *ft)).collect())
        }
        _ => EvalValue::U32(0),
    }
}

fn f32_from_f16_bits(bits: u16) -> f32 {
    let sign = u32::from((bits >> 15) & 1) << 31;
    let exp = u32::from((bits >> 10) & 0x1f);
    let frac = u32::from(bits & 0x3ff);
    let f32_bits = if exp == 0 {
        if frac == 0 {
            sign
        } else {
            let mut e = -14i32;
            let mut m = frac;
            while (m & 0x400) == 0 {
                m <<= 1;
                e -= 1;
            }
            m &= 0x3ff;
            sign | (((e + 127) as u32) << 23) | (m << 13)
        }
    } else if exp == 31 {
        sign | (0xff << 23) | (frac << 13)
    } else {
        sign | ((exp + 112) << 23) | (frac << 13)
    };
    f32::from_bits(f32_bits)
}

fn f16_bits_from_f32(x: f32) -> u16 {
    let b = x.to_bits();
    let sign = ((b >> 16) & 0x8000) as u16;
    let exp = ((b >> 23) & 0xff) as i32 - 127;
    let frac = b & 0x7fffff;
    if exp > 15 {
        sign | 0x7c00
    } else if exp < -14 {
        sign
    } else {
        sign | (((exp + 15) as u16) << 10) | ((frac >> 13) as u16)
    }
}
