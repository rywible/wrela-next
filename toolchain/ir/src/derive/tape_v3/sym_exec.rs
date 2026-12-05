use super::isa::*;
use super::super::*;
use std::collections::HashMap;

// ============================================================================
// Build-Time Symbolic Executor over `derive::tape::derive`
// ============================================================================

#[derive(Clone, Debug)]
pub(super) enum SymVal {
    Const(SymConst),
    /// Runtime capture value living in `wrapper_fn` (`ValueId`, `TypeId`).
    Cap(ValueId, TypeId),
    /// Lazy reference into a `by_ref` runtime capture place (`&m.field0.field1...`),
    /// avoiding giant intermediate struct copies on the WASM stack!
    PlaceRef(Place, TypeId),
    /// Runtime `u32` capture with known compile-time upper bound (e.g. `min(self.octaves, 8)`).
    BoundedCap(ValueId, TypeId, u32),
    /// Aggregate (struct / vector / array) whose fields may mix `Const` and `Cap`.
    Agg(TypeId, Vec<SymVal>),
    /// Enum variant.
    Variant(TypeId, u32, Option<Box<SymVal>>),
}

#[derive(Clone, Copy, Debug)]
pub(super) enum SymConst {
    Bool(bool),
    I32(i32),
    U32(u32),
    F32(f32),
    F64(f64),
}

impl SymConst {
    fn as_f32(self) -> Option<f32> {
        match self {
            Self::F32(v) => Some(v),
            Self::U32(v) => Some(v as f32),
            Self::I32(v) => Some(v as f32),
            Self::Bool(b) => Some(if b { 1.0 } else { 0.0 }),
            _ => None,
        }
    }
    pub(super) fn as_u32(self) -> Option<u32> {
        match self {
            Self::U32(v) => Some(v),
            Self::I32(v) => Some(v as u32),
            Self::F32(v) => Some(v as u32),
            Self::Bool(b) => Some(u32::from(b)),
            _ => None,
        }
    }
    fn to_ir_const(self) -> Const {
        match self {
            Self::Bool(b) => Const::Bool(b),
            Self::I32(v) => Const::I32(v),
            Self::U32(v) => Const::U32(v),
            Self::F32(v) => Const::F32(v),
            Self::F64(v) => Const::F64(v),
        }
    }
}

pub(super) struct SymState<'a> {
    pub(super) m: &'a Module,
    pub(super) types: Types,
    pub(super) g: Function,
    pub(super) cap_body: Block,
    pub(super) fns: TapeFns,
    pub(super) ops: Vec<BuildOp>,
    pub(super) consts: Vec<ConstOrCap>,
    pub(super) seen: HashMap<(u32, u32, u32, u32, u64), u32>,
    pub(super) seen_pair: HashMap<((u32, u32, u32, u32, u32), (u32, u32, u32, u32, u32)), u32>,
    pub(super) place_cache: HashMap<Place, ValueId>,
    pub(super) u32_const_cache: HashMap<u32, ValueId>,
    pub(super) steps: usize,
    pub(super) speculative_depth: u32,
}

impl<'a> SymState<'a> {
    fn load_cached_place(&mut self, pl: &Place, ty: TypeId) -> ValueId {
        if let Some(&vid) = self.place_cache.get(pl) {
            return vid;
        }
        let vid = self.g.let_(&mut self.cap_body, ty, Expr::Load(pl.clone()));
        self.place_cache.insert(pl.clone(), vid);
        vid
    }

    fn const_u32_vid(&mut self, k: u32) -> ValueId {
        if let Some(&vid) = self.u32_const_cache.get(&k) {
            return vid;
        }
        let u32t = self.types.u32();
        let vid = self.g.let_(&mut self.cap_body, u32t, Expr::Const(Const::U32(k)));
        self.u32_const_cache.insert(k, vid);
        vid
    }

    pub(super) fn push_one(&mut self, code_packed: u32, a: u32, b: u32, c: ConstOrCap) -> u32 {
        let code = code_packed & 0xFFFF;
        let t = code_packed >> 16;
        let ck: u64 = match c {
            ConstOrCap::Const(cv) => u64::from(cv.to_bits()),
            ConstOrCap::Cap(vid) => (1u64 << 32) | u64::from(vid.0),
        };
        let key = (code, a, b, t, ck);
        if let Some(&idx) = self.seen.get(&key) {
            return idx;
        }
        let idx = self.ops.len() as u32;
        self.ops.push(BuildOp { code, a, b, t, c });
        self.seen.insert(key, idx);
        idx
    }

    fn push_two(
        &mut self,
        c1p: u32,
        a1: u32,
        b1: u32,
        k1: ConstOrCap,
        c2p: u32,
        a2: u32,
        b2: u32,
        k2: ConstOrCap,
    ) -> u32 {
        let (c1, t1) = (c1p & 0xFFFF, c1p >> 16);
        let (c2, t2) = (c2p & 0xFFFF, c2p >> 16);
        if let (Some(v1), Some(v2)) = (k1.as_const(), k2.as_const()) {
            let key = ((c1, a1, b1, t1, v1.to_bits()), (c2, a2, b2, t2, v2.to_bits()));
            if let Some(&idx) = self.seen_pair.get(&key) {
                return idx;
            }
            let idx = self.ops.len() as u32;
            self.ops.push(BuildOp { code: c1, a: a1, b: b1, t: t1, c: k1 });
            self.ops.push(BuildOp { code: c2, a: a2, b: b2, t: t2, c: k2 });
            self.seen_pair.insert(key, idx);
            idx
        } else {
            let idx = self.ops.len() as u32;
            self.ops.push(BuildOp { code: c1, a: a1, b: b1, t: t1, c: k1 });
            self.ops.push(BuildOp { code: c2, a: a2, b: b2, t: t2, c: k2 });
            idx
        }
    }

    pub(super) fn push_new(&mut self, code_packed: u32, a: u32, b: u32, c: ConstOrCap) -> u32 {
        let code = code_packed & 0xFFFF;
        let t = code_packed >> 16;
        let idx = self.ops.len() as u32;
        self.ops.push(BuildOp { code, a, b, t, c });
        idx
    }

    fn zero_sym(&self, ty: TypeId) -> SymVal {
        match self.types.get(ty).clone() {
            TypeDef::Scalar(Scalar::Bool) => SymVal::Const(SymConst::Bool(false)),
            TypeDef::Scalar(Scalar::I32) => SymVal::Const(SymConst::I32(0)),
            TypeDef::Scalar(Scalar::U32) => SymVal::Const(SymConst::U32(0)),
            TypeDef::Scalar(Scalar::F32) => SymVal::Const(SymConst::F32(0.0)),
            TypeDef::Scalar(Scalar::F64) => SymVal::Const(SymConst::F64(0.0)),
            TypeDef::Vector(s, n) => {
                let z = self.zero_sym_scalar(s);
                SymVal::Agg(ty, vec![z; n as usize])
            }
            TypeDef::Array(et, n) => SymVal::Agg(ty, vec![self.zero_sym(et); n as usize]),
            TypeDef::Struct { fields, .. } => {
                SymVal::Agg(ty, fields.iter().map(|(_, ft)| self.zero_sym(*ft)).collect())
            }
            TypeDef::Matrix(cols, rows) => {
                let cty = self.types.lookup(&TypeDef::Vector(Scalar::F32, rows)).unwrap_or(ty);
                let col = SymVal::Agg(cty, vec![SymVal::Const(SymConst::F32(0.0)); rows as usize]);
                SymVal::Agg(ty, vec![col; cols as usize])
            }
            TypeDef::Enum { .. } => SymVal::Variant(ty, 0, None),
            _ => SymVal::Const(SymConst::U32(0)),
        }
    }

    fn zero_sym_scalar(&self, s: Scalar) -> SymVal {
        match s {
            Scalar::Bool => SymVal::Const(SymConst::Bool(false)),
            Scalar::I32 => SymVal::Const(SymConst::I32(0)),
            Scalar::U32 => SymVal::Const(SymConst::U32(0)),
            Scalar::F32 => SymVal::Const(SymConst::F32(0.0)),
            Scalar::F64 => SymVal::Const(SymConst::F64(0.0)),
            _ => SymVal::Const(SymConst::U32(0)),
        }
    }

    fn materialize_cap(&mut self, v: &SymVal, ty: TypeId) -> Result<ValueId> {
        match v {
            SymVal::Cap(vid, _) | SymVal::BoundedCap(vid, _, _) => Ok(*vid),
            SymVal::PlaceRef(pl, pty) => Ok(self.load_cached_place(pl, *pty)),
            SymVal::Const(c) => Ok(self.g.let_(&mut self.cap_body, ty, Expr::Const(c.to_ir_const()))),
            SymVal::Agg(aty, parts) => {
                let mut vs = Vec::with_capacity(parts.len());
                match self.types.get(*aty).clone() {
                    TypeDef::Vector(s, _) => {
                        let et = self.types.scalar(s);
                        for p in parts {
                            vs.push(self.materialize_cap(p, et)?);
                        }
                    }
                    TypeDef::Array(et, _) => {
                        for p in parts {
                            vs.push(self.materialize_cap(p, et)?);
                        }
                    }
                    TypeDef::Struct { fields, .. } => {
                        for (p, (_, ft)) in parts.iter().zip(fields.iter()) {
                            vs.push(self.materialize_cap(p, *ft)?);
                        }
                    }
                    TypeDef::Matrix(_, rows) => {
                        let cty = self.types.vector_of(Scalar::F32, rows);
                        for p in parts {
                            vs.push(self.materialize_cap(p, cty)?);
                        }
                    }
                    _ => return Err(Error::internal("tape_v3: cannot materialize aggregate cap")),
                }
                Ok(self.g.let_(&mut self.cap_body, *aty, Expr::Construct(*aty, vs)))
            }
            SymVal::Variant(ety, tag, payload) => {
                let pv = match payload {
                    Some(p) => {
                        let pt = match self.types.get(*ety).clone() {
                            TypeDef::Enum { variants, .. } => variants[*tag as usize].1.unwrap_or(ty),
                            _ => ty,
                        };
                        Some(self.materialize_cap(p, pt)?)
                    }
                    None => None,
                };
                Ok(self.g.let_(&mut self.cap_body, *ety, Expr::Variant(*ety, *tag, pv)))
            }
        }
    }

    pub(super) fn as_f32_or_cap(&mut self, v: &SymVal) -> Result<ConstOrCap> {
        match v {
            SymVal::Const(c) => c
                .as_f32()
                .map(ConstOrCap::Const)
                .ok_or_else(|| Error::internal("tape_v3: expected f32 const")),
            SymVal::Cap(vid, ty) | SymVal::BoundedCap(vid, ty, _) => {
                let f32t = self.types.f32();
                if *ty == f32t {
                    Ok(ConstOrCap::Cap(*vid))
                } else {
                    let cv = self.g.let_(&mut self.cap_body, f32t, Expr::Convert(*vid, Scalar::F32));
                    Ok(ConstOrCap::Cap(cv))
                }
            }
            SymVal::PlaceRef(pl, ty) => {
                let vid = self.load_cached_place(pl, *ty);
                let f32t = self.types.f32();
                if *ty == f32t {
                    Ok(ConstOrCap::Cap(vid))
                } else {
                    let cv = self.g.let_(&mut self.cap_body, f32t, Expr::Convert(vid, Scalar::F32));
                    Ok(ConstOrCap::Cap(cv))
                }
            }
            _ => Err(Error::internal("tape_v3: expected scalar f32 or cap")),
        }
    }

    pub(super) fn extract_field(&mut self, base: &SymVal, idx: u32, res_ty: TypeId) -> Result<SymVal> {
        match base {
            SymVal::Agg(_, parts) => parts
                .get(idx as usize)
                .cloned()
                .ok_or_else(|| Error::internal("tape_v3: extract out of bounds")),
            SymVal::Cap(vid, _) | SymVal::BoundedCap(vid, _, _) => {
                let v = self.g.let_(&mut self.cap_body, res_ty, Expr::Extract(*vid, idx));
                Ok(SymVal::Cap(v, res_ty))
            }
            SymVal::PlaceRef(pl, base_ty) => {
                let proj = match self.types.get(*base_ty) {
                    TypeDef::Struct { .. } | TypeDef::Enum { .. } => Proj::Field(idx),
                    TypeDef::Vector(..) => Proj::Comp(idx as u8),
                    TypeDef::Array(..) | TypeDef::Matrix(..) | TypeDef::Run(..) => {
                        let iv = self.const_u32_vid(idx);
                        Proj::Index(iv)
                    }
                    _ => Proj::Field(idx),
                };
                Ok(SymVal::PlaceRef(pl.with(proj), res_ty))
            }
            SymVal::Variant(_, _, Some(p)) if idx == 0 => Ok((**p).clone()),
            _ => Err(Error::internal(format!("tape_v3: extract on {base:?}"))),
        }
    }

    fn sym_from_const_value(&self, cv: &ConstValue, ty: TypeId) -> SymVal {
        match cv {
            ConstValue::Scalar(c) => match *c {
                Const::Bool(b) => SymVal::Const(SymConst::Bool(b)),
                Const::I32(v) => SymVal::Const(SymConst::I32(v)),
                Const::U32(v) => SymVal::Const(SymConst::U32(v)),
                Const::F32(v) => SymVal::Const(SymConst::F32(v)),
                Const::F64(v) => SymVal::Const(SymConst::F64(v)),
                Const::Small(s, v) => {
                    if s.signed() {
                        SymVal::Const(SymConst::I32(v as i32))
                    } else {
                        SymVal::Const(SymConst::U32(v as u32))
                    }
                }
                _ => SymVal::Const(SymConst::U32(0)),
            },
            ConstValue::Parts(ps) => {
                let elems = match self.types.get(ty).clone() {
                    TypeDef::Vector(s, _) => {
                        let et = self.types.lookup(&TypeDef::Scalar(s)).unwrap_or(ty);
                        ps.iter().map(|p| self.sym_from_const_value(p, et)).collect()
                    }
                    TypeDef::Array(et, _) => {
                        ps.iter().map(|p| self.sym_from_const_value(p, et)).collect()
                    }
                    TypeDef::Struct { fields, .. } => ps
                        .iter()
                        .zip(fields.iter())
                        .map(|(p, (_, ft))| self.sym_from_const_value(p, *ft))
                        .collect(),
                    TypeDef::Matrix(_, rows) => {
                        let cty = self.types.lookup(&TypeDef::Vector(Scalar::F32, rows)).unwrap_or(ty);
                        ps.iter().map(|p| self.sym_from_const_value(p, cty)).collect()
                    }
                    _ => Vec::new(),
                };
                SymVal::Agg(ty, elems)
            }
            ConstValue::Variant(tag, p) => {
                let pv = p.as_ref().map(|b| Box::new(self.sym_from_const_value(b, ty)));
                SymVal::Variant(ty, *tag, pv)
            }
            _ => SymVal::Const(SymConst::U32(0)),
        }
    }

    pub(super) fn eval_func(
        &mut self,
        fid: FuncId,
        args: Vec<SymVal>,
        building_param: Option<u32>,
    ) -> Result<(Option<SymVal>, Vec<SymVal>)> {
        let func = &self.m.functions[fid.index()];
        let mut params = args;
        let mut locals: Vec<SymVal> =
            func.locals.iter().map(|l| self.zero_sym(l.ty)).collect();
        let mut vals: Vec<Option<SymVal>> = vec![None; func.values.len()];
        let mut early_rets: Vec<(ValueId, SymVal)> = Vec::new();
        let flow = self.eval_block(
            func,
            &func.body,
            &mut params,
            &mut locals,
            &mut vals,
            building_param,
            None,
            &mut early_rets,
        )?;
        let mut ret = match flow {
            SymFlow::Return(v) => v,
            SymFlow::Next => None,
            _ => return Err(Error::internal("tape_v3: unexpected break/continue/yield at top level")),
        };
        if !early_rets.is_empty()
            && let (Some(mut r_val), Some(ret_ty)) = (ret.take(), func.ret)
        {
            for (rc, rv) in early_rets.into_iter().rev() {
                r_val = self.merge_branch_sym(rc, &rv, &r_val, ret_ty)?;
            }
            ret = Some(r_val);
        }
        Ok((ret, params))
    }

    fn and_path_cond(&mut self, path: Option<ValueId>, cond: ValueId) -> ValueId {
        match path {
            None => cond,
            Some(p) => {
                let bt = self.types.bool();
                self.g.let_(&mut self.cap_body, bt, Expr::Binary(BinOp::And, p, cond))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_block(
        &mut self,
        func: &Function,
        block: &[Stmt],
        params: &mut [SymVal],
        locals: &mut [SymVal],
        vals: &mut [Option<SymVal>],
        building_param: Option<u32>,
        path_cond: Option<ValueId>,
        early_rets: &mut Vec<(ValueId, SymVal)>,
    ) -> Result<SymFlow> {
        for stmt in block {
            self.steps += 1;
            if self.steps > 2_000_000 {
                return Err(Error::internal("tape_v3: symbolic step limit exceeded"));
            }
            match stmt {
                Stmt::At(_) | Stmt::Trap => {}
                Stmt::Let(v, e) => {
                    let ty = func.value_ty(*v);
                    let res = self.eval_expr(func, e, ty, params, locals, vals, building_param)?;
                    vals[v.index()] = Some(res);
                }
                Stmt::Eval(e) => {
                    let u32t = self.types.u32();
                    let _ = self.eval_expr(func, e, u32t, params, locals, vals, building_param)?;
                }
                Stmt::Store(place, val_id) => {
                    let v = vals[val_id.index()]
                        .clone()
                        .ok_or_else(|| Error::internal("tape_v3: unset value in Store"))?;
                    // Intercept writes to `building.tape.consts[i]` and `building.tape.nconsts`!
                    if let Some(bp) = building_param
                        && matches!(place.root, PlaceRoot::Param(p) if p == bp)
                    {
                        self.store_building(place, v, vals)?;
                    } else {
                        self.store_place(place, v, params, locals, vals)?;
                    }
                }
                Stmt::Return(opt) => {
                    let rv = match opt {
                        Some(v) => Some(
                            vals[v.index()]
                                .clone()
                                .ok_or_else(|| Error::internal("tape_v3: unset return value"))?,
                        ),
                        None => None,
                    };
                    return Ok(SymFlow::Return(rv));
                }
                Stmt::Yield(vs) => {
                    let ys = vs
                        .iter()
                        .map(|v| vals[v.index()].clone().unwrap())
                        .collect();
                    return Ok(SymFlow::Yield(ys));
                }
                Stmt::Break(vs) => {
                    let bs = vs
                        .iter()
                        .map(|v| vals[v.index()].clone().unwrap())
                        .collect();
                    return Ok(SymFlow::Break(bs));
                }
                Stmt::Continue(vs) => {
                    let cs = vs
                        .iter()
                        .map(|v| vals[v.index()].clone().unwrap())
                        .collect();
                    return Ok(SymFlow::Continue(cs));
                }
                Stmt::If { cond, then, else_, results } => {
                    let cv = vals[cond.index()]
                        .clone()
                        .ok_or_else(|| Error::internal("tape_v3: unset If cond"))?;
                    match cv {
                        SymVal::Const(SymConst::Bool(b)) => {
                            let branch = if b { then } else { else_ };
                            let flow = self.eval_block(
                                func,
                                branch,
                                params,
                                locals,
                                vals,
                                building_param,
                                path_cond,
                                early_rets,
                            )?;
                            match flow {
                                SymFlow::Next => {}
                                SymFlow::Yield(ys) => {
                                    for (r, y) in results.iter().zip(ys) {
                                        vals[r.index()] = Some(y);
                                    }
                                }
                                other => return Ok(other),
                            }
                        }
                        SymVal::Cap(_, _)
                        | SymVal::BoundedCap(_, _, _)
                        | SymVal::PlaceRef(_, _) => {
                            let cond_vid = match cv {
                                SymVal::Cap(v, _) | SymVal::BoundedCap(v, _, _) => v,
                                SymVal::PlaceRef(pl, pty) => {
                                    self.g.let_(&mut self.cap_body, pty, Expr::Load(pl))
                                }
                                _ => unreachable!(),
                            };
                            let bt = self.types.bool();
                            let not_cond_vid = self.g.let_(&mut self.cap_body, bt, Expr::Unary(UnOp::Not, cond_vid));
                            let then_path = Some(self.and_path_cond(path_cond, cond_vid));
                            let else_path = Some(self.and_path_cond(path_cond, not_cond_vid));
                            // Runtime-capture branch: trace BOTH sides and merge modified locals
                            // and SSA results via `SELECT` (for tape regs) or `Expr::Select` (for caps)!
                            self.speculative_depth += 1;
                            let mut locals_t = locals.to_vec();
                            let mut params_t = params.to_vec();
                            let mut vals_t = vals.to_vec();
                            let flow_t = self.eval_block(
                                func,
                                then,
                                &mut params_t,
                                &mut locals_t,
                                &mut vals_t,
                                building_param,
                                then_path,
                                early_rets,
                            )?;
                            let mut locals_e = locals.to_vec();
                            let mut params_e = params.to_vec();
                            let mut vals_e = vals.to_vec();
                            let flow_e = self.eval_block(
                                func,
                                else_,
                                &mut params_e,
                                &mut locals_e,
                                &mut vals_e,
                                building_param,
                                else_path,
                                early_rets,
                            )?;
                            self.speculative_depth -= 1;
                            match (flow_t, flow_e) {
                                (SymFlow::Return(Some(a)), SymFlow::Next) => {
                                    let guard = self.and_path_cond(path_cond, cond_vid);
                                    early_rets.push((guard, a));
                                    locals.clone_from_slice(&locals_e);
                                    params.clone_from_slice(&params_e);
                                    vals.clone_from_slice(&vals_e);
                                }
                                (SymFlow::Next, SymFlow::Return(Some(b))) => {
                                    let guard = self.and_path_cond(path_cond, not_cond_vid);
                                    early_rets.push((guard, b));
                                    locals.clone_from_slice(&locals_t);
                                    params.clone_from_slice(&params_t);
                                    vals.clone_from_slice(&vals_t);
                                }
                                (SymFlow::Return(Some(a)), SymFlow::Return(Some(b))) => {
                                    let ty = func.ret.unwrap();
                                    return Ok(SymFlow::Return(Some(
                                        self.merge_branch_sym(cond_vid, &a, &b, ty)?,
                                    )));
                                }
                                (SymFlow::Yield(yt), SymFlow::Yield(ye)) => {
                                    for i in 0..locals.len() {
                                        let ty = func.locals[i].ty;
                                        locals[i] = self.merge_branch_sym(cond_vid, &locals_t[i], &locals_e[i], ty)?;
                                    }
                                    for i in 0..params.len() {
                                        if Some(i as u32) != building_param {
                                            let ty = func.params[i].ty;
                                            params[i] = self.merge_branch_sym(cond_vid, &params_t[i], &params_e[i], ty)?;
                                        }
                                    }
                                    for ((r, a), b) in results.iter().zip(yt).zip(ye) {
                                        let ty = func.value_ty(*r);
                                        vals[r.index()] =
                                            Some(self.merge_branch_sym(cond_vid, &a, &b, ty)?);
                                    }
                                }
                                (SymFlow::Next, SymFlow::Next) => {
                                    for i in 0..locals.len() {
                                        let ty = func.locals[i].ty;
                                        locals[i] = self.merge_branch_sym(cond_vid, &locals_t[i], &locals_e[i], ty)?;
                                    }
                                    for i in 0..params.len() {
                                        if Some(i as u32) != building_param {
                                            let ty = func.params[i].ty;
                                            params[i] = self.merge_branch_sym(cond_vid, &params_t[i], &params_e[i], ty)?;
                                        }
                                    }
                                }
                                (SymFlow::Break(_), SymFlow::Next)
                                | (SymFlow::Next, SymFlow::Break(_)) => {
                                    return Err(Error::internal(format!(
                                        "tape_v3: capture-dependent loop break in `{}`",
                                        func.name
                                    )));
                                }
                                _ => {
                                    for i in 0..locals.len() {
                                        let ty = func.locals[i].ty;
                                        locals[i] = self.merge_branch_sym(cond_vid, &locals_t[i], &locals_e[i], ty)?;
                                    }
                                    for i in 0..params.len() {
                                        if Some(i as u32) != building_param {
                                            let ty = func.params[i].ty;
                                            params[i] = self.merge_branch_sym(cond_vid, &params_t[i], &params_e[i], ty)?;
                                        }
                                    }
                                }
                            }
                        }
                        _ => return Err(Error::internal("tape_v3: non-bool If condition")),
                    }
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    for (init, param) in iter_args {
                        vals[param.index()] = vals[init.index()].clone();
                    }
                    // Detect `for o in 0..min(cap, C)` pattern (like `Fbm::value`), where the
                    // first statement of `body` checks `idx >= BoundedCap(cap, max_bound)` and breaks!
                    let mut bounded_unroll: Option<(ValueId, u32)> = None;
                    for iter in 0..MAX_SYM_LOOP_ITERS {
                        let _ = iter;
                        // Peek at loop-header break guard for `BoundedCap`.
                        if let Some((cap_cond_vid, rem_iters)) = self.check_bounded_loop_guard(
                            func,
                            body,
                            params,
                            locals,
                            vals,
                            building_param,
                        )? {
                            if rem_iters == 0 {
                                break;
                            }
                            let _ = bounded_unroll.replace((cap_cond_vid, rem_iters));
                            // Execute loop body speculatively (skipping its first `If { break }`
                            // guard) and merge locals under `cap_cond_vid`!
                            self.speculative_depth += 1;
                            let mut locals_t = locals.to_vec();
                            let mut params_t = params.to_vec();
                            let mut vals_t = vals.to_vec();
                            let guard_skip = self.bounded_guard_stmt_count(body);
                            let loop_path = Some(self.and_path_cond(path_cond, cap_cond_vid));
                            let _ = self.eval_block(
                                func,
                                &body[guard_skip..],
                                &mut params_t,
                                &mut locals_t,
                                &mut vals_t,
                                building_param,
                                loop_path,
                                early_rets,
                            )?;
                            self.speculative_depth -= 1;
                            for i in 0..locals.len() {
                                let ty = func.locals[i].ty;
                                locals[i] = self.merge_branch_sym(
                                    cap_cond_vid,
                                    &locals_t[i],
                                    &locals[i],
                                    ty,
                                )?;
                            }
                            // Run continuing block unconditionally so the induction counter advances!
                            let cflow = self.eval_block(
                                func,
                                continuing,
                                params,
                                locals,
                                vals,
                                building_param,
                                path_cond,
                                early_rets,
                            )?;
                            if let SymFlow::Yield(ys) = cflow {
                                for ((_, param), y) in iter_args.iter().zip(ys) {
                                    vals[param.index()] = Some(y);
                                }
                            }
                            continue;
                        }

                        match self.eval_block(func, body, params, locals, vals, building_param, path_cond, early_rets)? {
                            SymFlow::Next => {}
                            SymFlow::Continue(cs) => {
                                if continuing.is_empty() {
                                    for ((_, param), c) in iter_args.iter().zip(cs) {
                                        vals[param.index()] = Some(c);
                                    }
                                    continue;
                                }
                            }
                            SymFlow::Break(bs) => {
                                for (r, b) in results.iter().zip(bs) {
                                    vals[r.index()] = Some(b);
                                }
                                break;
                            }
                            SymFlow::Return(rv) => return Ok(SymFlow::Return(rv)),
                            SymFlow::Yield(_) => {}
                        }
                        if !continuing.is_empty() {
                            match self.eval_block(
                                func,
                                continuing,
                                params,
                                locals,
                                vals,
                                building_param,
                                path_cond,
                                early_rets,
                            )? {
                                SymFlow::Yield(ys) => {
                                    for ((_, param), y) in iter_args.iter().zip(ys) {
                                        vals[param.index()] = Some(y);
                                    }
                                }
                                SymFlow::Break(bs) => {
                                    for (r, b) in results.iter().zip(bs) {
                                        vals[r.index()] = Some(b);
                                    }
                                    break;
                                }
                                SymFlow::Return(rv) => return Ok(SymFlow::Return(rv)),
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
        Ok(SymFlow::Next)
    }

    fn bounded_guard_stmt_count(&self, body: &[Stmt]) -> usize {
        for (i, s) in body.iter().enumerate() {
            if matches!(s, Stmt::If { then, else_, .. } if matches!(then.first(), Some(Stmt::Break(_))) || matches!(else_.first(), Some(Stmt::Break(_)))) {
                return i + 1;
            }
            if !matches!(s, Stmt::Let(..) | Stmt::At(_)) {
                break;
            }
        }
        0
    }

    /// Checks whether the loop header compares a constant induction variable `k` against a
    /// `BoundedCap(cap_vid, max_bound)`. If so, returns `Some((keep_running_cond_vid, max_bound - k))`.
    fn check_bounded_loop_guard(
        &mut self,
        func: &Function,
        body: &[Stmt],
        params: &mut [SymVal],
        locals: &mut [SymVal],
        vals: &mut [Option<SymVal>],
        building_param: Option<u32>,
    ) -> Result<Option<(ValueId, u32)>> {
        let mut guard_idx = None;
        for (i, s) in body.iter().enumerate() {
            match s {
                Stmt::Let(..) | Stmt::At(_) => {}
                Stmt::If { cond, then, else_, .. }
                    if (then.len() == 1 && matches!(then[0], Stmt::Break(_)) && else_.is_empty())
                        || (else_.len() == 1
                            && matches!(else_[0], Stmt::Break(_))
                            && then.is_empty()) =>
                {
                    guard_idx = Some((i, *cond, !then.is_empty()));
                    break;
                }
                _ => return Ok(None),
            }
        }
        let Some((gi, cond_v, break_on_true)) = guard_idx else {
            return Ok(None);
        };
        // Evaluate header `Let`s into a scratch copy of `vals` to inspect `cond_v`.
        let mut scratch_vals = vals.to_vec();
        for s in &body[..gi] {
            if let Stmt::Let(v, e) = s {
                let ty = func.value_ty(*v);
                // Check for `k < BoundedCap` or `k >= BoundedCap`!
                if *v == cond_v
                    && let Expr::Binary(op @ (BinOp::Lt | BinOp::Ge | BinOp::Le | BinOp::Gt), a, b) = e
                {
                    let va = scratch_vals[a.index()].clone();
                    let vb = scratch_vals[b.index()].clone();
                    if let (Some(SymVal::Const(ca)), Some(SymVal::BoundedCap(cap_v, cap_ty, max_b))) = (va, vb)
                        && let Some(k) = ca.as_u32()
                    {
                        if k >= max_b {
                            let bt = self.types.bool();
                            let f = self.g.let_(&mut self.cap_body, bt, Expr::Const(Const::Bool(false)));
                            return Ok(Some((f, 0)));
                        }
                        let kv = self.g.let_(&mut self.cap_body, cap_ty, Expr::Const(Const::U32(k)));
                        let bt = self.types.bool();
                        let keep_op = match (op, break_on_true) {
                            (BinOp::Ge, true) | (BinOp::Lt, false) => BinOp::Lt,
                            (BinOp::Gt, true) | (BinOp::Le, false) => BinOp::Le,
                            _ => BinOp::Lt,
                        };
                        let keep = self.g.let_(&mut self.cap_body, bt, Expr::Binary(keep_op, kv, cap_v));
                        // Copy header `Let`s into real `vals`.
                        for hs in &body[..gi] {
                            if let Stmt::Let(hv, _) = hs {
                                vals[hv.index()] = scratch_vals[hv.index()].clone();
                            }
                        }
                        return Ok(Some((keep, max_b - k)));
                    }
                }
                let res = self.eval_expr(
                    func,
                    e,
                    ty,
                    params,
                    locals,
                    &mut scratch_vals,
                    building_param,
                )?;
                scratch_vals[v.index()] = Some(res);
            }
        }
        Ok(None)
    }

    fn merge_branch_sym(
        &mut self,
        cond_vid: ValueId,
        a: &SymVal,
        b: &SymVal,
        ty: TypeId,
    ) -> Result<SymVal> {
        // Identical constants: zero work!
        match (a, b) {
            (SymVal::Const(SymConst::F32(x)), SymVal::Const(SymConst::F32(y)))
                if x.to_bits() == y.to_bits() =>
            {
                return Ok(a.clone());
            }
            (SymVal::Const(SymConst::U32(x)), SymVal::Const(SymConst::U32(y))) if x == y => {
                return Ok(a.clone());
            }
            (SymVal::Const(SymConst::I32(x)), SymVal::Const(SymConst::I32(y))) if x == y => {
                return Ok(a.clone());
            }
            (SymVal::Const(SymConst::Bool(x)), SymVal::Const(SymConst::Bool(y))) if x == y => {
                return Ok(a.clone());
            }
            (SymVal::Cap(va, _), SymVal::Cap(vb, _)) if va == vb => return Ok(a.clone()),
            (SymVal::PlaceRef(pa, _), SymVal::PlaceRef(pb, _)) if pa == pb => return Ok(a.clone()),
            (SymVal::Agg(aty, pa), SymVal::Agg(_, pb)) if pa.len() == pb.len() => {
                let mut merged = Vec::with_capacity(pa.len());
                match self.types.get(*aty).clone() {
                    TypeDef::Vector(s, _) => {
                        let et = self.types.scalar(s);
                        for (x, y) in pa.iter().zip(pb.iter()) {
                            merged.push(self.merge_branch_sym(cond_vid, x, y, et)?);
                        }
                    }
                    TypeDef::Array(et, _) => {
                        for (x, y) in pa.iter().zip(pb.iter()) {
                            merged.push(self.merge_branch_sym(cond_vid, x, y, et)?);
                        }
                    }
                    TypeDef::Struct { fields, .. } => {
                        for ((x, y), (_, ft)) in pa.iter().zip(pb.iter()).zip(fields.iter()) {
                            merged.push(self.merge_branch_sym(cond_vid, x, y, *ft)?);
                        }
                    }
                    _ => {
                        let va = self.materialize_cap(a, ty)?;
                        let vb = self.materialize_cap(b, ty)?;
                        let sel = self.g.let_(
                            &mut self.cap_body,
                            ty,
                            Expr::Select { cond: cond_vid, if_true: va, if_false: vb },
                        );
                        return Ok(SymVal::Cap(sel, ty));
                    }
                }
                return Ok(SymVal::Agg(*aty, merged));
            }
            // Two differing tape register indices (`f32` node IDs in `ops`!) -> emit `SELECT`!
            (SymVal::Const(SymConst::F32(ra)), SymVal::Const(SymConst::F32(rb)))
                if ty == self.types.f32()
                    && *ra >= 0.0
                    && *rb >= 0.0
                    && ra.fract() == 0.0
                    && rb.fract() == 0.0
                    && (*ra as usize) < self.ops.len()
                    && (*rb as usize) < self.ops.len() =>
            {
                let f32t = self.types.f32();
                let one = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(1.0)));
                let zero = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(0.0)));
                let cf = self.g.let_(
                    &mut self.cap_body,
                    f32t,
                    Expr::Select { cond: cond_vid, if_true: one, if_false: zero },
                );
                let cr = self.push_one(CONST, 0, 0, ConstOrCap::Cap(cf));
                let sel_r = self.push_one(SELECT | ((*rb as u32) << 16), cr, *ra as u32, ConstOrCap::Const(0.0));
                return Ok(SymVal::Const(SymConst::F32(sel_r as f32)));
            }
            // Two differing integer-pair tape registers (`u32` base index of `[hi, lo]` pair) ->
            // emit two consecutive `SELECT` ops (`push_two`) so pair contiguity is preserved!
            (SymVal::Const(SymConst::U32(ra)), SymVal::Const(SymConst::U32(rb)))
                if ty == self.types.u32()
                    && (*ra as usize) + 1 < self.ops.len()
                    && (*rb as usize) + 1 < self.ops.len() =>
            {
                let f32t = self.types.f32();
                let one = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(1.0)));
                let zero = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(0.0)));
                let cf = self.g.let_(
                    &mut self.cap_body,
                    f32t,
                    Expr::Select { cond: cond_vid, if_true: one, if_false: zero },
                );
                let cr = self.push_one(CONST, 0, 0, ConstOrCap::Cap(cf));
                let sel_pair = self.push_two(
                    SELECT | (*rb << 16),
                    cr,
                    *ra,
                    ConstOrCap::Const(0.0),
                    SELECT | ((*rb + 1) << 16),
                    cr,
                    *ra + 1,
                    ConstOrCap::Const(0.0),
                );
                return Ok(SymVal::Const(SymConst::U32(sel_pair)));
            }
            // Capture-bounded `min(cap, CONST)` via `if cap < C { cap } else { C }`!
            (SymVal::Cap(..), SymVal::Const(SymConst::U32(c)))
            | (SymVal::Const(SymConst::U32(c)), SymVal::Cap(..))
            | (SymVal::PlaceRef(..), SymVal::Const(SymConst::U32(c)))
            | (SymVal::Const(SymConst::U32(c)), SymVal::PlaceRef(..))
                if ty == self.types.u32() && *c <= 64 =>
            {
                let va = self.materialize_cap(a, ty)?;
                let vb = self.materialize_cap(b, ty)?;
                let sel = self.g.let_(
                    &mut self.cap_body,
                    ty,
                    Expr::Select { cond: cond_vid, if_true: va, if_false: vb },
                );
                return Ok(SymVal::BoundedCap(sel, ty, *c));
            }
            _ => {}
        }
        let va = self.materialize_cap(a, ty)?;
        let vb = self.materialize_cap(b, ty)?;
        let sel = self.g.let_(
            &mut self.cap_body,
            ty,
            Expr::Select { cond: cond_vid, if_true: va, if_false: vb },
        );
        Ok(SymVal::Cap(sel, ty))
    }

    fn store_building(
        &mut self,
        place: &Place,
        val: SymVal,
        vals: &[Option<SymVal>],
    ) -> Result<()> {
        // `building.tape.consts[k] = val` has path `[Field(inner), Field(consts), Index(k)]`.
        if place.path.len() == 3
            && let Proj::Index(iv) = place.path[2]
            && let Some(SymVal::Const(ic)) = &vals[iv.index()]
            && let Some(idx) = ic.as_u32()
        {
            let entry = self.as_f32_or_cap(&val)?;
            let idx = idx as usize;
            if self.consts.len() <= idx {
                self.consts.resize(idx + 1, ConstOrCap::Const(0.0));
            }
            self.consts[idx] = entry;
        }
        Ok(())
    }

    fn load_building(
        &mut self,
        place: &Place,
        vals: &[Option<SymVal>],
        ty: TypeId,
    ) -> Result<SymVal> {
        // `building.tape.nconsts` has path `[Field(inner), Field(nconsts)]`!
        if place.path.len() == 2 && ty == self.types.u32() {
            return Ok(SymVal::Const(SymConst::U32(self.consts.len() as u32)));
        }
        if place.path.len() == 3
            && let Proj::Index(iv) = place.path[2]
            && let Some(SymVal::Const(ic)) = &vals[iv.index()]
            && let Some(idx) = ic.as_u32()
        {
            if let Some(&e) = self.consts.get(idx as usize) {
                return Ok(match e {
                    ConstOrCap::Const(v) => SymVal::Const(SymConst::F32(v)),
                    ConstOrCap::Cap(vid) => SymVal::Cap(vid, self.types.f32()),
                });
            }
        }
        Ok(self.zero_sym(ty))
    }

    fn store_place(
        &mut self,
        place: &Place,
        val: SymVal,
        params: &mut [SymVal],
        locals: &mut [SymVal],
        vals: &[Option<SymVal>],
    ) -> Result<()> {
        let root_val = match place.root {
            PlaceRoot::Local(l) => &mut locals[l.index()],
            PlaceRoot::Param(p) => &mut params[p as usize],
            _ => return Err(Error::internal("tape_v3: unsupported store root")),
        };
        if place.path.is_empty() {
            *root_val = val;
            return Ok(());
        }
        let mut cur = root_val;
        for proj in &place.path {
            let idx = match proj {
                Proj::Field(k) => *k as usize,
                Proj::Comp(c) => *c as usize,
                Proj::Index(iv) => vals[iv.index()]
                    .as_ref()
                    .and_then(|s| match s {
                        SymVal::Const(c) => c.as_u32(),
                        _ => None,
                    })
                    .ok_or_else(|| Error::internal("tape_v3: non-const index in Store"))?
                    as usize,
            };
            match cur {
                SymVal::Agg(_, parts) => {
                    cur = parts
                        .get_mut(idx)
                        .ok_or_else(|| Error::internal("tape_v3: store projection OOB"))?;
                }
                _ => return Err(Error::internal("tape_v3: store into non-aggregate")),
            }
        }
        *cur = val;
        Ok(())
    }

    fn load_place(
        &mut self,
        place: &Place,
        ty: TypeId,
        params: &[SymVal],
        locals: &[SymVal],
        vals: &[Option<SymVal>],
        building_param: Option<u32>,
    ) -> Result<SymVal> {
        if let Some(bp) = building_param
            && matches!(place.root, PlaceRoot::Param(p) if p == bp)
        {
            return self.load_building(place, vals, ty);
        }
        let mut cur = match place.root {
            PlaceRoot::Local(l) => locals[l.index()].clone(),
            PlaceRoot::Param(p) => params[p as usize].clone(),
            PlaceRoot::Data(did) => {
                let d = &self.m.data[did.index()];
                self.sym_from_const_value(&d.value, d.ty)
            }
            _ => return Err(Error::internal("tape_v3: unsupported load root")),
        };
        for (pi, proj) in place.path.iter().enumerate() {
            let is_last = pi + 1 == place.path.len();
            match proj {
                Proj::Field(k) => {
                    let elem_ty = self.proj_field_ty(&cur, *k, if is_last { ty } else { ty });
                    cur = self.extract_field(&cur, *k, elem_ty)?;
                }
                Proj::Index(iv) => {
                    let idx_v = vals[iv.index()]
                        .clone()
                        .ok_or_else(|| Error::internal("tape_v3: unset index"))?;
                    match idx_v {
                        SymVal::Const(c) => {
                            let k = c.as_u32().unwrap_or(0);
                            let elem_ty = self.proj_index_ty(&cur, ty);
                            cur = self.extract_field(&cur, k, elem_ty)?;
                        }
                        SymVal::Cap(ivid, _) | SymVal::BoundedCap(ivid, _, _) => {
                            let elem_ty = self.proj_index_ty(&cur, ty);
                            if let SymVal::PlaceRef(pl, _) = &cur {
                                cur = SymVal::PlaceRef(pl.with(Proj::Index(ivid)), elem_ty);
                            } else {
                                let base_vid = match &cur {
                                    SymVal::Cap(v, _) | SymVal::BoundedCap(v, _, _) => *v,
                                    _ => {
                                        let bty = match &cur {
                                            SymVal::Agg(t, _) => *t,
                                            _ => ty,
                                        };
                                        self.materialize_cap(&cur, bty)?
                                    }
                                };
                                let ex = self
                                    .g
                                    .let_(&mut self.cap_body, elem_ty, Expr::ExtractDyn(base_vid, ivid));
                                cur = SymVal::Cap(ex, elem_ty);
                            }
                        }
                        SymVal::PlaceRef(ipl, ity) => {
                            let ivid = self.g.let_(&mut self.cap_body, ity, Expr::Load(ipl));
                            let elem_ty = self.proj_index_ty(&cur, ty);
                            if let SymVal::PlaceRef(pl, _) = &cur {
                                cur = SymVal::PlaceRef(pl.with(Proj::Index(ivid)), elem_ty);
                            } else {
                                let bty = match &cur {
                                    SymVal::Agg(t, _) | SymVal::Cap(_, t) | SymVal::BoundedCap(_, t, _) => *t,
                                    _ => ty,
                                };
                                let base_vid = self.materialize_cap(&cur, bty)?;
                                let ex = self
                                    .g
                                    .let_(&mut self.cap_body, elem_ty, Expr::ExtractDyn(base_vid, ivid));
                                cur = SymVal::Cap(ex, elem_ty);
                            }
                        }
                        _ => return Err(Error::internal("tape_v3: non-scalar index")),
                    }
                }
                Proj::Comp(c) => {
                    let elem_ty = self.proj_field_ty(&cur, u32::from(*c), ty);
                    cur = self.extract_field(&cur, u32::from(*c), elem_ty)?;
                }
            }
        }
        Ok(cur)
    }

    fn proj_field_ty(&self, cur: &SymVal, k: u32, fallback: TypeId) -> TypeId {
        let bty = match cur {
            SymVal::Cap(_, t)
            | SymVal::PlaceRef(_, t)
            | SymVal::BoundedCap(_, t, _)
            | SymVal::Agg(t, _) => *t,
            _ => return fallback,
        };
        match self.types.get(bty) {
            TypeDef::Struct { fields, .. } => fields.get(k as usize).map(|f| f.1).unwrap_or(fallback),
            TypeDef::Vector(s, _) => self.types.lookup(&TypeDef::Scalar(*s)).unwrap_or(fallback),
            TypeDef::Array(et, _) => *et,
            TypeDef::Matrix(_, rows) => self.types.lookup(&TypeDef::Vector(Scalar::F32, *rows)).unwrap_or(fallback),
            _ => fallback,
        }
    }

    fn proj_index_ty(&self, cur: &SymVal, fallback: TypeId) -> TypeId {
        let bty = match cur {
            SymVal::Cap(_, t)
            | SymVal::PlaceRef(_, t)
            | SymVal::BoundedCap(_, t, _)
            | SymVal::Agg(t, _) => *t,
            _ => return fallback,
        };
        match self.types.get(bty) {
            TypeDef::Array(et, _) => *et,
            TypeDef::Vector(s, _) => self.types.lookup(&TypeDef::Scalar(*s)).unwrap_or(fallback),
            _ => fallback,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_expr(
        &mut self,
        func: &Function,
        e: &Expr,
        ty: TypeId,
        params: &mut [SymVal],
        locals: &mut [SymVal],
        vals: &[Option<SymVal>],
        building_param: Option<u32>,
    ) -> Result<SymVal> {
        match e {
            Expr::Param(i) => Ok(params[*i as usize].clone()),
            Expr::Const(c) => Ok(match *c {
                Const::Bool(b) => SymVal::Const(SymConst::Bool(b)),
                Const::I32(v) => SymVal::Const(SymConst::I32(v)),
                Const::U32(v) => SymVal::Const(SymConst::U32(v)),
                Const::F32(v) => SymVal::Const(SymConst::F32(v)),
                Const::F64(v) => SymVal::Const(SymConst::F64(v)),
                Const::Small(s, v) => {
                    if s.signed() {
                        SymVal::Const(SymConst::I32(v as i32))
                    } else {
                        SymVal::Const(SymConst::U32(v as u32))
                    }
                }
                _ => SymVal::Const(SymConst::U32(0)),
            }),
            Expr::Zero(zt) => Ok(self.zero_sym(*zt)),
            Expr::Load(place) => self.load_place(place, ty, params, locals, vals, building_param),
            Expr::Construct(cty, args) => {
                let mut parts = Vec::with_capacity(args.len());
                for a in args {
                    parts.push(vals[a.index()].clone().unwrap());
                }
                Ok(SymVal::Agg(*cty, parts))
            }
            Expr::Variant(ety, tag, payload) => {
                let pv = payload.map(|p| Box::new(vals[p.index()].clone().unwrap()));
                Ok(SymVal::Variant(*ety, *tag, pv))
            }
            Expr::Extract(v, k) => {
                let sv = vals[v.index()].clone().unwrap();
                self.extract_field(&sv, *k, ty)
            }
            Expr::ExtractDyn(v, iv) => {
                let sv = vals[v.index()].clone().unwrap();
                let si = vals[iv.index()].clone().unwrap();
                match si {
                    SymVal::Const(c) => self.extract_field(&sv, c.as_u32().unwrap_or(0), ty),
                    _ => {
                        let bty = func.value_ty(*v);
                        let bv = self.materialize_cap(&sv, bty)?;
                        let idxv = self.materialize_cap(&si, func.value_ty(*iv))?;
                        let r = self.g.let_(&mut self.cap_body, ty, Expr::ExtractDyn(bv, idxv));
                        Ok(SymVal::Cap(r, ty))
                    }
                }
            }
            Expr::Splat(v, n) => {
                let sv = vals[v.index()].clone().unwrap();
                Ok(SymVal::Agg(ty, vec![sv; *n as usize]))
            }
            Expr::Swizzle(v, lanes) => {
                let sv = vals[v.index()].clone().unwrap();
                let et = match self.types.get(ty) {
                    TypeDef::Vector(s, _) => self.types.lookup(&TypeDef::Scalar(*s)).unwrap_or(ty),
                    _ => ty,
                };
                let mut out = Vec::with_capacity(lanes.len());
                for &l in lanes {
                    out.push(self.extract_field(&sv, u32::from(l), et)?);
                }
                if out.len() == 1 {
                    Ok(out.pop().unwrap())
                } else {
                    Ok(SymVal::Agg(ty, out))
                }
            }
            Expr::Unary(op, a) => {
                let va = vals[a.index()].clone().unwrap();
                self.eval_unary(*op, &va, ty)
            }
            Expr::Binary(op, a, b) => {
                let va = vals[a.index()].clone().unwrap();
                let vb = vals[b.index()].clone().unwrap();
                self.eval_binary(*op, &va, &vb, func.value_ty(*a), func.value_ty(*b), ty)
            }
            Expr::Convert(a, target_s) => {
                let va = vals[a.index()].clone().unwrap();
                self.eval_convert(&va, *target_s, ty)
            }
            Expr::Bitcast(a, target_s) => {
                let va = vals[a.index()].clone().unwrap();
                match (&va, target_s) {
                    (SymVal::Const(SymConst::F32(x)), Scalar::U32) => {
                        Ok(SymVal::Const(SymConst::U32(x.to_bits())))
                    }
                    (SymVal::Const(SymConst::U32(x)), Scalar::F32) => {
                        Ok(SymVal::Const(SymConst::F32(f32::from_bits(*x))))
                    }
                    (SymVal::Const(SymConst::I32(x)), Scalar::U32) => {
                        Ok(SymVal::Const(SymConst::U32(*x as u32)))
                    }
                    (SymVal::Const(SymConst::U32(x)), Scalar::I32) => {
                        Ok(SymVal::Const(SymConst::I32(*x as i32)))
                    }
                    _ => {
                        let iv = self.materialize_cap(&va, func.value_ty(*a))?;
                        let r = self.g.let_(&mut self.cap_body, ty, Expr::Bitcast(iv, *target_s));
                        Ok(SymVal::Cap(r, ty))
                    }
                }
            }
            Expr::Select { cond, if_true, if_false } => {
                let vc = vals[cond.index()].clone().unwrap();
                let vt = vals[if_true.index()].clone().unwrap();
                let vf = vals[if_false.index()].clone().unwrap();
                match vc {
                    SymVal::Const(SymConst::Bool(true)) => Ok(vt),
                    SymVal::Const(SymConst::Bool(false)) => Ok(vf),
                    SymVal::Cap(cvid, _) | SymVal::BoundedCap(cvid, _, _) => {
                        self.merge_branch_sym(cvid, &vt, &vf, ty)
                    }
                    SymVal::PlaceRef(pl, pty) => {
                        let cvid = self.g.let_(&mut self.cap_body, pty, Expr::Load(pl));
                        self.merge_branch_sym(cvid, &vt, &vf, ty)
                    }
                    _ => Err(Error::internal("tape_v3: non-bool Select cond")),
                }
            }
            Expr::Builtin(b, args) => {
                let sargs: Vec<SymVal> = args.iter().map(|a| vals[a.index()].clone().unwrap()).collect();
                let arg_tys: Vec<TypeId> = args.iter().map(|a| func.value_ty(*a)).collect();
                self.eval_builtin(*b, &sargs, &arg_tys, ty)
            }
            Expr::Call(callee, cargs) => {
                // Intercept `push_one`, `push_two`, `push_new`!
                if *callee == self.fns.one {
                    let code = self.eval_arg_val(&cargs[1], params, locals, vals, building_param)?;
                    let a = self.eval_arg_val(&cargs[2], params, locals, vals, building_param)?;
                    let b = self.eval_arg_val(&cargs[3], params, locals, vals, building_param)?;
                    let c = self.eval_arg_val(&cargs[4], params, locals, vals, building_param)?;
                    let cc = self.as_f32_or_cap(&c)?;
                    let r = self.push_one(
                        code_u32_in(&code, &func.name, "push_one.code")?,
                        code_u32_in(&a, &func.name, "push_one.a")?,
                        code_u32_in(&b, &func.name, "push_one.b")?,
                        cc,
                    );
                    return Ok(SymVal::Const(SymConst::F32(r as f32)));
                }
                if *callee == self.fns.two {
                    let c1 = code_u32(&self.eval_arg_val(&cargs[1], params, locals, vals, building_param)?)?;
                    let a1 = code_u32(&self.eval_arg_val(&cargs[2], params, locals, vals, building_param)?)?;
                    let b1 = code_u32(&self.eval_arg_val(&cargs[3], params, locals, vals, building_param)?)?;
                    let v_k1 = self.eval_arg_val(&cargs[4], params, locals, vals, building_param)?;
                    let k1 = self.as_f32_or_cap(&v_k1)?;
                    let c2 = code_u32(&self.eval_arg_val(&cargs[5], params, locals, vals, building_param)?)?;
                    let a2 = code_u32(&self.eval_arg_val(&cargs[6], params, locals, vals, building_param)?)?;
                    let b2 = code_u32(&self.eval_arg_val(&cargs[7], params, locals, vals, building_param)?)?;
                    let v_k2 = self.eval_arg_val(&cargs[8], params, locals, vals, building_param)?;
                    let k2 = self.as_f32_or_cap(&v_k2)?;
                    let r = self.push_two(c1, a1, b1, k1, c2, a2, b2, k2);
                    return Ok(SymVal::Const(SymConst::F32(r as f32)));
                }
                if *callee == self.fns.new {
                    let code = code_u32(&self.eval_arg_val(&cargs[1], params, locals, vals, building_param)?)?;
                    let a = code_u32(&self.eval_arg_val(&cargs[2], params, locals, vals, building_param)?)?;
                    let b = code_u32(&self.eval_arg_val(&cargs[3], params, locals, vals, building_param)?)?;
                    let v_c = self.eval_arg_val(&cargs[4], params, locals, vals, building_param)?;
                    let c = self.as_f32_or_cap(&v_c)?;
                    let r = self.push_new(code, a, b, c);
                    return Ok(SymVal::Const(SymConst::F32(r as f32)));
                }
                // Check if the last argument passes the `building` place down to a derived callee!
                let mut child_bp = None;
                let callee_fn = &self.m.functions[callee.index()];
                let mut child_args = Vec::with_capacity(cargs.len());
                let mut mut_back: Vec<(usize, Place)> = Vec::new();
                for (ai, arg) in cargs.iter().enumerate() {
                    let is_b = matches!(arg, Arg::Place(p) if building_param.is_some() && matches!(p.root, PlaceRoot::Param(pr) if Some(pr) == building_param) && p.path.is_empty());
                    if is_b {
                        child_bp = Some(ai as u32);
                        child_args.push(SymVal::Const(SymConst::U32(0)));
                    } else {
                        let pty = callee_fn.params[ai].ty;
                        let v = match arg {
                            Arg::Value(vid) => vals[vid.index()].clone().unwrap(),
                            Arg::Place(pl) => {
                                if callee_fn.params[ai].mutable {
                                    mut_back.push((ai, pl.clone()));
                                }
                                self.load_place(pl, pty, params, locals, vals, building_param)?
                            }
                        };
                        child_args.push(v);
                    }
                }
                let (ret, out_params) = self.eval_func(*callee, child_args, child_bp)?;
                for (ai, pl) in mut_back {
                    self.store_place(&pl, out_params[ai].clone(), params, locals, vals)?;
                }
                Ok(ret.unwrap_or(SymVal::Const(SymConst::U32(0))))
            }
            _ => Err(Error::internal(format!("tape_v3: unsupported expr in tape builder: {e:?}"))),
        }
    }

    fn eval_arg_val(
        &mut self,
        arg: &Arg,
        params: &[SymVal],
        locals: &[SymVal],
        vals: &[Option<SymVal>],
        building_param: Option<u32>,
    ) -> Result<SymVal> {
        match arg {
            Arg::Value(v) => Ok(vals[v.index()].clone().unwrap()),
            Arg::Place(p) => {
                let f32t = self.types.f32();
                self.load_place(p, f32t, params, locals, vals, building_param)
            }
        }
    }

    fn eval_unary(&mut self, op: UnOp, a: &SymVal, ty: TypeId) -> Result<SymVal> {
        match (op, a) {
            (UnOp::Neg, SymVal::Const(SymConst::F32(x))) => Ok(SymVal::Const(SymConst::F32(-x))),
            (UnOp::Neg, SymVal::Const(SymConst::I32(x))) => Ok(SymVal::Const(SymConst::I32(x.wrapping_neg()))),
            (UnOp::Not, SymVal::Const(SymConst::Bool(b))) => Ok(SymVal::Const(SymConst::Bool(!b))),
            (UnOp::Not, SymVal::Const(SymConst::U32(x))) => Ok(SymVal::Const(SymConst::U32(!x))),
            (UnOp::Not, SymVal::Const(SymConst::I32(x))) => Ok(SymVal::Const(SymConst::I32(!x))),
            (_, SymVal::Agg(aty, ps)) => {
                let et = match self.types.get(*aty) {
                    TypeDef::Vector(s, _) => self.types.lookup(&TypeDef::Scalar(*s)).unwrap_or(ty),
                    _ => ty,
                };
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(self.eval_unary(op, p, et)?);
                }
                Ok(SymVal::Agg(*aty, out))
            }
            _ => {
                let av = self.materialize_cap(a, ty)?;
                let r = self.g.let_(&mut self.cap_body, ty, Expr::Unary(op, av));
                Ok(SymVal::Cap(r, ty))
            }
        }
    }

    fn eval_convert(&mut self, a: &SymVal, target: Scalar, ty: TypeId) -> Result<SymVal> {
        match a {
            SymVal::Const(c) => {
                let out = match (*c, target) {
                    (SymConst::F32(x), Scalar::U32) => SymConst::U32(x as u32),
                    (SymConst::F32(x), Scalar::I32) => SymConst::I32(x as i32),
                    (SymConst::F32(x), Scalar::F64) => SymConst::F64(f64::from(x)),
                    (SymConst::U32(x), Scalar::F32) => SymConst::F32(x as f32),
                    (SymConst::U32(x), Scalar::I32) => SymConst::I32(x as i32),
                    (SymConst::I32(x), Scalar::F32) => SymConst::F32(x as f32),
                    (SymConst::I32(x), Scalar::U32) => SymConst::U32(x as u32),
                    (SymConst::Bool(b), Scalar::U32) => SymConst::U32(u32::from(b)),
                    (SymConst::Bool(b), Scalar::I32) => SymConst::I32(i32::from(b)),
                    (SymConst::Bool(b), Scalar::F32) => SymConst::F32(if b { 1.0 } else { 0.0 }),
                    (SymConst::F64(x), Scalar::F32) => SymConst::F32(x as f32),
                    (other, _) => other,
                };
                Ok(SymVal::Const(out))
            }
            SymVal::Agg(_, ps) => {
                let et = self.types.scalar(target);
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(self.eval_convert(p, target, et)?);
                }
                Ok(SymVal::Agg(ty, out))
            }
            SymVal::Cap(vid, src_ty) | SymVal::BoundedCap(vid, src_ty, _) => {
                let mut src = *vid;
                if matches!(self.types.get(*src_ty), TypeDef::Scalar(Scalar::F32) | TypeDef::Vector(Scalar::F32, _)) {
                    match target {
                        Scalar::U32 => src = self.guard_clamp_float(src, *src_ty, 0.0, 4294967040.0),
                        Scalar::I32 => src = self.guard_clamp_float(src, *src_ty, -2147483648.0, 2147483520.0),
                        _ => {}
                    }
                }
                let r = self.g.let_(&mut self.cap_body, ty, Expr::Convert(src, target));
                Ok(SymVal::Cap(r, ty))
            }
            SymVal::PlaceRef(pl, pty) => {
                let mut src = self.g.let_(&mut self.cap_body, *pty, Expr::Load(pl.clone()));
                if matches!(self.types.get(*pty), TypeDef::Scalar(Scalar::F32) | TypeDef::Vector(Scalar::F32, _)) {
                    match target {
                        Scalar::U32 => src = self.guard_clamp_float(src, *pty, 0.0, 4294967040.0),
                        Scalar::I32 => src = self.guard_clamp_float(src, *pty, -2147483648.0, 2147483520.0),
                        _ => {}
                    }
                }
                let r = self.g.let_(&mut self.cap_body, ty, Expr::Convert(src, target));
                Ok(SymVal::Cap(r, ty))
            }
            _ => Err(Error::internal("tape_v3: unsupported Convert")),
        }
    }

    fn eval_binary(
        &mut self,
        op: BinOp,
        a: &SymVal,
        b: &SymVal,
        at: TypeId,
        bt: TypeId,
        ty: TypeId,
    ) -> Result<SymVal> {
        // Componentwise vector ops & scalar-vector splats.
        if matches!(self.types.get(ty), TypeDef::Vector(..))
            && (matches!(a, SymVal::Agg(..)) || matches!(b, SymVal::Agg(..)))
        {
            let (s, n) = match self.types.get(ty) {
                TypeDef::Vector(s, n) => (*s, *n as usize),
                _ => unreachable!(),
            };
            let et = self.types.scalar(s);
            let a_et = self.types.element_scalar(at).map(|es| self.types.scalar(es)).unwrap_or(et);
            let b_et = self.types.element_scalar(bt).map(|es| self.types.scalar(es)).unwrap_or(et);
            let mut out = Vec::with_capacity(n);
            for k in 0..n {
                let ak = match a {
                    SymVal::Agg(_, ps) => ps[k].clone(),
                    SymVal::Cap(..) | SymVal::PlaceRef(..) | SymVal::BoundedCap(..) if matches!(self.types.get(at), TypeDef::Vector(..)) => {
                        self.extract_field(a, k as u32, a_et)?
                    }
                    _ => a.clone(),
                };
                let bk = match b {
                    SymVal::Agg(_, ps) => ps[k].clone(),
                    SymVal::Cap(..) | SymVal::PlaceRef(..) | SymVal::BoundedCap(..) if matches!(self.types.get(bt), TypeDef::Vector(..)) => {
                        self.extract_field(b, k as u32, b_et)?
                    }
                    _ => b.clone(),
                };
                out.push(self.eval_binary(op, &ak, &bk, a_et, b_et, et)?);
            }
            return Ok(SymVal::Agg(ty, out));
        }

        if let (SymVal::Const(ca), SymVal::Const(cb)) = (a, b) {
            if let Some(res) = fold_const_bin(op, *ca, *cb) {
                let res = match res {
                    SymConst::F32(x) if !x.is_finite() => SymConst::F32(0.0),
                    other => other,
                };
                return Ok(SymVal::Const(res));
            }
        }
        let av = self.materialize_cap(a, at)?;
        let mut bv = self.materialize_cap(b, bt)?;
        let is_int = matches!(
            self.types.get(ty),
            TypeDef::Scalar(Scalar::U32 | Scalar::I32) | TypeDef::Vector(Scalar::U32 | Scalar::I32, _)
        );
        let emit_op = if is_int {
            match op {
                BinOp::Add => BinOp::WrappingAdd,
                BinOp::Sub => BinOp::WrappingSub,
                BinOp::Mul => BinOp::WrappingMul,
                other => other,
            }
        } else {
            op
        };
        if matches!(emit_op, BinOp::Div | BinOp::Rem) {
            bv = self.guard_nonzero_scalar_or_vec(bv, bt);
        }
        let r = self.g.let_(&mut self.cap_body, ty, Expr::Binary(emit_op, av, bv));
        Ok(SymVal::Cap(r, ty))
    }

    fn guard_nonzero_scalar_or_vec(&mut self, v: ValueId, ty: TypeId) -> ValueId {
        match self.types.get(ty).clone() {
            TypeDef::Scalar(Scalar::F32) => {
                let z = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::F32(0.0)));
                let one = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::F32(1.0)));
                let bt = self.types.bool();
                let is_z = self.g.let_(&mut self.cap_body, bt, Expr::Binary(BinOp::Eq, v, z));
                self.g.let_(
                    &mut self.cap_body,
                    ty,
                    Expr::Select { cond: is_z, if_true: one, if_false: v },
                )
            }
            TypeDef::Scalar(Scalar::U32) => {
                let z = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::U32(0)));
                let one = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::U32(1)));
                let bt = self.types.bool();
                let is_z = self.g.let_(&mut self.cap_body, bt, Expr::Binary(BinOp::Eq, v, z));
                self.g.let_(
                    &mut self.cap_body,
                    ty,
                    Expr::Select { cond: is_z, if_true: one, if_false: v },
                )
            }
            TypeDef::Scalar(Scalar::I32) => {
                let z = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::I32(0)));
                let one = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::I32(1)));
                let bt = self.types.bool();
                let is_z = self.g.let_(&mut self.cap_body, bt, Expr::Binary(BinOp::Eq, v, z));
                self.g.let_(
                    &mut self.cap_body,
                    ty,
                    Expr::Select { cond: is_z, if_true: one, if_false: v },
                )
            }
            TypeDef::Vector(s @ (Scalar::F32 | Scalar::U32 | Scalar::I32), n) => {
                let et = self.types.scalar(s);
                let mut lanes = Vec::with_capacity(n as usize);
                for k in 0..n as u32 {
                    let lk = self.g.let_(&mut self.cap_body, et, Expr::Extract(v, k));
                    lanes.push(self.guard_nonzero_scalar_or_vec(lk, et));
                }
                self.g.let_(&mut self.cap_body, ty, Expr::Construct(ty, lanes))
            }
            _ => v,
        }
    }

    fn guard_min_float(&mut self, v: ValueId, ty: TypeId, lo: f32) -> ValueId {
        match self.types.get(ty).clone() {
            TypeDef::Scalar(Scalar::F32) => {
                let lv = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::F32(lo)));
                self.g.let_(&mut self.cap_body, ty, Expr::Builtin(Builtin::Max, vec![v, lv]))
            }
            TypeDef::Vector(Scalar::F32, n) => {
                let f32t = self.types.f32();
                let lv = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(lo)));
                let lvec = self.g.let_(&mut self.cap_body, ty, Expr::Splat(lv, n));
                self.g.let_(&mut self.cap_body, ty, Expr::Builtin(Builtin::Max, vec![v, lvec]))
            }
            _ => v,
        }
    }

    fn guard_clamp_float(&mut self, v: ValueId, ty: TypeId, lo: f32, hi: f32) -> ValueId {
        match self.types.get(ty).clone() {
            TypeDef::Scalar(Scalar::F32) => {
                let lv = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::F32(lo)));
                let hv = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::F32(hi)));
                self.g.let_(&mut self.cap_body, ty, Expr::Builtin(Builtin::Clamp, vec![v, lv, hv]))
            }
            TypeDef::Vector(Scalar::F32, n) => {
                let f32t = self.types.f32();
                let lv = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(lo)));
                let hv = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(hi)));
                let lvec = self.g.let_(&mut self.cap_body, ty, Expr::Splat(lv, n));
                let hvec = self.g.let_(&mut self.cap_body, ty, Expr::Splat(hv, n));
                self.g.let_(&mut self.cap_body, ty, Expr::Builtin(Builtin::Clamp, vec![v, lvec, hvec]))
            }
            _ => v,
        }
    }

    fn eval_builtin(
        &mut self,
        b: Builtin,
        args: &[SymVal],
        arg_tys: &[TypeId],
        ty: TypeId,
    ) -> Result<SymVal> {
        // Recognize `min(cap_u32, CONST)` -> `BoundedCap(val, ty, CONST)` for bounded loop unrolling!
        if b == Builtin::Min && args.len() == 2 && ty == self.types.u32() {
            match (&args[0], &args[1]) {
                (SymVal::Cap(v, t), SymVal::Const(SymConst::U32(c)))
                | (SymVal::Const(SymConst::U32(c)), SymVal::Cap(v, t))
                    if *c <= 64 =>
                {
                    let cv = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::U32(*c)));
                    let r = self.g.let_(&mut self.cap_body, ty, Expr::Builtin(Builtin::Min, vec![*v, cv]));
                    return Ok(SymVal::BoundedCap(r, *t, *c));
                }
                (SymVal::PlaceRef(pl, t), SymVal::Const(SymConst::U32(c)))
                | (SymVal::Const(SymConst::U32(c)), SymVal::PlaceRef(pl, t))
                    if *c <= 64 =>
                {
                    let v = self.g.let_(&mut self.cap_body, *t, Expr::Load(pl.clone()));
                    let cv = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::U32(*c)));
                    let r = self.g.let_(&mut self.cap_body, ty, Expr::Builtin(Builtin::Min, vec![v, cv]));
                    return Ok(SymVal::BoundedCap(r, *t, *c));
                }
                _ => {}
            }
        }
        if args.iter().all(|a| matches!(a, SymVal::Const(_))) {
            let cs: Vec<SymConst> = args
                .iter()
                .map(|a| match a {
                    SymVal::Const(c) => *c,
                    _ => unreachable!(),
                })
                .collect();
            if let Some(res) = fold_const_builtin(b, &cs) {
                let res = match res {
                    SymConst::F32(x) if !x.is_finite() => SymConst::F32(0.0),
                    other => other,
                };
                return Ok(SymVal::Const(res));
            }
        }
        // Componentwise vector builtin when any arg is an aggregate.
        if matches!(self.types.get(ty), TypeDef::Vector(..))
            && args.iter().any(|a| matches!(a, SymVal::Agg(..)))
            && !matches!(b, Builtin::Dot | Builtin::Length | Builtin::Cross | Builtin::Normalize)
        {
            let (s, n) = match self.types.get(ty) {
                TypeDef::Vector(s, n) => (*s, *n as usize),
                _ => unreachable!(),
            };
            let et = self.types.scalar(s);
            let mut out = Vec::with_capacity(n);
            for k in 0..n {
                let mut lane_args = Vec::with_capacity(args.len());
                let mut lane_tys = Vec::with_capacity(args.len());
                for (a, &at) in args.iter().zip(arg_tys.iter()) {
                    let a_et = self.types.element_scalar(at).map(|es| self.types.scalar(es)).unwrap_or(et);
                    let ak = match a {
                        SymVal::Agg(_, ps) => ps[k].clone(),
                        SymVal::Cap(..) | SymVal::PlaceRef(..) | SymVal::BoundedCap(..) if matches!(self.types.get(at), TypeDef::Vector(..)) => {
                            self.extract_field(a, k as u32, a_et)?
                        }
                        _ => a.clone(),
                    };
                    lane_args.push(ak);
                    lane_tys.push(a_et);
                }
                out.push(self.eval_builtin(b, &lane_args, &lane_tys, et)?);
            }
            return Ok(SymVal::Agg(ty, out));
        }

        let mut vs = Vec::with_capacity(args.len());
        for (a, &at) in args.iter().zip(arg_tys.iter()) {
            vs.push(self.materialize_cap(a, at)?);
        }
        match b {
            Builtin::Sqrt => {
                vs[0] = self.guard_min_float(vs[0], arg_tys[0], 0.0);
            }
            Builtin::Log | Builtin::Log2 => {
                vs[0] = self.guard_min_float(vs[0], arg_tys[0], 1.0e-30);
            }
            Builtin::Pow => {
                vs[0] = self.guard_min_float(vs[0], arg_tys[0], 1.0e-30);
            }
            Builtin::Asin | Builtin::Acos => {
                vs[0] = self.guard_clamp_float(vs[0], arg_tys[0], -1.0, 1.0);
            }
            Builtin::Exp | Builtin::Exp2 => {
                vs[0] = self.guard_clamp_float(vs[0], arg_tys[0], -80.0, 80.0);
            }
            Builtin::Normalize => {
                let f32t = self.types.f32();
                let bt = self.types.bool();
                let d = self.g.let_(&mut self.cap_body, f32t, Expr::Builtin(Builtin::Dot, vec![vs[0], vs[0]]));
                let z = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(0.0)));
                let is_z = self.g.let_(&mut self.cap_body, bt, Expr::Binary(BinOp::Le, d, z));
                if let TypeDef::Vector(Scalar::F32, n) = self.types.get(arg_tys[0]).clone() {
                    let one = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(1.0)));
                    let mut unit = vec![z; n as usize];
                    unit[0] = one;
                    let uvec = self.g.let_(&mut self.cap_body, arg_tys[0], Expr::Construct(arg_tys[0], unit));
                    vs[0] = self.g.let_(
                        &mut self.cap_body,
                        arg_tys[0],
                        Expr::Select { cond: is_z, if_true: uvec, if_false: vs[0] },
                    );
                }
            }
            _ => {}
        }
        let r = self.g.let_(&mut self.cap_body, ty, Expr::Builtin(b, vs));
        Ok(SymVal::Cap(r, ty))
    }
}

enum SymFlow {
    Next,
    Return(Option<SymVal>),
    Yield(Vec<SymVal>),
    Break(Vec<SymVal>),
    Continue(Vec<SymVal>),
}

fn code_u32(v: &SymVal) -> Result<u32> {
    match v {
        SymVal::Const(c) => c.as_u32().ok_or_else(|| Error::internal("tape_v3: expected u32 code")),
        _ => Err(Error::internal(format!("tape_v3: non-constant opcode/register {v:?}"))),
    }
}

fn code_u32_in(v: &SymVal, fname: &str, field: &str) -> Result<u32> {
    match v {
        SymVal::Const(c) => c.as_u32().ok_or_else(|| Error::internal(format!("tape_v3[{fname}.{field}]: expected u32 code"))),
        _ => Err(Error::internal(format!("tape_v3[{fname}.{field}]: non-constant opcode/register {v:?}"))),
    }
}

fn fold_const_bin(op: BinOp, a: SymConst, b: SymConst) -> Option<SymConst> {
    Some(match (a, b) {
        (SymConst::F32(x), SymConst::F32(y)) => match op {
            BinOp::Add => SymConst::F32(x + y),
            BinOp::Sub => SymConst::F32(x - y),
            BinOp::Mul => SymConst::F32(x * y),
            BinOp::Div => SymConst::F32(x / y),
            BinOp::Rem => SymConst::F32(x % y),
            BinOp::Lt => SymConst::Bool(x < y),
            BinOp::Le => SymConst::Bool(x <= y),
            BinOp::Gt => SymConst::Bool(x > y),
            BinOp::Ge => SymConst::Bool(x >= y),
            BinOp::Eq => SymConst::Bool(x == y),
            BinOp::Ne => SymConst::Bool(x != y),
            _ => return None,
        },
        (SymConst::U32(x), SymConst::U32(y)) => match op {
            BinOp::Add | BinOp::WrappingAdd => SymConst::U32(x.wrapping_add(y)),
            BinOp::Sub | BinOp::WrappingSub => SymConst::U32(x.wrapping_sub(y)),
            BinOp::Mul | BinOp::WrappingMul => SymConst::U32(x.wrapping_mul(y)),
            BinOp::Div if y != 0 => SymConst::U32(x / y),
            BinOp::Rem if y != 0 => SymConst::U32(x % y),
            BinOp::BitAnd => SymConst::U32(x & y),
            BinOp::BitOr => SymConst::U32(x | y),
            BinOp::BitXor => SymConst::U32(x ^ y),
            BinOp::Shl => SymConst::U32(x << (y & 31)),
            BinOp::Shr => SymConst::U32(x >> (y & 31)),
            BinOp::Lt => SymConst::Bool(x < y),
            BinOp::Le => SymConst::Bool(x <= y),
            BinOp::Gt => SymConst::Bool(x > y),
            BinOp::Ge => SymConst::Bool(x >= y),
            BinOp::Eq => SymConst::Bool(x == y),
            BinOp::Ne => SymConst::Bool(x != y),
            _ => return None,
        },
        (SymConst::I32(x), SymConst::I32(y)) => match op {
            BinOp::Add | BinOp::WrappingAdd => SymConst::I32(x.wrapping_add(y)),
            BinOp::Sub | BinOp::WrappingSub => SymConst::I32(x.wrapping_sub(y)),
            BinOp::Mul | BinOp::WrappingMul => SymConst::I32(x.wrapping_mul(y)),
            BinOp::Div if y != 0 => SymConst::I32(x.wrapping_div(y)),
            BinOp::Rem if y != 0 => SymConst::I32(x.wrapping_rem(y)),
            BinOp::BitAnd => SymConst::I32(x & y),
            BinOp::BitOr => SymConst::I32(x | y),
            BinOp::BitXor => SymConst::I32(x ^ y),
            BinOp::Shl => SymConst::I32(x << (y & 31)),
            BinOp::Shr => SymConst::I32(x >> (y & 31)),
            BinOp::Lt => SymConst::Bool(x < y),
            BinOp::Le => SymConst::Bool(x <= y),
            BinOp::Gt => SymConst::Bool(x > y),
            BinOp::Ge => SymConst::Bool(x >= y),
            BinOp::Eq => SymConst::Bool(x == y),
            BinOp::Ne => SymConst::Bool(x != y),
            _ => return None,
        },
        (SymConst::Bool(x), SymConst::Bool(y)) => match op {
            BinOp::And | BinOp::BitAnd => SymConst::Bool(x && y),
            BinOp::Or | BinOp::BitOr => SymConst::Bool(x || y),
            BinOp::BitXor => SymConst::Bool(x ^ y),
            BinOp::Eq => SymConst::Bool(x == y),
            BinOp::Ne => SymConst::Bool(x != y),
            _ => return None,
        },
        _ => return None,
    })
}

fn fold_const_builtin(b: Builtin, cs: &[SymConst]) -> Option<SymConst> {
    use Builtin as B;
    match (b, cs) {
        (B::Min, [SymConst::F32(a), SymConst::F32(b)]) => Some(SymConst::F32(a.min(*b))),
        (B::Max, [SymConst::F32(a), SymConst::F32(b)]) => Some(SymConst::F32(a.max(*b))),
        (B::Min, [SymConst::U32(a), SymConst::U32(b)]) => Some(SymConst::U32((*a).min(*b))),
        (B::Max, [SymConst::U32(a), SymConst::U32(b)]) => Some(SymConst::U32((*a).max(*b))),
        (B::Min, [SymConst::I32(a), SymConst::I32(b)]) => Some(SymConst::I32((*a).min(*b))),
        (B::Max, [SymConst::I32(a), SymConst::I32(b)]) => Some(SymConst::I32((*a).max(*b))),
        (B::Abs, [SymConst::F32(a)]) => Some(SymConst::F32(a.abs())),
        (B::Sqrt, [SymConst::F32(a)]) => Some(SymConst::F32(a.sqrt())),
        (B::Sin, [SymConst::F32(a)]) => Some(SymConst::F32(a.sin())),
        (B::Cos, [SymConst::F32(a)]) => Some(SymConst::F32(a.cos())),
        (B::Exp, [SymConst::F32(a)]) => Some(SymConst::F32(a.exp())),
        (B::Exp2, [SymConst::F32(a)]) => Some(SymConst::F32(a.exp2())),
        (B::Log, [SymConst::F32(a)]) => Some(SymConst::F32(a.ln())),
        (B::Floor, [SymConst::F32(a)]) => Some(SymConst::F32(a.floor())),
        (B::Ceil, [SymConst::F32(a)]) => Some(SymConst::F32(a.ceil())),
        (B::Fract, [SymConst::F32(a)]) => Some(SymConst::F32(a - a.floor())),
        (B::Saturate, [SymConst::F32(a)]) => Some(SymConst::F32(a.clamp(0.0, 1.0))),
        (B::Clamp, [SymConst::F32(x), SymConst::F32(lo), SymConst::F32(hi)]) => {
            Some(SymConst::F32(x.clamp(*lo, *hi)))
        }
        (B::Clamp, [SymConst::U32(x), SymConst::U32(lo), SymConst::U32(hi)]) => {
            Some(SymConst::U32((*x).clamp(*lo, *hi)))
        }
        (B::Mix, [SymConst::F32(a), SymConst::F32(b), SymConst::F32(t)]) => {
            Some(SymConst::F32(a + (b - a) * t))
        }
        (B::Pow, [SymConst::F32(a), SymConst::F32(b)]) => Some(SymConst::F32(a.powf(*b))),
        (B::Atan2, [SymConst::F32(y), SymConst::F32(x)]) => Some(SymConst::F32(y.atan2(*x))),
        _ => None,
    }
}

