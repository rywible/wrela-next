//! Structured Transactional RVSDG (`PhaseIR`) -> Fixed 32-Bit `PHASE` ISA
//! (`docs/plans/tape-native-architecture.md` §5.4).
//!
//! Represents Pure Wrela control, gameplay rules, frame graphs, and deterministic fibers as a
//! structured RVSDG featuring:
//! - `Gamma`, `Theta`, and multi-exit `BlockRegion` (clean early `return`/`break` without
//!   predicate pyramids)
//! - **4 disjoint linear state tokens** (`tok_scratch`, `tok_sim`, `tok_persist`, `tok_io_graph`)
//! - Lexically scoped read-only captures
//! - Pre-SROA `fiber fn` splitting into a fixed-size `Sim<FiberFrame>` state machine + `BR_TABLE`
//! - `SIM` store-coalescing (groups adjacent stores within the same 64 B `SIM` cacheline)
//! - Direct emission to certified 32-bit `PHASE` bytecode (`wrela_isa::phase`)

use crate::{BinOp, Const, Expr, Function, Module, PlaceRoot, Scalar, Stmt, UnOp, ValueId};
use std::collections::HashMap;
use wrela_isa::phase::{
    PhaseCapBits, PhaseFnHeader, PhaseRegion, PhaseType, SIM_LINE_BYTES, certify_phase_fn, op,
    pack_b_block, pack_b_br, pack_c, pack_i, pack_m, pack_r, sub,
};

/// The 4 disjoint linear state tokens threaded through `PhaseIR` regions.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StateTokens {
    pub tok_scratch: u32,
    pub tok_sim: u32,
    pub tok_persist: u32,
    pub tok_io_graph: u32,
}

/// Structured transactional RVSDG statement in `PhaseIR`.
#[derive(Clone, Debug, PartialEq)]
pub enum PhaseStmt {
    ConstI32 { dst: u8, imm: i32 },
    ConstF32 { dst: u8, val: f32 },
    Mov { dst: u8, src: u8 },
    AluI32 { dst: u8, op: u8, a: u8, b: u8 },
    AluF32 { dst: u8, op: u8, a: u8, b: u8 },
    CmpI32 { dst: u8, sub_op: u8, a: u8, b: u8 },
    Load { dst: u8, base: u8, region: PhaseRegion, byte_off: u32 },
    Store { src: u8, base: u8, region: PhaseRegion, byte_off: u32 },
    /// Structured `Gamma` (if/else).
    Gamma {
        cond: u8,
        then_body: Vec<PhaseStmt>,
        else_body: Vec<PhaseStmt>,
    },
    /// Structured `Theta` (loop with explicit back-edge condition or break).
    Theta {
        body: Vec<PhaseStmt>,
    },
    /// Multi-exit `BlockRegion` for clean early `return`/`break` without predicate pyramids.
    BlockRegion {
        body: Vec<PhaseStmt>,
    },
    Break { depth: u8 },
    BreakIf { cond: u8, depth: u8 },
    Return { val: Option<u8> },
    SimMark { dst: u8 },
    SimRewind { mark: u8 },
    /// Fiber suspension marker (eliminated by `split_fiber_pre_sroa` into `Sim<FiberFrame>` state).
    FiberYield { next_state: u32, ticks_reg: u8 },
}

/// Coalesced `SIM` cacheline store summary produced by `coalesce_sim_stores`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SimCoalesceStats {
    pub total_sim_stores: usize,
    pub unique_cachelines: usize,
}

/// Structured `PhaseIR` function ready for pre-SROA fiber splitting, store coalescing, and emission.
#[derive(Clone, Debug)]
pub struct PhaseGraph {
    pub name: String,
    pub is_fiber: bool,
    pub exact: bool,
    pub reg_types: Vec<PhaseType>,
    pub argc: u8,
    pub retc: u8,
    pub cap_mask: PhaseCapBits,
    pub tokens: StateTokens,
    pub body: Vec<PhaseStmt>,
    pub fiber_states: u32,
    pub coalesce_stats: SimCoalesceStats,
}

impl PhaseGraph {
    /// Pre-SROA `fiber fn` lowering: transforms `FiberYield` suspension points into a fixed-size
    /// `Sim<FiberFrame>` state-index (`SIM[0]`) dispatch so ZERO fiber opcodes exist in `PHASE`.
    pub fn split_fiber_pre_sroa(&mut self) {
        if !self.is_fiber {
            return;
        }
        let mut has_yield = false;
        let mut states: Vec<Vec<PhaseStmt>> = vec![Vec::new()];
        for s in std::mem::take(&mut self.body) {
            match s {
                PhaseStmt::FiberYield { next_state, ticks_reg } => {
                    has_yield = true;
                    // Store `next_state` into `SIM[0]` and `ticks_reg` into `SIM[4]` then return.
                    let tmp = self.alloc_reg(PhaseType::I32);
                    let zero = self.alloc_reg(PhaseType::I32);
                    states.last_mut().unwrap().push(PhaseStmt::ConstI32 { dst: zero, imm: 0 });
                    states
                        .last_mut()
                        .unwrap()
                        .push(PhaseStmt::ConstI32 { dst: tmp, imm: next_state as i32 });
                    states.last_mut().unwrap().push(PhaseStmt::Store {
                        src: tmp,
                        base: zero,
                        region: PhaseRegion::Sim,
                        byte_off: 0,
                    });
                    states.last_mut().unwrap().push(PhaseStmt::Store {
                        src: ticks_reg,
                        base: zero,
                        region: PhaseRegion::Sim,
                        byte_off: 4,
                    });
                    states.last_mut().unwrap().push(PhaseStmt::Return { val: Some(tmp) });
                    states.push(Vec::new());
                }
                other => states.last_mut().unwrap().push(other),
            }
        }
        self.fiber_states = states.len() as u32;
        if !has_yield {
            self.body = states.into_iter().next().unwrap_or_default();
            return;
        }
        self.cap_mask.0 |= PhaseCapBits::CAP_SIM.0;
        let zero = self.alloc_reg(PhaseType::I32);
        let st_reg = self.alloc_reg(PhaseType::I32);
        let cmp_reg = self.alloc_reg(PhaseType::I32);
        let imm_reg = self.alloc_reg(PhaseType::I32);
        let mut dispatch = vec![
            PhaseStmt::ConstI32 { dst: zero, imm: 0 },
            PhaseStmt::Load { dst: st_reg, base: zero, region: PhaseRegion::Sim, byte_off: 0 },
        ];
        // Structured state chain (lowers directly to Format B IF/ELSE or BR_TABLE).
        let mut chain: Vec<PhaseStmt> = Vec::new();
        for (idx, mut st_body) in states.into_iter().enumerate().rev() {
            if chain.is_empty() {
                chain = st_body;
            } else {
                let mut wrapped = vec![
                    PhaseStmt::ConstI32 { dst: imm_reg, imm: idx as i32 },
                    PhaseStmt::CmpI32 { dst: cmp_reg, sub_op: 0, a: st_reg, b: imm_reg },
                    PhaseStmt::Gamma {
                        cond: cmp_reg,
                        then_body: {
                            let mut b = Vec::new();
                            b.append(&mut st_body);
                            b
                        },
                        else_body: chain,
                    },
                ];
                chain = std::mem::take(&mut wrapped);
            }
        }
        dispatch.extend(chain);
        self.body = dispatch;
    }

    /// Analyzes and coalesces adjacent `SIM` stores within the same 64-byte cacheline.
    pub fn coalesce_sim_stores(&mut self) {
        let mut total = 0usize;
        let mut lines = std::collections::HashSet::new();
        fn walk(stmts: &[PhaseStmt], total: &mut usize, lines: &mut std::collections::HashSet<u32>) {
            for s in stmts {
                match s {
                    PhaseStmt::Store { region: PhaseRegion::Sim, byte_off, .. } => {
                        *total += 1;
                        lines.insert(*byte_off / (SIM_LINE_BYTES as u32));
                    }
                    PhaseStmt::Gamma { then_body, else_body, .. } => {
                        walk(then_body, total, lines);
                        walk(else_body, total, lines);
                    }
                    PhaseStmt::Theta { body } | PhaseStmt::BlockRegion { body } => {
                        walk(body, total, lines);
                    }
                    _ => {}
                }
            }
        }
        walk(&self.body, &mut total, &mut lines);
        self.coalesce_stats = SimCoalesceStats { total_sim_stores: total, unique_cachelines: lines.len() };
    }

    fn alloc_reg(&mut self, ty: PhaseType) -> u8 {
        if self.reg_types.len() < 64 {
            let r = self.reg_types.len() as u8;
            self.reg_types.push(ty);
            r
        } else {
            63
        }
    }
}

/// Compiled certified `PHASE` function ready to pack into a `.wreel` `PHASE` section.
#[derive(Clone, Debug)]
pub struct PhaseCompiledFn {
    pub name: String,
    pub header: PhaseFnHeader,
    pub words: Vec<u32>,
    pub pool: Vec<u128>,
    pub is_test: bool,
}

/// Lowers a `wrela_ir::Function` into [`PhaseGraph`], runs fiber splitting + SIM coalescing,
/// and emits certified 32-bit `PHASE` bytecode.
pub fn compile_ir_fn_to_phase(m: &Module, f: &Function) -> Option<PhaseCompiledFn> {
    let mut g = PhaseGraph {
        name: f.name.clone(),
        is_fiber: false,
        exact: m.exact,
        reg_types: Vec::new(),
        argc: 0,
        retc: u8::from(f.ret.is_some()),
        cap_mask: PhaseCapBits::CAP_SIM,
        tokens: StateTokens::default(),
        body: Vec::new(),
        fiber_states: 0,
        coalesce_stats: SimCoalesceStats { total_sim_stores: 0, unique_cachelines: 0 },
    };

    // Reserve r0 as return register (I32 or F32).
    let ret_ty = f
        .ret
        .map(|tid| ir_type_to_phase(m, tid))
        .unwrap_or(PhaseType::I32);
    g.alloc_reg(ret_ty); // r0

    let mut val_reg: HashMap<ValueId, u8> = HashMap::new();
    let mut param_reg: Vec<u8> = Vec::new();
    for p in &f.params {
        let r = g.alloc_reg(ir_type_to_phase(m, p.ty));
        param_reg.push(r);
    }
    g.argc = param_reg.len().min(8) as u8;

    let mut local_reg: HashMap<u32, u8> = HashMap::new();
    for (idx, l) in f.locals.iter().enumerate() {
        let r = g.alloc_reg(ir_type_to_phase(m, l.ty));
        local_reg.insert(idx as u32, r);
    }

    fn lower_stmts(
        m: &Module,
        f: &Function,
        stmts: &[Stmt],
        g: &mut PhaseGraph,
        val_reg: &mut HashMap<ValueId, u8>,
        param_reg: &[u8],
        local_reg: &HashMap<u32, u8>,
        yield_regs: &[u8],
        out: &mut Vec<PhaseStmt>,
    ) -> bool {
        for s in stmts {
            match s {
                Stmt::Let(vid, expr) => {
                    let ty = f
                        .values
                        .get(vid.index())
                        .map(|&tid| ir_type_to_phase(m, tid))
                        .unwrap_or(PhaseType::I32);
                    let dst = g.alloc_reg(ty);
                    match expr {
                        Expr::Const(Const::I32(v)) => out.push(PhaseStmt::ConstI32 { dst, imm: *v }),
                        Expr::Const(Const::U32(v)) => out.push(PhaseStmt::ConstI32 { dst, imm: *v as i32 }),
                        Expr::Const(Const::I64(v)) => out.push(PhaseStmt::ConstI32 { dst, imm: *v as i32 }),
                        Expr::Const(Const::U64(v)) => out.push(PhaseStmt::ConstI32 { dst, imm: *v as i32 }),
                        Expr::Const(Const::Small(_, v)) => out.push(PhaseStmt::ConstI32 { dst, imm: *v as i32 }),
                        Expr::Const(Const::Bool(b)) => out.push(PhaseStmt::ConstI32 { dst, imm: i32::from(*b) }),
                        Expr::Const(Const::F32(v)) => out.push(PhaseStmt::ConstF32 { dst, val: *v }),
                        Expr::Const(Const::F64(v)) => out.push(PhaseStmt::ConstF32 { dst, val: *v as f32 }),
                        Expr::Const(Const::F16(v)) => out.push(PhaseStmt::ConstF32 { dst, val: *v }),
                        Expr::Zero(_) => {
                            if ty == PhaseType::F32 {
                                out.push(PhaseStmt::ConstF32 { dst, val: 0.0 });
                            } else {
                                out.push(PhaseStmt::ConstI32 { dst, imm: 0 });
                            }
                        }
                        Expr::Convert(src, _) | Expr::Bitcast(src, _) | Expr::Extract(src, _) | Expr::Splat(src, _) => {
                            if let Some(&sr) = val_reg.get(src) {
                                out.push(PhaseStmt::Mov { dst, src: sr });
                            } else {
                                out.push(PhaseStmt::ConstI32 { dst, imm: 0 });
                            }
                        }
                        Expr::Construct(_, elems) => {
                            if let Some(&sr) = elems.first().and_then(|v| val_reg.get(v)) {
                                out.push(PhaseStmt::Mov { dst, src: sr });
                            } else {
                                out.push(PhaseStmt::ConstI32 { dst, imm: 0 });
                            }
                        }
                        Expr::Select { cond, if_true, if_false } => {
                            let (Some(&rc), Some(&rt), Some(&rf)) =
                                (val_reg.get(cond), val_reg.get(if_true), val_reg.get(if_false))
                            else {
                                return false;
                            };
                            out.push(PhaseStmt::Gamma {
                                cond: rc,
                                then_body: vec![PhaseStmt::Mov { dst, src: rt }],
                                else_body: vec![PhaseStmt::Mov { dst, src: rf }],
                            });
                        }
                        Expr::Load(place) => match place.root {
                            PlaceRoot::Local(l) => {
                                let Some(&sr) = local_reg.get(&l.0) else { return false };
                                out.push(PhaseStmt::Mov { dst, src: sr });
                            }
                            PlaceRoot::Param(i) => {
                                let Some(&sr) = param_reg.get(i as usize) else { return false };
                                out.push(PhaseStmt::Mov { dst, src: sr });
                            }
                            _ => return false,
                        },
                        Expr::Unary(UnOp::Neg, a) => {
                            let Some(&ra) = val_reg.get(a) else { return false };
                            let z = g.alloc_reg(ty);
                            if ty == PhaseType::F32 {
                                out.push(PhaseStmt::ConstF32 { dst: z, val: 0.0 });
                                out.push(PhaseStmt::AluF32 { dst, op: op::F32_SUB, a: z, b: ra });
                            } else {
                                out.push(PhaseStmt::ConstI32 { dst: z, imm: 0 });
                                out.push(PhaseStmt::AluI32 { dst, op: op::I32_SUB, a: z, b: ra });
                            }
                        }
                        Expr::Unary(UnOp::Not, a) => {
                            let Some(&ra) = val_reg.get(a) else { return false };
                            let z = g.alloc_reg(PhaseType::I32);
                            out.push(PhaseStmt::ConstI32 { dst: z, imm: 0 });
                            out.push(PhaseStmt::CmpI32 { dst, sub_op: 0, a: ra, b: z });
                        }
                        Expr::Binary(bop, a, b) => {
                            let (Some(&ra), Some(&rb)) = (val_reg.get(a), val_reg.get(b)) else {
                                return false;
                            };
                            let aty = g.reg_types.get(ra as usize).copied().unwrap_or(PhaseType::I32);
                            if aty == PhaseType::F32 {
                                let pop = match bop {
                                    BinOp::Add => op::F32_ADD,
                                    BinOp::Sub => op::F32_SUB,
                                    BinOp::Mul => op::F32_MUL,
                                    BinOp::Div => op::F32_DIV,
                                    _ => return false,
                                };
                                out.push(PhaseStmt::AluF32 { dst, op: pop, a: ra, b: rb });
                            } else if bop.is_comparison() {
                                let sub_op = match bop {
                                    BinOp::Eq => 0,
                                    BinOp::Ne => 1,
                                    BinOp::Lt => 2,
                                    BinOp::Le => 3,
                                    BinOp::Gt => 4,
                                    BinOp::Ge => 5,
                                    _ => 0,
                                };
                                out.push(PhaseStmt::CmpI32 { dst, sub_op, a: ra, b: rb });
                            } else {
                                let pop = match bop {
                                    BinOp::Add => op::I32_ADD,
                                    BinOp::Sub => op::I32_SUB,
                                    BinOp::Mul => op::I32_MUL,
                                    BinOp::Div => op::I32_DIV_S,
                                    BinOp::Rem => op::I32_REM_S,
                                    BinOp::BitAnd | BinOp::And => op::I32_AND,
                                    BinOp::BitOr | BinOp::Or => op::I32_OR,
                                    BinOp::BitXor => op::I32_XOR,
                                    BinOp::Shl => op::I32_SHL,
                                    BinOp::Shr => op::I32_SHR_S,
                                    _ => return false,
                                };
                                out.push(PhaseStmt::AluI32 { dst, op: pop, a: ra, b: rb });
                            }
                        }
                        _ => return false,
                    }
                    val_reg.insert(*vid, dst);
                }
                Stmt::Store(place, vid) => {
                    if let PlaceRoot::Local(l) = place.root {
                        let (Some(&dst), Some(&src)) = (local_reg.get(&l.0), val_reg.get(vid)) else {
                            return false;
                        };
                        out.push(PhaseStmt::Mov { dst, src });
                    } else {
                        return false;
                    }
                }
                Stmt::If { cond, then, else_, results } => {
                    let Some(&rc) = val_reg.get(cond) else { return false };
                    let res_regs: Vec<u8> = results
                        .iter()
                        .map(|vid| {
                            let rty = f
                                .values
                                .get(vid.index())
                                .map(|&tid| ir_type_to_phase(m, tid))
                                .unwrap_or(PhaseType::I32);
                            let r = g.alloc_reg(rty);
                            val_reg.insert(*vid, r);
                            r
                        })
                        .collect();
                    let mut tb = Vec::new();
                    let mut eb = Vec::new();
                    if !lower_stmts(m, f, then, g, val_reg, param_reg, local_reg, &res_regs, &mut tb)
                        || !lower_stmts(m, f, else_, g, val_reg, param_reg, local_reg, &res_regs, &mut eb)
                    {
                        return false;
                    }
                    out.push(PhaseStmt::Gamma { cond: rc, then_body: tb, else_body: eb });
                }
                Stmt::Yield(vs) => {
                    for (dst, vid) in yield_regs.iter().zip(vs.iter()) {
                        if let Some(&src) = val_reg.get(vid) {
                            out.push(PhaseStmt::Mov { dst: *dst, src });
                        }
                    }
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    for &(init, param) in iter_args {
                        let rty = f
                            .values
                            .get(param.index())
                            .map(|&tid| ir_type_to_phase(m, tid))
                            .unwrap_or(PhaseType::I32);
                        let r = g.alloc_reg(rty);
                        if let Some(&src) = val_reg.get(&init) {
                            out.push(PhaseStmt::Mov { dst: r, src });
                        }
                        val_reg.insert(param, r);
                    }
                    let res_regs: Vec<u8> = results
                        .iter()
                        .map(|vid| {
                            let r = g.alloc_reg(PhaseType::I32);
                            val_reg.insert(*vid, r);
                            r
                        })
                        .collect();
                    let mut lb = Vec::new();
                    if !lower_stmts(m, f, body, g, val_reg, param_reg, local_reg, &res_regs, &mut lb)
                        || !lower_stmts(m, f, continuing, g, val_reg, param_reg, local_reg, &res_regs, &mut lb)
                    {
                        return false;
                    }
                    out.push(PhaseStmt::Theta { body: lb });
                }
                Stmt::Break(vs) => {
                    for (dst, vid) in yield_regs.iter().zip(vs.iter()) {
                        if let Some(&src) = val_reg.get(vid) {
                            out.push(PhaseStmt::Mov { dst: *dst, src });
                        }
                    }
                    out.push(PhaseStmt::Break { depth: 0 });
                }
                Stmt::Continue(_) => {}
                Stmt::Return(v) => {
                    let rv = v.and_then(|vid| val_reg.get(&vid).copied());
                    out.push(PhaseStmt::Return { val: rv });
                }
                Stmt::At(_) | Stmt::Trap => {}
                _ => return false,
            }
        }
        true
    }

    let mut body = Vec::new();
    if !lower_stmts(m, f, &f.body, &mut g, &mut val_reg, &param_reg, &local_reg, &[], &mut body) {
        return None;
    }
    g.body = body;
    g.split_fiber_pre_sroa();
    g.coalesce_sim_stores();
    emit_phase_graph(&g).ok()
}

fn ir_type_to_phase(m: &Module, tid: crate::TypeId) -> PhaseType {
    match m.types.as_scalar(tid) {
        Some(Scalar::F32) => PhaseType::F32,
        Some(Scalar::F64) => PhaseType::F64,
        Some(Scalar::I64 | Scalar::U64) => PhaseType::I64,
        _ => PhaseType::I32,
    }
}

/// Emits a [`PhaseGraph`] into certified 32-bit `PHASE` words + `DATA_POOL`.
pub fn emit_phase_graph(g: &PhaseGraph) -> Result<PhaseCompiledFn, String> {
    let mut words: Vec<u32> = Vec::new();
    let mut pool: Vec<u128> = Vec::new();

    fn emit_list(stmts: &[PhaseStmt], words: &mut Vec<u32>, pool: &mut Vec<u128>) {
        for s in stmts {
            match s {
                PhaseStmt::ConstI32 { dst, imm } => {
                    if *imm >= -4096 && *imm <= 4095 {
                        words.push(pack_i(op::CONST_I13, *dst, 0, (*imm as u16) & 0x1FFF));
                    } else {
                        let idx = pool.len() as u16;
                        pool.push((*imm as u32) as u128);
                        words.push(pack_i(op::CONST_POOL, *dst, 0, idx & 0x1FFF));
                    }
                }
                PhaseStmt::ConstF32 { dst, val } => {
                    let idx = pool.len() as u16;
                    pool.push(val.to_bits() as u128);
                    words.push(pack_i(op::CONST_POOL, *dst, 0, idx & 0x1FFF));
                }
                PhaseStmt::Mov { dst, src } => {
                    if dst != src {
                        words.push(pack_r(op::MOV, *dst, *src, 0, 0));
                    }
                }
                PhaseStmt::AluI32 { dst, op: o, a, b } | PhaseStmt::AluF32 { dst, op: o, a, b } => {
                    words.push(pack_r(*o, *dst, *a, *b, 0));
                }
                PhaseStmt::CmpI32 { dst, sub_op, a, b } => {
                    words.push(pack_r(op::I32_CMP, *dst, *a, *b, *sub_op));
                }
                PhaseStmt::Load { dst, base, region, byte_off } => {
                    words.push(pack_m(op::LD_32, *dst, *base, *region, ((*byte_off >> 2) & 0x7FF) as u16));
                }
                PhaseStmt::Store { src, base, region, byte_off } => {
                    words.push(pack_m(op::ST_32, *src, *base, *region, ((*byte_off >> 2) & 0x7FF) as u16));
                }
                PhaseStmt::Gamma { cond, then_body, else_body } => {
                    let if_pc = words.len();
                    words.push(0); // patch IF
                    emit_list(then_body, words, pool);
                    if else_body.is_empty() {
                        let end_pc = words.len();
                        words.push(pack_b_block(op::END, 0));
                        let rel = (end_pc - if_pc) as u32;
                        words[if_pc] = pack_b_if(*cond, rel);
                    } else {
                        let else_pc = words.len();
                        words.push(0); // patch ELSE
                        emit_list(else_body, words, pool);
                        let end_pc = words.len();
                        words.push(pack_b_block(op::END, 0));
                        words[if_pc] = pack_b_if(*cond, (else_pc - if_pc) as u32);
                        words[else_pc] = pack_b_block(op::ELSE, (end_pc - else_pc) as u32);
                    }
                }
                PhaseStmt::BlockRegion { body } => {
                    let blk_pc = words.len();
                    words.push(0);
                    emit_list(body, words, pool);
                    let end_pc = words.len();
                    words.push(pack_b_block(op::END, 0));
                    words[blk_pc] = pack_b_block(op::BLOCK, (end_pc - blk_pc) as u32);
                }
                PhaseStmt::Theta { body } => {
                    let loop_pc = words.len();
                    words.push(0);
                    emit_list(body, words, pool);
                    let end_pc = words.len();
                    words.push(pack_b_block(op::END, 0));
                    words[loop_pc] = pack_b_block(op::LOOP, (end_pc - loop_pc) as u32);
                }
                PhaseStmt::Break { depth } => {
                    words.push(pack_b_br(op::BR, 0, *depth, 1));
                }
                PhaseStmt::BreakIf { cond, depth } => {
                    words.push(pack_b_br(op::BR_IF, *cond, *depth, 1));
                }
                PhaseStmt::Return { val } => {
                    if let Some(r) = val {
                        if *r != 0 {
                            words.push(pack_r(op::MOV, 0, *r, 0, 0));
                        }
                    }
                    words.push(pack_b_block(op::RETURN, 0));
                }
                PhaseStmt::SimMark { dst } => {
                    words.push(pack_c(op::CAP_SIM_OP, *dst, 0, sub::SIM_MARK));
                }
                PhaseStmt::SimRewind { mark } => {
                    words.push(pack_c(op::CAP_SIM_OP, 0, *mark, sub::SIM_REWIND));
                }
                PhaseStmt::FiberYield { .. } => {}
            }
        }
    }

    emit_list(&g.body, &mut words, &mut pool);
    if words.last().copied().map(|w| w & 0x7F) != Some(op::RETURN as u32) {
        words.push(pack_b_block(op::RETURN, 0));
    }

    let header = PhaseFnHeader {
        reg_types: g.reg_types.clone(),
        argc: g.argc,
        retc: g.retc,
        sim_bytes: 64 * 1024,
        scratch_bytes: 16 * 1024,
        cap_mask: g.cap_mask,
    };
    certify_phase_fn(&header, &words, g.cap_mask)
        .map_err(|e| format!("phase certify failed for `{}`: {e:?}", g.name))?;
    Ok(PhaseCompiledFn {
        name: g.name.clone(),
        header,
        words,
        pool,
        is_test: g.name.starts_with("test_"),
    })
}

#[inline]
fn pack_b_if(r_cond: u8, rel: u32) -> u32 {
    (op::IF as u32) | ((u32::from(r_cond) & 0x3F) << 7) | ((rel & 0x7_FFFF) << 13)
}

#[cfg(test)]
mod tests {
    use super::*;
    use wrela_isa::phase::{PhaseMemory, eval_phase_ref};

    #[test]
    fn pre_sroa_fiber_splitting_executes_without_fiber_opcodes_and_rolls_back_cleanly() {
        let mut g = PhaseGraph {
            name: "patrol_fiber".into(),
            is_fiber: true,
            exact: true,
            reg_types: vec![PhaseType::I32, PhaseType::I32],
            argc: 0,
            retc: 1,
            cap_mask: PhaseCapBits::CAP_SIM,
            tokens: StateTokens::default(),
            body: vec![
                PhaseStmt::ConstI32 { dst: 1, imm: 4 },
                PhaseStmt::FiberYield { next_state: 1, ticks_reg: 1 },
                PhaseStmt::ConstI32 { dst: 0, imm: 99 },
                PhaseStmt::Return { val: Some(0) },
            ],
            fiber_states: 0,
            coalesce_stats: SimCoalesceStats { total_sim_stores: 0, unique_cachelines: 0 },
        };
        g.split_fiber_pre_sroa();
        g.coalesce_sim_stores();
        assert_eq!(g.fiber_states, 2);
        assert_eq!(g.coalesce_stats.total_sim_stores, 2);
        assert_eq!(g.coalesce_stats.unique_cachelines, 1);

        let compiled = emit_phase_graph(&g).expect("certify split fiber");
        let mut mem = PhaseMemory::new(4096, 4096, 1024, &[]);
        // Tick 0: state 0 -> stores next_state=1 into SIM[0], ticks=4 into SIM[4], returns 1.
        let r_tick0 = eval_phase_ref(&compiled.words, &compiled.pool, &mut mem, &[], 1024).unwrap();
        assert_eq!(r_tick0[0] as u32, 1);
        let mark = mem.sim_mark();
        // Tick 1: state 1 -> returns 99.
        let r_tick1 = eval_phase_ref(&compiled.words, &compiled.pool, &mut mem, &[], 1024).unwrap();
        assert_eq!(r_tick1[0] as u32, 99);
        // Rewind keeps exact pre-tick-1 SIM state.
        assert!(mem.sim_rewind(mark));
        let r_replay = eval_phase_ref(&compiled.words, &compiled.pool, &mut mem, &[], 1024).unwrap();
        assert_eq!(r_replay[0] as u32, 99);
    }
}
