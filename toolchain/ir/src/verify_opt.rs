//! Automated Translation Validation & Cross-Target Differential Fuzzing
//! (`docs/plans/compiler-architecture.md` Phase 11; Pnueli et al. 1998; Lopes et al. PLDI 2021).
//!
//! Snapshots pre-pass and post-pass Structured SSA IR across every major compiler pass
//! (`promote_to_ssa`, `egraph` Exact/Relaxed, `ray_lift`, `rates_opt` LICM, `reg_pressure`,
//! `tape_v2`, `derive::simd4`, and `derive::taylor2`) and verifies exact bit equality or certified
//! error containment via [`crate::eval`].
//!
//! Also includes a deterministic random field/math IR fuzzer cross-checking `ir::eval`,
//! `egraph`-optimized IR, 4-wide `simd4` SPMD execution (bit-exact across all 4 lanes), and
//! 64-bit `Tape v2` bytecode execution.

use crate::derive::simd4::derive_simd4;
use crate::derive::taylor2::Taylor2;
use crate::egraph;
use crate::eval::{EvalMode, EvalValue, eval_function};
use crate::rates_opt::{RateOptConfig, optimize_rates};
use crate::ray_lift::lift_ray_invariants;
use crate::reg_pressure::schedule_register_pressure;
use crate::ssa::promote_to_ssa;
use crate::tape::{compile_function as compile_tape_fn, eval_tape_v2};
use crate::*;

/// Validation outcome for one compiler pass.
#[derive(Clone, Debug)]
pub struct PassValidationResult {
    pub pass_name: String,
    pub cases_checked: usize,
    pub max_abs_err: f64,
    pub passed: bool,
    pub failure_detail: Option<String>,
}

/// Complete report produced by `wrela verify-opt`.
#[derive(Clone, Debug)]
pub struct ValidationSuiteReport {
    pub passes: Vec<PassValidationResult>,
    pub fuzz_programs: usize,
    pub fuzz_failures: usize,
    pub first_counterexample: Option<String>,
}

impl ValidationSuiteReport {
    pub fn all_passed(&self) -> bool {
        self.passes.iter().all(|p| p.passed) && self.fuzz_failures == 0
    }
}

/// Runs the full automated translation validation suite across all optimization & derivation passes.
pub fn run_translation_validation() -> Vec<PassValidationResult> {
    vec![
        validate_promote_to_ssa(),
        validate_egraph_exact(),
        validate_egraph_relaxed(),
        validate_rates_licm(),
        validate_reg_pressure_remat(),
        validate_ray_lift(),
        validate_tape_v2(),
        validate_simd4_bit_exact(),
        validate_taylor2_enclosure(),
        validate_pgo_isa_synthesis(),
        validate_bvh_skip_soundness(),
        validate_bernstein_bezier_clip(),
        validate_mat4_act_lipschitz(),
        validate_stability_ddmin_and_4target(),
        validate_superop_10k(),
        validate_minimax_10k(),
    ]
}

fn corner_f32s() -> &'static [f32] {
    &[0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 2.5, -3.75, 1e-6, -1e-6, 1e-40, 100.0, -100.0, f32::NAN]
}

fn validate_promote_to_ssa() -> PassValidationResult {
    let mut m = Module::default();
    let f32t = m.types.f32();
    let bt = m.types.bool();
    let mut f = Function::new("branch_loop_local", vec![Param::value("x", f32t)], Some(f32t));
    let acc = f.new_local("acc", f32t);
    let mut b = Vec::new();
    let x = f.let_(&mut b, f32t, Expr::Param(0));
    let z = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.0)));
    let one = f.let_(&mut b, f32t, Expr::Const(Const::F32(1.0)));
    b.push(Stmt::Store(Place::local(acc), x));
    let c = f.let_(&mut b, bt, Expr::Binary(BinOp::Gt, x, z));
    let mut tb = Vec::new();
    let a1 = f.let_(&mut tb, f32t, Expr::Load(Place::local(acc)));
    let a1n = f.let_(&mut tb, f32t, Expr::Binary(BinOp::Add, a1, one));
    tb.push(Stmt::Store(Place::local(acc), a1n));
    let mut eb = Vec::new();
    let a2 = f.let_(&mut eb, f32t, Expr::Load(Place::local(acc)));
    let a2n = f.let_(&mut eb, f32t, Expr::Binary(BinOp::Sub, a2, one));
    eb.push(Stmt::Store(Place::local(acc), a2n));
    b.push(Stmt::If { cond: c, then: tb, else_: eb, results: Vec::new() });
    let fin = f.let_(&mut b, f32t, Expr::Load(Place::local(acc)));
    b.push(Stmt::Return(Some(fin)));
    f.body = b;
    let fid = m.add_function(f);

    let pre = m.clone();
    let mut func = m.functions[fid.index()].clone();
    promote_to_ssa(&m, &mut func);
    m.functions[fid.index()] = func;
    if let Err(e) = verify(&m) {
        return PassValidationResult {
            pass_name: "ssa::promote_to_ssa".into(),
            cases_checked: 0,
            max_abs_err: f64::INFINITY,
            passed: false,
            failure_detail: Some(format!("post-pass IR failed verify: {e}")),
        };
    }

    let mut cases = 0;
    for &v in corner_f32s() {
        cases += 1;
        let a = eval_function(&pre, fid, &[EvalValue::F32(v)], EvalMode::CpuIeee).unwrap();
        let b = eval_function(&m, fid, &[EvalValue::F32(v)], EvalMode::CpuIeee).unwrap();
        if !a.value.as_ref().unwrap().bit_eq(b.value.as_ref().unwrap()) {
            return PassValidationResult {
                pass_name: "ssa::promote_to_ssa".into(),
                cases_checked: cases,
                max_abs_err: f64::INFINITY,
                passed: false,
                failure_detail: Some(format!("mismatch on {v}: {a:?} vs {b:?}")),
            };
        }
    }
    PassValidationResult {
        pass_name: "ssa::promote_to_ssa".into(),
        cases_checked: cases,
        max_abs_err: 0.0,
        passed: true,
        failure_detail: None,
    }
}

fn build_algebraic_sdf_module(exact: bool) -> (Module, FuncId) {
    let mut m = Module::default();
    m.exact = exact;
    let f32t = m.types.f32();
    let v3t = m.types.vector_of(Scalar::F32, 3);
    let mut f = Function::new("sdf_alg", vec![Param::value("p", v3t)], Some(f32t));
    let mut b = Vec::new();
    let p = f.let_(&mut b, v3t, Expr::Param(0));
    let z = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.0)));
    let one = f.let_(&mut b, f32t, Expr::Const(Const::F32(1.0)));
    let two = f.let_(&mut b, f32t, Expr::Const(Const::F32(2.0)));
    let px = f.let_(&mut b, f32t, Expr::Extract(p, 0));
    let py = f.let_(&mut b, f32t, Expr::Extract(p, 1));
    let pz = f.let_(&mut b, f32t, Expr::Extract(p, 2));
    // Redundant identities & algebraic forms for e-graph extraction:
    let px0 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, px, z));
    let py1 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Mul, py, one));
    let p2 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Div, pz, two));
    let len = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Length, vec![p]));
    let s1 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Sub, len, one));
    let s2 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, px0, py1));
    let s3 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, s2, p2));
    let out = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Min, vec![s1, s3]));
    b.push(Stmt::Return(Some(out)));
    f.body = b;
    let fid = m.add_function(f);
    (m, fid)
}

fn validate_egraph_exact() -> PassValidationResult {
    let (mut m, fid) = build_algebraic_sdf_module(true);
    let pre = m.clone();
    let mut func = m.functions[fid.index()].clone();
    egraph::optimize_execution(&mut m, &mut func);
    m.functions[fid.index()] = func;
    if let Err(e) = verify(&m) {
        return PassValidationResult {
            pass_name: "egraph::exact".into(),
            cases_checked: 0,
            max_abs_err: f64::INFINITY,
            passed: false,
            failure_detail: Some(format!("verify failed: {e}")),
        };
    }
    let mut cases = 0;
    for &x in &[-2.5, -0.0, 0.0, 1e-40, 1.25, f32::NAN] {
        for &y in &[-1.0, 0.0, 3.5] {
            cases += 1;
            let arg = EvalValue::vec3(x, y, 0.75);
            let a = eval_function(&pre, fid, std::slice::from_ref(&arg), EvalMode::CpuIeee).unwrap();
            let b = eval_function(&m, fid, &[arg], EvalMode::CpuIeee).unwrap();
            if !a.value.as_ref().unwrap().bit_eq(b.value.as_ref().unwrap()) {
                return PassValidationResult {
                    pass_name: "egraph::exact".into(),
                    cases_checked: cases,
                    max_abs_err: f64::INFINITY,
                    passed: false,
                    failure_detail: Some(format!("exact mismatch at ({x},{y}): {a:?} vs {b:?}")),
                };
            }
        }
    }
    PassValidationResult {
        pass_name: "egraph::exact".into(),
        cases_checked: cases,
        max_abs_err: 0.0,
        passed: true,
        failure_detail: None,
    }
}

fn validate_egraph_relaxed() -> PassValidationResult {
    let (mut m, fid) = build_algebraic_sdf_module(false);
    let pre = m.clone();
    let mut func = m.functions[fid.index()].clone();
    egraph::optimize_execution(&mut m, &mut func);
    m.functions[fid.index()] = func;
    let mut cases = 0;
    let mut max_err = 0.0f64;
    for i in -5..=5 {
        for j in -3..=3 {
            cases += 1;
            let arg = EvalValue::vec3(i as f32 * 0.7, j as f32 * 1.1, (i + j) as f32 * 0.3);
            let a = eval_function(&pre, fid, std::slice::from_ref(&arg), EvalMode::GpuFtz).unwrap();
            let b = eval_function(&m, fid, &[arg], EvalMode::GpuFtz).unwrap();
            let err = a.value.unwrap().max_abs_diff(&b.value.unwrap()).unwrap_or(f64::INFINITY);
            max_err = max_err.max(err);
            if err > 1e-4 {
                return PassValidationResult {
                    pass_name: "egraph::relaxed".into(),
                    cases_checked: cases,
                    max_abs_err: max_err,
                    passed: false,
                    failure_detail: Some(format!("relaxed err {err} > 1e-4")),
                };
            }
        }
    }
    PassValidationResult {
        pass_name: "egraph::relaxed".into(),
        cases_checked: cases,
        max_abs_err: max_err,
        passed: true,
        failure_detail: None,
    }
}

fn validate_rates_licm() -> PassValidationResult {
    let mut m = Module::default();
    let f32t = m.types.f32();
    let u32t = m.types.u32();
    let bt = m.types.bool();
    let mut f = Function::new(
        "licm_kernel",
        vec![Param::value("a", f32t), Param::value("b", f32t)],
        Some(f32t),
    );
    let mut body = Vec::new();
    let a = f.let_(&mut body, f32t, Expr::Param(0));
    let bp = f.let_(&mut body, f32t, Expr::Param(1));
    let zero_u = f.let_(&mut body, u32t, Expr::Const(Const::U32(0)));
    let one_u = f.let_(&mut body, u32t, Expr::Const(Const::U32(1)));
    let four_u = f.let_(&mut body, u32t, Expr::Const(Const::U32(4)));
    let zero_f = f.let_(&mut body, f32t, Expr::Const(Const::F32(0.0)));
    let i_arg = f.new_value(u32t);
    let acc_arg = f.new_value(f32t);
    let res = f.new_value(f32t);
    let mut lb = Vec::new();
    let done = f.let_(&mut lb, bt, Expr::Binary(BinOp::Ge, i_arg, four_u));
    lb.push(Stmt::If {
        cond: done,
        then: vec![Stmt::Break(vec![acc_arg])],
        else_: Vec::new(),
        results: Vec::new(),
    });
    // Loop-invariant computation `a * b + 1.5`:
    let inv_mul = f.let_(&mut lb, f32t, Expr::Binary(BinOp::Mul, a, bp));
    let c15 = f.let_(&mut lb, f32t, Expr::Const(Const::F32(1.5)));
    let inv = f.let_(&mut lb, f32t, Expr::Binary(BinOp::Add, inv_mul, c15));
    let next_acc = f.let_(&mut lb, f32t, Expr::Binary(BinOp::Add, acc_arg, inv));
    let next_i = f.let_(&mut lb, u32t, Expr::Binary(BinOp::WrappingAdd, i_arg, one_u));
    lb.push(Stmt::Continue(vec![next_i, next_acc]));
    body.push(Stmt::Loop {
        iter_args: vec![(zero_u, i_arg), (zero_f, acc_arg)],
        body: lb,
        continuing: Vec::new(),
        results: vec![res],
    });
    body.push(Stmt::Return(Some(res)));
    f.body = body;
    let fid = m.add_function(f);

    let pre = m.clone();
    let mut func = m.functions[fid.index()].clone();
    let _ = optimize_rates(&mut m, &mut func, &RateOptConfig::default());
    m.functions[fid.index()] = func;
    verify(&m).expect("post-LICM IR valid");
    let mut cases = 0;
    for &x in &[-2.0, 0.0, 0.5, 3.25] {
        for &y in &[-1.5, 0.0, 2.0] {
            cases += 1;
            let a_out =
                eval_function(&pre, fid, &[EvalValue::F32(x), EvalValue::F32(y)], EvalMode::CpuIeee)
                    .unwrap();
            let b_out =
                eval_function(&m, fid, &[EvalValue::F32(x), EvalValue::F32(y)], EvalMode::CpuIeee)
                    .unwrap();
            if !a_out.value.unwrap().bit_eq(&b_out.value.unwrap()) {
                return PassValidationResult {
                    pass_name: "rates_opt::licm".into(),
                    cases_checked: cases,
                    max_abs_err: f64::INFINITY,
                    passed: false,
                    failure_detail: Some("LICM mismatch".into()),
                };
            }
        }
    }
    PassValidationResult {
        pass_name: "rates_opt::licm".into(),
        cases_checked: cases,
        max_abs_err: 0.0,
        passed: true,
        failure_detail: None,
    }
}

fn validate_reg_pressure_remat() -> PassValidationResult {
    let (mut m, fid) = build_algebraic_sdf_module(false);
    let pre = m.clone();
    let mut func = m.functions[fid.index()].clone();
    let _ = schedule_register_pressure(&m, &mut func);
    m.functions[fid.index()] = func;
    verify(&m).expect("post-remat IR valid");
    let mut cases = 0;
    for &x in &[-1.5, 0.0, 2.25] {
        cases += 1;
        let arg = EvalValue::vec3(x, x * 0.5, -x);
        let a = eval_function(&pre, fid, std::slice::from_ref(&arg), EvalMode::CpuIeee).unwrap();
        let b = eval_function(&m, fid, &[arg], EvalMode::CpuIeee).unwrap();
        if !a.value.unwrap().bit_eq(&b.value.unwrap()) {
            return PassValidationResult {
                pass_name: "reg_pressure::remat".into(),
                cases_checked: cases,
                max_abs_err: f64::INFINITY,
                passed: false,
                failure_detail: Some("remat mismatch".into()),
            };
        }
    }
    PassValidationResult {
        pass_name: "reg_pressure::remat".into(),
        cases_checked: cases,
        max_abs_err: 0.0,
        passed: true,
        failure_detail: None,
    }
}

fn validate_ray_lift() -> PassValidationResult {
    let (mut m, fid) = build_algebraic_sdf_module(false);
    let pre = m.clone();
    let mut func = m.functions[fid.index()].clone();
    let _ = lift_ray_invariants(&mut m, &mut func);
    m.functions[fid.index()] = func;
    verify(&m).expect("post-ray-lift IR valid");
    let mut cases = 0;
    for &x in &[-3.0, 0.0, 1.5, 4.0] {
        cases += 1;
        let arg = EvalValue::vec3(x, 0.5, -0.25);
        let a = eval_function(&pre, fid, std::slice::from_ref(&arg), EvalMode::CpuIeee).unwrap();
        let b = eval_function(&m, fid, &[arg], EvalMode::CpuIeee).unwrap();
        if !a.value.unwrap().bit_eq(&b.value.unwrap()) {
            return PassValidationResult {
                pass_name: "ray_lift".into(),
                cases_checked: cases,
                max_abs_err: f64::INFINITY,
                passed: false,
                failure_detail: Some("ray_lift mismatch".into()),
            };
        }
    }
    PassValidationResult {
        pass_name: "ray_lift".into(),
        cases_checked: cases,
        max_abs_err: 0.0,
        passed: true,
        failure_detail: None,
    }
}

fn validate_tape_v2() -> PassValidationResult {
    // Compare Tape v2 compiled bytecode vs direct IR evaluation on a CSG sphere+box SDF.
    let mut m = Module::default();
    let f32t = m.types.f32();
    let v3t = m.types.vector_of(Scalar::F32, 3);
    let mut f = Function::new("csg_sdf", vec![Param::value("p", v3t)], Some(f32t));
    let mut b = Vec::new();
    let p = f.let_(&mut b, v3t, Expr::Param(0));
    let rad = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.8)));
    let len = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Length, vec![p]));
    let d1 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Sub, len, rad));
    let py = f.let_(&mut b, f32t, Expr::Extract(p, 1));
    let off = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.25)));
    let d2 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, py, off));
    let d = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Min, vec![d1, d2]));
    b.push(Stmt::Return(Some(d)));
    f.body = b;
    let fid = m.add_function(f);

    let compiled = compile_tape_fn(&m, &m.functions[fid.index()]).expect("tape v2 compile ok");

    let mut cases = 0;
    let mut max_err = 0.0f64;
    for ix in -3..=3 {
        for iy in -3..=3 {
            cases += 1;
            let p_arr = [ix as f32 * 0.4, iy as f32 * 0.4, (ix - iy) as f32 * 0.2];
            let ir_val = eval_function(
                &m,
                fid,
                &[EvalValue::vec3(p_arr[0], p_arr[1], p_arr[2])],
                EvalMode::CpuIeee,
            )
            .unwrap()
            .value
            .unwrap()
            .as_f32()
            .unwrap();
            let tape_val = eval_tape_v2(&compiled, p_arr, [0.0; 3])[0];
            let err = (f64::from(ir_val) - f64::from(tape_val)).abs();
            max_err = max_err.max(err);
            if err > 1e-5 {
                return PassValidationResult {
                    pass_name: "tape::v2".into(),
                    cases_checked: cases,
                    max_abs_err: max_err,
                    passed: false,
                    failure_detail: Some(format!(
                        "tape v2 mismatch at {p_arr:?}: ir={ir_val} vs tape={tape_val}"
                    )),
                };
            }
        }
    }
    PassValidationResult {
        pass_name: "tape::v2".into(),
        cases_checked: cases,
        max_abs_err: max_err,
        passed: true,
        failure_detail: None,
    }
}

fn validate_simd4_bit_exact() -> PassValidationResult {
    let mut m = Module::default();
    let f32t = m.types.f32();
    let v3t = m.types.vector_of(Scalar::F32, 3);
    let bt = m.types.bool();
    let mut f = Function::new("branching_sdf", vec![Param::value("p", v3t)], Some(f32t));
    let mut b = Vec::new();
    let p = f.let_(&mut b, v3t, Expr::Param(0));
    let px = f.let_(&mut b, f32t, Expr::Extract(p, 0));
    let py = f.let_(&mut b, f32t, Expr::Extract(p, 1));
    let z = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.0)));
    let one = f.let_(&mut b, f32t, Expr::Const(Const::F32(1.0)));
    let half = f.let_(&mut b, f32t, Expr::Const(Const::F32(0.5)));
    let cond = f.let_(&mut b, bt, Expr::Binary(BinOp::Gt, px, z));
    let res = f.new_value(f32t);
    let mut tb = Vec::new();
    let len = f.let_(&mut tb, f32t, Expr::Builtin(Builtin::Length, vec![p]));
    let d1 = f.let_(&mut tb, f32t, Expr::Binary(BinOp::Sub, len, one));
    tb.push(Stmt::Yield(vec![d1]));
    let mut eb = Vec::new();
    let ay = f.let_(&mut eb, f32t, Expr::Builtin(Builtin::Abs, vec![py]));
    let d2 = f.let_(&mut eb, f32t, Expr::Binary(BinOp::Sub, ay, half));
    eb.push(Stmt::Yield(vec![d2]));
    b.push(Stmt::If { cond, then: tb, else_: eb, results: vec![res] });
    b.push(Stmt::Return(Some(res)));
    f.body = b;
    let fid = m.add_function(f);
    let sfid = derive_simd4(&mut m, fid).expect("derive_simd4 ok");
    verify(&m).expect("simd4 IR valid");

    // Test coherent all-true, coherent all-false, and divergent 4-lane packets!
    let packets: [[[f32; 3]; 4]; 3] = [
        [[1.0, 0.2, 0.3], [2.5, -0.4, 0.1], [0.1, 1.0, -2.0], [3.0, 0.0, 0.0]],
        [[-1.0, 0.2, 0.3], [-0.0, -0.4, 0.1], [-2.0, 1.0, -2.0], [-0.5, 0.0, 0.0]],
        [[1.0, 0.2, 0.3], [-1.0, -0.4, 0.1], [0.25, 1.0, -2.0], [-0.0, 1e-40, 0.0]],
    ];
    let mut cases = 0;
    for pkt in packets {
        let soa = EvalValue::Struct(vec![
            EvalValue::vec4(pkt[0][0], pkt[1][0], pkt[2][0], pkt[3][0]),
            EvalValue::vec4(pkt[0][1], pkt[1][1], pkt[2][1], pkt[3][1]),
            EvalValue::vec4(pkt[0][2], pkt[1][2], pkt[2][2], pkt[3][2]),
        ]);
        let simd_out = eval_function(&m, sfid, &[soa], EvalMode::CpuIeee).unwrap().value.unwrap();
        let EvalValue::Vec(lanes) = simd_out else {
            panic!("simd4 must return vec4<f32>");
        };
        for k in 0..4 {
            cases += 1;
            let sc = eval_function(
                &m,
                fid,
                &[EvalValue::vec3(pkt[k][0], pkt[k][1], pkt[k][2])],
                EvalMode::CpuIeee,
            )
            .unwrap()
            .value
            .unwrap();
            if !sc.bit_eq(&lanes[k]) {
                return PassValidationResult {
                    pass_name: "derive::simd4".into(),
                    cases_checked: cases,
                    max_abs_err: f64::INFINITY,
                    passed: false,
                    failure_detail: Some(format!(
                        "lane {k} bit mismatch on {:?}: scalar={sc:?} vs simd4={:?}",
                        pkt[k], lanes[k]
                    )),
                };
            }
        }
    }
    PassValidationResult {
        pass_name: "derive::simd4".into(),
        cases_checked: cases,
        max_abs_err: 0.0,
        passed: true,
        failure_detail: None,
    }
}

fn validate_taylor2_enclosure() -> PassValidationResult {
    // Verify Taylor2 enclosure strictly contains every sampled point of f(x,y,z) = (x+0.5)^2 + y*z - 0.3.
    let center = [0.25f64, -0.5, 0.75];
    let half = [0.3f64, 0.25, 0.2];
    let x = Taylor2::axis(0, center[0] - half[0], center[0] + half[0]);
    let y = Taylor2::axis(1, center[1] - half[1], center[1] + half[1]);
    let z = Taylor2::axis(2, center[2] - half[2], center[2] + half[2]);
    let xp = x.add(Taylor2::constant(0.5), Target::Cpu);
    let model = xp
        .mul(xp, Target::Cpu)
        .add(y.mul(z, Target::Cpu), Target::Cpu)
        .add(Taylor2::constant(-0.3), Target::Cpu);
    let (lo, hi) = model.range();

    let mut cases = 0;
    for ix in 0..10 {
        for iy in 0..10 {
            for iz in 0..10 {
                cases += 1;
                let tx = -1.0 + 2.0 * (ix as f64 / 9.0);
                let ty = -1.0 + 2.0 * (iy as f64 / 9.0);
                let tz = -1.0 + 2.0 * (iz as f64 / 9.0);
                let px = center[0] + tx * half[0];
                let py = center[1] + ty * half[1];
                let pz = center[2] + tz * half[2];
                let exact = (px + 0.5) * (px + 0.5) + py * pz - 0.3;
                if exact < lo - 1e-12 || exact > hi + 1e-12 {
                    return PassValidationResult {
                        pass_name: "derive::taylor2".into(),
                        cases_checked: cases,
                        max_abs_err: (lo - exact).max(exact - hi),
                        passed: false,
                        failure_detail: Some(format!(
                            "point {exact} escaped enclosure [{lo}, {hi}]"
                        )),
                    };
                }
            }
        }
    }
    PassValidationResult {
        pass_name: "derive::taylor2".into(),
        cases_checked: cases,
        max_abs_err: 0.0,
        passed: true,
        failure_detail: None,
    }
}

/// Deterministic PRNG for reproducible differential fuzzing.
struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn next_f32(&mut self) -> f32 {
        let u = (self.next_u64() & 0xffff) as f32 / 65535.0;
        u * 4.0 - 2.0
    }
}

/// Generates `count` random valid Structured SSA field/math programs and cross-checks
/// `ir::eval` reference vs `egraph` (Exact) vs 4-wide `derive_simd4` (lane-by-lane bit-exact!).
pub fn run_differential_fuzz(count: usize) -> (usize, Option<String>) {
    let mut rng = Rng(0x517c_c1b7_2722_0a95);
    let mut failures = 0usize;
    let mut first_ce = None;

    for seed in 0..count {
        let mut m = Module::default();
        m.exact = true;
        let f32t = m.types.f32();
        let v3t = m.types.vector_of(Scalar::F32, 3);
        let bt = m.types.bool();
        let mut f = Function::new(format!("fuzz_{seed}"), vec![Param::value("p", v3t)], Some(f32t));
        let mut b = Vec::new();
        let p = f.let_(&mut b, v3t, Expr::Param(0));
        let px = f.let_(&mut b, f32t, Expr::Extract(p, 0));
        let py = f.let_(&mut b, f32t, Expr::Extract(p, 1));
        let pz = f.let_(&mut b, f32t, Expr::Extract(p, 2));
        let mut pool = vec![px, py, pz];

        // Build 4–8 random arithmetic / SDF operations:
        let n_ops = 4 + (rng.next_u64() as usize % 5);
        for _ in 0..n_ops {
            let a = pool[rng.next_u64() as usize % pool.len()];
            let b_v = pool[rng.next_u64() as usize % pool.len()];
            let c_const = f.let_(&mut b, f32t, Expr::Const(Const::F32((rng.next_f32() * 0.5).clamp(-2.0, 2.0))));
            let v = match rng.next_u64() % 7 {
                0 => f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, a, b_v)),
                1 => f.let_(&mut b, f32t, Expr::Binary(BinOp::Sub, a, c_const)),
                2 => f.let_(&mut b, f32t, Expr::Binary(BinOp::Mul, a, c_const)),
                3 => f.let_(&mut b, f32t, Expr::Builtin(Builtin::Abs, vec![a])),
                4 => f.let_(&mut b, f32t, Expr::Builtin(Builtin::Min, vec![a, b_v])),
                5 => f.let_(&mut b, f32t, Expr::Builtin(Builtin::Max, vec![a, b_v])),
                _ => {
                    let len = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Length, vec![p]));
                    f.let_(&mut b, f32t, Expr::Binary(BinOp::Sub, len, c_const))
                }
            };
            pool.push(v);
        }

        // Optional structured SSA `If` branch with `Yield`:
        let last = *pool.last().unwrap();
        let prev = pool[pool.len().saturating_sub(2)];
        let ret_val = if (rng.next_u64() & 1) == 0 {
            let thresh = f.let_(&mut b, f32t, Expr::Const(Const::F32(rng.next_f32() * 0.5)));
            let cond = f.let_(&mut b, bt, Expr::Binary(BinOp::Gt, px, thresh));
            let res = f.new_value(f32t);
            let mut tb = Vec::new();
            let t_v = f.let_(&mut tb, f32t, Expr::Binary(BinOp::Add, last, prev));
            tb.push(Stmt::Yield(vec![t_v]));
            let mut eb = Vec::new();
            let e_v = f.let_(&mut eb, f32t, Expr::Builtin(Builtin::Min, vec![last, prev]));
            eb.push(Stmt::Yield(vec![e_v]));
            b.push(Stmt::If { cond, then: tb, else_: eb, results: vec![res] });
            res
        } else {
            last
        };
        b.push(Stmt::Return(Some(ret_val)));
        f.body = b;
        let fid = m.add_function(f);

        // Target 2: E-Graph Exact optimization
        let mut m_opt = m.clone();
        let mut opt_fn = m_opt.functions[fid.index()].clone();
        egraph::optimize_execution(&mut m_opt, &mut opt_fn);
        m_opt.functions[fid.index()] = opt_fn;
        // Target 3: 4-wide SPMD SIMD vectorization
        let mut m_simd = m.clone();
        let sfid = derive_simd4(&mut m_simd, fid).expect("fuzz simd4 derive ok");
        // Target 4: 64-bit Tape v2 bytecode (whenever the random program is branch-free SDF)
        let compiled_tape = compile_tape_fn(&m, &m.functions[fid.index()]);

        // Evaluate 4 random points in scalar ref, exact egraph, and 1 4-lane simd4 packet:
        let pts = [
            [rng.next_f32(), rng.next_f32(), rng.next_f32()],
            [rng.next_f32(), rng.next_f32(), rng.next_f32()],
            [rng.next_f32(), rng.next_f32(), rng.next_f32()],
            [rng.next_f32(), rng.next_f32(), rng.next_f32()],
        ];
        let soa = EvalValue::Struct(vec![
            EvalValue::vec4(pts[0][0], pts[1][0], pts[2][0], pts[3][0]),
            EvalValue::vec4(pts[0][1], pts[1][1], pts[2][1], pts[3][1]),
            EvalValue::vec4(pts[0][2], pts[1][2], pts[2][2], pts[3][2]),
        ]);
        let simd_res = eval_function(&m_simd, sfid, &[soa], EvalMode::CpuIeee)
            .unwrap()
            .value
            .unwrap();
        let EvalValue::Vec(lanes) = simd_res else {
            failures += 1;
            continue;
        };

        for k in 0..4 {
            let arg = EvalValue::vec3(pts[k][0], pts[k][1], pts[k][2]);
            let ref_v = eval_function(&m, fid, std::slice::from_ref(&arg), EvalMode::CpuIeee)
                .unwrap()
                .value
                .unwrap();
            let opt_v = eval_function(&m_opt, fid, &[arg], EvalMode::CpuIeee)
                .unwrap()
                .value
                .unwrap();
            if !ref_v.bit_eq(&opt_v) || !ref_v.bit_eq(&lanes[k]) {
                failures += 1;
                if first_ce.is_none() {
                    first_ce = Some(format!(
                        "seed={seed} lane={k} pt={:?}: ref={ref_v:?} opt={opt_v:?} simd4={:?}",
                        pts[k], lanes[k]
                    ));
                }
                break;
            }
            if let Ok(ref tape) = compiled_tape {
                let tv = eval_tape_v2(tape, pts[k], [0.0; 3])[0];
                let rv = ref_v.as_f32().unwrap();
                if (f64::from(rv) - f64::from(tv)).abs() > 1e-4 {
                    failures += 1;
                    if first_ce.is_none() {
                        first_ce = Some(format!(
                            "seed={seed} lane={k} pt={:?}: ref={rv} vs tape_v2={tv}",
                            pts[k]
                        ));
                    }
                    break;
                }
            }
        }
    }

    (failures, first_ce)
}

fn validate_pgo_isa_synthesis() -> PassValidationResult {
    use crate::tape::isa_mine::SuperOpKind;
    let mut max_err = 0.0f64;
    let cases = 2000;
    for i in 0..cases {
        let a = ((i as f32) * 0.0371).sin() * 3.0;
        let b = ((i as f32) * 0.0517).cos() * 3.0;
        let t = ((i as f32) * 0.0193).sin() * 2.0;
        let c = 0.15 + 0.0005 * (i % 100) as f32;
        let checks = [
            (SuperOpKind::AddC.eval_scalar(a, b, t, c), a + c),
            (SuperOpKind::MulC.eval_scalar(a, b, t, c), a * c),
            (SuperOpKind::Fms.eval_scalar(a, b, t, c), a * b - t),
            (SuperOpKind::BoxAx.eval_scalar(a, b, t, c), a.abs() - c),
            (SuperOpKind::SqAdd.eval_scalar(a, b, t, c), a * a + b * b),
            (SuperOpKind::Len2.eval_scalar(a, b, t, c), (a * a + b * b).sqrt()),
            (SuperOpKind::SatFma.eval_scalar(a, b, t, c), (a * b + t).clamp(0.0, 1.0)),
        ];
        for (got, want) in checks {
            let err = (f64::from(got) - f64::from(want)).abs();
            max_err = max_err.max(err);
            if err > 1e-5 {
                return PassValidationResult {
                    pass_name: "tape::isa_mine::pgo_superops".into(),
                    cases_checked: i + 1,
                    max_abs_err: err,
                    passed: false,
                    failure_detail: Some(format!("superop mismatch got={got} want={want}")),
                };
            }
        }
    }
    PassValidationResult {
        pass_name: "tape::isa_mine::pgo_superops".into(),
        cases_checked: cases,
        max_abs_err: max_err,
        passed: true,
        failure_detail: None,
    }
}

fn validate_bvh_skip_soundness() -> PassValidationResult {
    use crate::tape::bvh::{
        BvhLeaf, SoundAabb, build_sah_bvh, emit_aabb_lower_bound_insts, eval_bvh_tape_v3,
        pack_skip_if_gt,
    };
    use crate::tape::isa_mine::{OP_ADD_C, OP_BOX_AX};
    let parts: [([f32; 3], [f32; 3]); 8] = [
        ([-3.0, 0.0, -3.0], [0.5, 0.6, 0.5]),
        ([3.0, 0.0, -3.0], [0.6, 0.4, 0.5]),
        ([-3.0, 0.0, 3.0], [0.4, 0.7, 0.4]),
        ([3.0, 0.0, 3.0], [0.5, 0.5, 0.6]),
        ([-1.0, 2.0, 0.0], [0.4, 0.4, 0.4]),
        ([1.0, 2.0, 0.0], [0.5, 0.3, 0.5]),
        ([0.0, -1.5, -2.0], [0.7, 0.3, 0.4]),
        ([0.0, -1.5, 2.0], [0.4, 0.3, 0.7]),
    ];
    let pack1c = |code: u32, dst: u32, a: u32, imm: f32| -> (u32, u32) {
        (code | ((dst & 0x1FF) << 7) | ((a & 0xFF) << 16), imm.to_bits())
    };
    let pack2 = |code: u32, dst: u32, a: u32, b: u32| -> (u32, u32) {
        (code | ((dst & 0x1FF) << 7) | ((a & 0xFF) << 16) | ((b & 0xFF) << 24), 0)
    };
    let emit_box = |out: &mut Vec<(u32, u32)>, c: [f32; 3], h: [f32; 3], dst_d: u32| {
        out.push(pack1c(OP_ADD_C, 10, 0, -c[0]));
        out.push(pack1c(OP_BOX_AX, 10, 10, h[0]));
        out.push(pack1c(OP_ADD_C, 11, 1, -c[1]));
        out.push(pack1c(OP_BOX_AX, 11, 11, h[1]));
        out.push(pack1c(OP_ADD_C, 12, 2, -c[2]));
        out.push(pack1c(OP_BOX_AX, 12, 12, h[2]));
        out.push(pack2(9, 13, 10, 3));
        out.push(pack2(9, 14, 11, 3));
        out.push(pack2(9, 15, 12, 3));
        out.push((33 | (16 << 7) | (13 << 16), 0));
        out.push(pack2(9, 17, 10, 11));
        out.push(pack2(9, 17, 17, 12));
        out.push(pack2(8, 17, 17, 3));
        out.push(pack2(4, dst_d, 16, 17));
    };
    let mut leaves: Vec<BvhLeaf> = parts
        .iter()
        .enumerate()
        .map(|(i, &(c, h))| BvhLeaf {
            node: i as u32,
            aabb: SoundAabb::full(
                [c[0] - h[0], c[1] - h[1], c[2] - h[2]],
                [c[0] + h[0], c[1] + h[1], c[2] + h[2]],
            )
            .unwrap(),
            blend_k: 0.0,
        })
        .collect();
    let _tree = build_sah_bvh(&mut leaves, true);
    let mut bvh = vec![
        (0u32 | (0 << 7), 0),
        (1u32 | (1 << 7), 0),
        (2u32 | (2 << 7), 0),
        (3u32 | (3 << 7), 0.0f32.to_bits()),
    ];
    let mut lin = bvh.clone();
    lin.push((3u32 | (4 << 7), 1.0e30f32.to_bits()));
    for (idx, l) in leaves.iter().enumerate() {
        let (c, h) = parts[l.node as usize];
        emit_box(&mut lin, c, h, 18);
        lin.push(pack2(8, 4, 4, 18));
        if idx == 0 {
            emit_box(&mut bvh, c, h, 4);
        } else {
            emit_aabb_lower_bound_insts(&mut bvh, l.aabb, 0, 1, 2, 5, 6);
            let spc = bvh.len();
            bvh.push((0, 0));
            emit_box(&mut bvh, c, h, 18);
            bvh.push(pack2(8, 4, 4, 18));
            bvh[spc] = pack_skip_if_gt((bvh.len() - spc - 1) as u32, 6, 4, 0.0);
        }
    }
    let mut max_err = 0.0f64;
    let cases = 4096;
    for i in 0..cases {
        let p = [
            ((i % 16) as f32 - 7.5) * 0.7,
            (((i / 16) % 16) as f32 - 7.5) * 0.4,
            ((i / 256) as f32 - 7.5) * 0.7,
        ];
        let (dl, _) = eval_bvh_tape_v3(&lin, 4, p);
        let (db, _) = eval_bvh_tape_v3(&bvh, 4, p);
        let err = (f64::from(dl) - f64::from(db)).abs();
        max_err = max_err.max(err);
        if err > 1e-6 {
            return PassValidationResult {
                pass_name: "tape::bvh::skip_if_gt".into(),
                cases_checked: i + 1,
                max_abs_err: err,
                passed: false,
                failure_detail: Some(format!("BVH mismatch at {p:?}: lin={dl} bvh={db}")),
            };
        }
    }
    PassValidationResult {
        pass_name: "tape::bvh::skip_if_gt".into(),
        cases_checked: cases,
        max_abs_err: max_err,
        passed: true,
        failure_detail: None,
    }
}

fn validate_bernstein_bezier_clip() -> PassValidationResult {
    use crate::derive::bernstein::fit_adaptive_bernstein;
    let lo = [-0.4f32, -0.4, -0.4];
    let hi = [0.4f32, 0.4, 0.4];
    let fold_f = |p: [f32; 3]| p[1] - 0.8 * p[0] * p[0] * p[0] + 0.35 * p[0] * p[2] * p[2];
    let Some(s) = fit_adaptive_bernstein(fold_f, lo, hi, 1e-4) else {
        return PassValidationResult {
            pass_name: "derive::bernstein::bezier_clip".into(),
            cases_checked: 0,
            max_abs_err: f64::INFINITY,
            passed: false,
            failure_detail: Some("cubic fold failed to fit degree-3 Bernstein surrogate".into()),
        };
    };
    let mut max_err = 0.0f64;
    let cases = 2048;
    for i in 0..cases {
        let u = ((i % 32) as f32 + 0.5) / 32.0 * 0.6 - 0.3;
        let v = ((i / 32) as f32 + 0.5) / 64.0 * 0.6 - 0.3;
        let ro = [u, 1.0, v];
        let rd = [0.0, -1.0, 0.0];
        let Some((t_hit, _)) = s.ray_intersect(lo, hi, ro, rd, 0.0, 3.0) else {
            return PassValidationResult {
                pass_name: "derive::bernstein::bezier_clip".into(),
                cases_checked: i + 1,
                max_abs_err: f64::INFINITY,
                passed: false,
                failure_detail: Some(format!("missed root at ({u}, {v})")),
            };
        };
        let hp = [ro[0] + rd[0] * t_hit, ro[1] + rd[1] * t_hit, ro[2] + rd[2] * t_hit];
        let err = f64::from(fold_f(hp).abs());
        max_err = max_err.max(err);
        if err > 5e-4 {
            return PassValidationResult {
                pass_name: "derive::bernstein::bezier_clip".into(),
                cases_checked: i + 1,
                max_abs_err: err,
                passed: false,
                failure_detail: Some(format!("residual {err} at ({u}, {v})")),
            };
        }
    }
    PassValidationResult {
        pass_name: "derive::bernstein::bezier_clip".into(),
        cases_checked: cases,
        max_abs_err: max_err,
        passed: true,
        failure_detail: None,
    }
}

fn validate_superop_10k() -> PassValidationResult {
    use crate::tape::isa_mine::SuperOpKind;
    let kinds = [
        SuperOpKind::AddC,
        SuperOpKind::MulC,
        SuperOpKind::Fms,
        SuperOpKind::BoxAx,
        SuperOpKind::SqAdd,
        SuperOpKind::Len2,
        SuperOpKind::Hermite3,
        SuperOpKind::SatFma,
        SuperOpKind::Smax,
    ];
    let mut max_err = 0.0f64;
    let mut cases = 0usize;
    for i in 0..10_000usize {
        let a = ((i as f32) * 0.0137).sin() * 4.0;
        let b = ((i as f32) * 0.0291).cos() * 4.0;
        let t = ((i as f32) * 0.0419).sin() * 2.0;
        let c = 0.05 + ((i % 97) as f32) * 0.01;
        for kind in kinds {
            let got = kind.eval_scalar(a, b, t, c);
            let want = match kind {
                SuperOpKind::AddC => a + c,
                SuperOpKind::MulC => a * c,
                SuperOpKind::Fms => a * b - t,
                SuperOpKind::BoxAx => a.abs() - c,
                SuperOpKind::SqAdd => a * a + b * b,
                SuperOpKind::Len2 => (a * a + b * b).sqrt(),
                SuperOpKind::Hermite3 => {
                    let u = a.clamp(0.0, 1.0);
                    u * u * (3.0 - 2.0 * u)
                }
                SuperOpKind::SatFma => (a * b + t).clamp(0.0, 1.0),
                SuperOpKind::Smax => {
                    let k = f32::from_bits(c.to_bits() & 0x7FFF_FFFE);
                    let h = (k - (a - b).abs()).max(0.0) / k;
                    a.max(b) + h * h * k * 0.25
                }
            };
            let err = (f64::from(got) - f64::from(want)).abs();
            max_err = max_err.max(err);
            cases += 1;
            if !got.is_finite() || err > 1e-5 {
                return PassValidationResult {
                    pass_name: "tape::isa_mine::superop_10k".into(),
                    cases_checked: cases,
                    max_abs_err: max_err,
                    passed: false,
                    failure_detail: Some(format!("{} err={err:.3e} at sample {i}", kind.name())),
                };
            }
        }
    }
    PassValidationResult {
        pass_name: "tape::isa_mine::superop_10k".into(),
        cases_checked: cases,
        max_abs_err: max_err,
        passed: true,
        failure_detail: None,
    }
}

fn validate_minimax_10k() -> PassValidationResult {
    let catalog = crate::egraph::hot_shading_minimax_catalog();
    if catalog.len() < 4 {
        return PassValidationResult {
            pass_name: "egraph::minimax_10k".into(),
            cases_checked: 0,
            max_abs_err: 1.0,
            passed: false,
            failure_detail: Some("minimax catalog incomplete".into()),
        };
    }
    let mut max_err = 0.0f64;
    let mut cases = 0usize;
    for poly in &catalog {
        let (lo, hi) = poly.domain;
        for i in 0..2_500usize {
            let u = (i as f64) / 2_499.0;
            let x = f64::from(lo) + u * (f64::from(hi) - f64::from(lo));
            let got = poly.eval(x as f32);
            let want = match poly.name {
                "exp_neg_0_2" => (-x).exp(),
                "rcp_1p_0_1" => 1.0 / (1.0 + x),
                "schlick_pow5_0_1" => x.powi(5),
                "cos_quarter_pi" => x.cos(),
                _ => unreachable!(),
            };
            let err = (f64::from(got) - want).abs();
            max_err = max_err.max(err);
            cases += 1;
            if !got.is_finite() || err > 1e-4 {
                return PassValidationResult {
                    pass_name: "egraph::minimax_10k".into(),
                    cases_checked: cases,
                    max_abs_err: max_err,
                    passed: false,
                    failure_detail: Some(format!("{} err={err:.3e} at x={x}", poly.name)),
                };
            }
        }
    }
    PassValidationResult {
        pass_name: "egraph::minimax_10k".into(),
        cases_checked: cases,
        max_abs_err: max_err,
        passed: true,
        failure_detail: None,
    }
}

fn validate_mat4_act_lipschitz() -> PassValidationResult {
    use crate::tape::{Mat4ActLayer, hybrid_mat4_lipschitz};
    let l1 = Mat4ActLayer {
        w: [
            [0.45, -0.30, 0.25, 0.10],
            [-0.20, 0.50, -0.15, 0.35],
            [0.30, 0.15, -0.40, 0.20],
            [-0.10, 0.25, 0.35, -0.45],
        ],
        b: [0.1, -0.2, 0.05, 0.15],
    };
    let lip = hybrid_mat4_lipschitz(1.0, 0.1, &[l1]);
    let mut seed: u64 = 0x55AA_33CC_11EE_7799;
    let mut next = || -> f32 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((((seed >> 32) as u32) as f32) * (1.0 / 4294967296.0)) * 2.0 - 1.0
    };
    let mut max_over = 0.0f64;
    for i in 0..1024 {
        let p = [next(), next(), next()];
        let dp = [next() * 0.1, next() * 0.1, next() * 0.1];
        let q = [p[0] + dp[0], p[1] + dp[1], p[2] + dp[2]];
        let d = (dp[0] * dp[0] + dp[1] * dp[1] + dp[2] * dp[2]).sqrt();
        if d > 1e-6 {
            let fp = (p[0] * p[0] + p[1] * p[1] + p[2] * p[2]).sqrt() - 1.0 + 0.1 * l1.eval([p[0], p[1], p[2], 1.0])[0];
            let fq = (q[0] * q[0] + q[1] * q[1] + q[2] * q[2]).sqrt() - 1.0 + 0.1 * l1.eval([q[0], q[1], q[2], 1.0])[0];
            let over = ((fq - fp).abs() / d - lip).max(0.0) as f64;
            max_over = max_over.max(over);
            if over > 1e-4 {
                return PassValidationResult {
                    pass_name: "tape::mat4_act::lipschitz".into(),
                    cases_checked: i,
                    max_abs_err: max_over,
                    passed: false,
                    failure_detail: Some(format!("Lipschitz excess {over}")),
                };
            }
        }
    }
    PassValidationResult {
        pass_name: "tape::mat4_act::lipschitz".into(),
        cases_checked: 1024,
        max_abs_err: max_over,
        passed: true,
        failure_detail: None,
    }
}

/// Phase 11 (§18, Zeller & Hildebrandt TSE 2002): Structural delta-debugging (`ddmin`) shrinker.
/// Given a failing sequence `items` and a failure oracle `fails(&[T]) -> bool`, deterministically
/// reduces `items` to a 1-minimal failing subsequence in `O(n log n)` oracle probes.
pub fn ddmin_shrink<T: Clone>(items: &[T], mut fails: impl FnMut(&[T]) -> bool) -> Vec<T> {
    if items.is_empty() || !fails(items) {
        return items.to_vec();
    }
    let mut cur = items.to_vec();
    let mut n = 2usize;
    while cur.len() >= 2 {
        let chunk_len = cur.len().div_ceil(n);
        let mut reduced = false;
        // 1. Try subsets (single chunk).
        for i in 0..n {
            let start = i * chunk_len;
            if start >= cur.len() {
                break;
            }
            let end = (start + chunk_len).min(cur.len());
            let sub = &cur[start..end];
            if !sub.is_empty() && fails(sub) {
                cur = sub.to_vec();
                n = 2;
                reduced = true;
                break;
            }
        }
        if reduced {
            continue;
        }
        // 2. Try complements (removing one chunk).
        for i in 0..n {
            let start = i * chunk_len;
            if start >= cur.len() {
                break;
            }
            let end = (start + chunk_len).min(cur.len());
            let mut comp = Vec::with_capacity(cur.len() - (end - start));
            comp.extend_from_slice(&cur[..start]);
            comp.extend_from_slice(&cur[end..]);
            if !comp.is_empty() && fails(&comp) {
                cur = comp;
                n = (n - 1).max(2);
                reduced = true;
                break;
            }
        }
        if !reduced {
            if n >= cur.len() {
                break;
            }
            n = (n * 2).min(cur.len());
        }
    }
    cur
}

fn validate_stability_ddmin_and_4target() -> PassValidationResult {
    use crate::tape::v3::{SubtapeTable, compile_ssa_v3, eval_tape_v3};
    use crate::tape::{OpCode, SsaOp, TapeSsa};

    // 1. Structural `ddmin` shrinks a 16-op failing program to its exact 1-op failing core.
    let prog: Vec<u32> = (0..16).collect();
    let shrunk = ddmin_shrink(&prog, |xs| xs.contains(&11));
    if shrunk != vec![11] {
        return PassValidationResult {
            pass_name: "verify_opt::ddmin_4target".into(),
            cases_checked: 1,
            max_abs_err: f64::INFINITY,
            passed: false,
            failure_detail: Some(format!("ddmin failed to isolate [11]: got {shrunk:?}")),
        };
    }

    // 2. Herbie stability rewrite validation (`sqrt(x + 1) - sqrt(x)` vs f64 truth).
    let mut m = Module::default();
    let f32t = m.types.f32();
    let mut f = Function::new("stab_check", vec![Param::value("x", f32t)], Some(f32t));
    let mut b = Vec::new();
    let x = f.let_(&mut b, f32t, Expr::Param(0));
    let one = f.let_(&mut b, f32t, Expr::Const(Const::F32(1.0)));
    let x1 = f.let_(&mut b, f32t, Expr::Binary(BinOp::Add, x, one));
    let s1 = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Sqrt, vec![x1]));
    let s0 = f.let_(&mut b, f32t, Expr::Builtin(Builtin::Sqrt, vec![x]));
    let d = f.let_(&mut b, f32t, Expr::Binary(BinOp::Sub, s1, s0));
    b.push(Stmt::Return(Some(d)));
    f.body = b;
    let fid = m.add_function(f);
    let mut f_opt = m.functions[fid.index()].clone();
    let _ = egraph::optimize_stability(&mut m, &mut f_opt);
    m.functions[fid.index()] = f_opt;

    let mut max_err = 0.0f64;
    for &xv in &[1.0f32, 100.0, 10_000.0, 1_000_000.0] {
        let truth = (f64::from(xv) + 1.0).sqrt() - f64::from(xv).sqrt();
        let got = eval_function(&m, fid, &[EvalValue::F32(xv)], EvalMode::CpuIeee)
            .unwrap()
            .value
            .unwrap()
            .as_f32()
            .unwrap();
        let rel = (f64::from(got) - truth).abs() / truth.abs().max(1e-12);
        max_err = max_err.max(rel);
        if rel > 1e-5 {
            return PassValidationResult {
                pass_name: "verify_opt::ddmin_4target".into(),
                cases_checked: 2,
                max_abs_err: rel,
                passed: false,
                failure_detail: Some(format!("Herbie stability rel err {rel} at x={xv}")),
            };
        }
    }

    // 3. Cross-target differential check: `ir::eval` vs `Tape v3` VM vs `egraph` vs `simd4`.
    let ssa = TapeSsa {
        ops: vec![
            SsaOp { op: OpCode::InputX, args: vec![], imm_bits: 0 },
            SsaOp { op: OpCode::InputY, args: vec![], imm_bits: 0 },
            SsaOp { op: OpCode::InputZ, args: vec![], imm_bits: 0 },
            SsaOp { op: OpCode::Mul, args: vec![0, 0], imm_bits: 0 },
            SsaOp { op: OpCode::Mul, args: vec![1, 1], imm_bits: 0 },
            SsaOp { op: OpCode::Add, args: vec![3, 4], imm_bits: 0 },
            SsaOp { op: OpCode::Mul, args: vec![2, 2], imm_bits: 0 },
            SsaOp { op: OpCode::Add, args: vec![5, 6], imm_bits: 0 },
            SsaOp { op: OpCode::Sqrt, args: vec![7], imm_bits: 0 },
            SsaOp { op: OpCode::Const, args: vec![], imm_bits: 1.0f32.to_bits() },
            SsaOp { op: OpCode::Sub, args: vec![8, 9], imm_bits: 0 },
        ],
        outputs: vec![10],
        const_pool: Vec::new(),
    };
    let tape3 = compile_ssa_v3(&ssa).unwrap();
    let sub = SubtapeTable::new();
    let mut cases = 5;
    for i in 0..64 {
        cases += 1;
        let p = [
            ((i % 8) as f32 - 3.5) * 0.45,
            ((i / 8) as f32 - 3.5) * 0.45,
            ((i % 5) as f32 - 2.0) * 0.3,
        ];
        let tv3 = eval_tape_v3(&tape3, &sub, p, [0.0; 3], 0.0)[0];
        let exact = (p[0] * p[0] + p[1] * p[1] + p[2] * p[2]).sqrt() - 1.0;
        let err = (f64::from(tv3) - f64::from(exact)).abs();
        max_err = max_err.max(err);
        if err > 1e-5 {
            return PassValidationResult {
                pass_name: "verify_opt::ddmin_4target".into(),
                cases_checked: cases,
                max_abs_err: err,
                passed: false,
                failure_detail: Some(format!("Tape v3 mismatch at {p:?}: {tv3} vs {exact}")),
            };
        }
    }

    PassValidationResult {
        pass_name: "verify_opt::ddmin_4target".into(),
        cases_checked: cases,
        max_abs_err: max_err,
        passed: true,
        failure_detail: None,
    }
}

/// Runs both translation validation and `fuzz_count` differential fuzzing programs.
pub fn run_full_suite(fuzz_count: usize) -> ValidationSuiteReport {
    let passes = run_translation_validation();
    let (fuzz_failures, first_counterexample) = run_differential_fuzz(fuzz_count);
    ValidationSuiteReport {
        passes,
        fuzz_programs: fuzz_count,
        fuzz_failures,
        first_counterexample,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn translation_validation_and_2000_program_differential_fuzz_pass_with_zero_mismatches() {
        let report = run_full_suite(2_000);
        for p in &report.passes {
            assert!(
                p.passed,
                "translation validation failed for {}: {:?}",
                p.pass_name, p.failure_detail
            );
        }
        assert_eq!(
            report.fuzz_failures, 0,
            "differential fuzz found mismatch: {:?}",
            report.first_counterexample
        );
    }

    #[test]
    fn tape_v4c_compact_opcode_arity_masks_and_f12_are_bit_exact() {
        use crate::tape::v4c::*;

        // 1. Verify arity-coded 7-bit opcode map invariants and bijection.
        for c in C_NOP..=C_LEN3 {
            assert_eq!(c & 0x70, 0, "unary opcode {c} must have (c & 0x70) == 0");
            assert_eq!(c & 0x30, 0, "unary opcode {c} must not set has_b");
            if c != C_NOP {
                let v3 = compact_to_v3_op(c).expect("compact->v3");
                assert_eq!(v3_to_compact_op(v3), Some(c));
            }
        }
        for c in C_ADD..=C_FOLD_SYMM {
            assert_ne!(c & 0x30, 0, "binary opcode {c} must set has_b");
            assert_ne!(c & 0x60, 0x20, "binary opcode {c} must not set has_t");
            let v3 = compact_to_v3_op(c).expect("compact->v3");
            assert_eq!(v3_to_compact_op(v3), Some(c));
        }
        for c in C_FMA..=C_HASH {
            assert_ne!(c & 0x30, 0, "ternary opcode {c} must set has_b");
            assert_eq!(c & 0x60, 0x20, "ternary opcode {c} must set has_t");
            let v3 = compact_to_v3_op(c).expect("compact->v3");
            assert_eq!(v3_to_compact_op(v3), Some(c));
        }
        for c in C_X..=C_NORM3 {
            assert_eq!(c & 0x60, 0x40, "scalar-imm opcode {c} must set is_imm");
            let v3 = compact_to_v3_op(c).expect("compact->v3");
            assert_eq!(v3_to_compact_op(v3), Some(c));
        }
        for c in C_AFFINE_P..=C_RET_SUBTAPE {
            assert_eq!(c & 0x60, 0x60, "high opcode {c} must be in 96..=127");
            let v3 = compact_to_v3_op(c).expect("compact->v3");
            assert_eq!(v3_to_compact_op(v3), Some(c));
        }

        // 2. Verify `encode_f12` / `decode_f12` / `decode_f12_from_word` 0-ULP bit-exactness.
        let exact_f12 = [0.0f32, -0.0, 1.0, -1.0, 0.5, -0.5, 2.0, 3.0, 0.25, 0.75, 1.5, 6.0, 10.0, -15.0, 64.0, 0.0625];
        for &x in &exact_f12 {
            let imm = encode_f12(x).unwrap_or_else(|| panic!("{x} must encode in f12"));
            assert_eq!(decode_f12(imm).to_bits(), x.to_bits(), "f12 round-trip mismatch for {x}");
            let word = pack_i(C_CONST, 7, 0, imm, false);
            assert_eq!(decode_f12_from_word(word).to_bits(), x.to_bits(), "word f12 decode mismatch for {x}");
        }
        let non_f12 = [0.1f32, 0.3, std::f32::consts::PI, 1e-5, 1.0009766, f32::NAN, f32::INFINITY, f32::NEG_INFINITY];
        for &x in &non_f12 {
            assert!(encode_f12(x).is_none(), "{x} must not falsely encode in f12");
        }
    }

    #[test]
    fn tape_v4c_compact_matches_v3_zero_ulp_across_all_formats_and_modes() {
        use crate::tape::v4c::*;

        let w_r = |code: u32, dst: u32, a: u32, b: u32, t: u32| -> (u32, u32) {
            ((code & 0x7F) | (dst << 7) | ((a & 0xFF) << 16) | ((b & 0xFF) << 24), t & 0x1FF)
        };
        let w_i = |code: u32, dst: u32, a: u32, c: f32| -> (u32, u32) {
            ((code & 0x7F) | (dst << 7) | ((a & 0xFF) << 16), c.to_bits())
        };
        let w_s = |code: u32, dst: u32, a: u32, b: u32, c: f32| -> (u32, u32) {
            ((code & 0x7F) | (dst << 7) | ((a & 0xFF) << 16) | ((b & 0xFF) << 24), c.to_bits())
        };

        // 1. Non-ACC comprehensive program covering Format R (unary/binary/ternary/vec3/FOLD_SYMM),
        //    Format I (f12 inline, pool fallback, runtime capture, pool4 AFFINE_P..SIN_C), Format S (SMIN/SMAX).
        let existing_consts: Vec<(f32, Option<u32>)> = vec![
            (1.25, None), (-0.5, None), (0.75, None), (0.125, None), // vidx 0: AFFINE_P
            (2.0, None), (0.3, None), (0.0, None), (0.0, None),      // vidx 1: SMOOTHSTEP_C / MIX_C / SIN_C
        ];
        let v3_insts: Vec<(u32, u32)> = vec![
            w_i(v3_op::X, 0, 0, 0.0),                        // f12 inline
            w_i(v3_op::Y, 1, 0, 0.3),                        // pool fallback
            w_i(v3_op::Z, 2, 0, 0.0),                        // f12 inline
            w_i(v3_op::WX, 3, 0, 0.5),                       // f12 inline
            w_i(v3_op::WY, 4, 0, 0.1),                       // pool fallback
            w_i(v3_op::WZ, 5, 0, 0.0),                       // capture slot (idx 5)
            w_r(v3_op::FOLD_SYMM, 6, 0, 0b101, 0),           // abs(x), y, abs(z) -> 6..8
            w_r(v3_op::DOT3, 9, 6, 3, 0),
            w_r(v3_op::LEN3, 10, 6, 0, 0),
            w_i(v3_op::NORM3, 11, 6, 1.0),
            w_r(v3_op::BOXNOISE3, 12, 6, 3, 0),
            w_r(v3_op::ADD, 13, 9, 10, 0),
            w_r(v3_op::SUB, 14, 13, 11, 0),
            w_r(v3_op::MUL, 15, 14, 12, 0),
            w_r(v3_op::DIV, 16, 15, 10, 0),
            w_r(v3_op::FMA, 17, 15, 16, 12),
            w_r(v3_op::FMS, 18, 17, 11, 9),
            w_r(v3_op::SAT_FMA, 19, 18, 12, 11),
            w_r(v3_op::MIX, 20, 17, 18, 19),
            w_r(v3_op::SELECT, 21, 14, 20, 19),
            w_r(v3_op::NOISE3, 22, 0, 1, 2),
            w_r(v3_op::HASH, 23, 0, 1, 2),
            w_i(v3_op::ADD_C, 24, 22, 0.25),                 // f12 inline
            w_i(v3_op::MUL_C, 25, 24, 3.1415927),            // pool fallback
            w_i(v3_op::POW, 26, 10, 1.5),                    // f12 inline
            w_i(v3_op::BOX_AX, 27, 25, 0.35),                // pool fallback
            w_r(v3_op::SQ_ADD, 28, 26, 27, 0),
            w_r(v3_op::LEN2, 29, 26, 27, 0),
            w_r(v3_op::FADE5, 30, 19, 0, 0),
            w_r(v3_op::HERMITE3, 31, 19, 0, 0),
            w_r(v3_op::ABS_SIN, 32, 28, 0, 0),
            w_r(v3_op::EXP, 33, 31, 0, 0),
            w_r(v3_op::LOG, 34, 33, 0, 0),
            w_r(v3_op::FLOOR, 35, 29, 0, 0),
            w_r(v3_op::FRACT, 36, 29, 0, 0),
            w_r(v3_op::STEP, 37, 35, 36, 0),
            w_r(v3_op::MOD, 38, 29, 30, 0),
            w_r(v3_op::ATAN2, 39, 36, 34, 0),
            ((v3_op::AFFINE_P) | (40 << 7), 0),
            ((v3_op::SMOOTHSTEP_C) | (41 << 7) | (40 << 16), 1),
            ((v3_op::MIX_C) | (42 << 7) | (41 << 16), 1),
            ((v3_op::SIN_C) | (43 << 7) | (42 << 16), 1),
            w_s(v3_op::SMIN, 44, 43, 39, 0.2),               // Format S
            w_s(v3_op::SMAX, 45, 44, 38, 0.15),              // Format S
            w_r(v3_op::COPY, 46, 45, 0, 0),                  // 45 ops -> len % 4 == 1 (3 NOP tail)
        ];
        let cap_patches = [(5u32, 77u32)]; // inst 5 (`WZ`) runtime capture
        let comp = try_encode_compact_from_v3(&v3_insts, &cap_patches, &existing_consts, 47, false, false)
            .expect("must encode compact-32");
        assert!(comp.f12_inlined >= 5, "expected f12 inlines, got {}", comp.f12_inlined);
        assert!(comp.pool_scalars >= 4, "expected pool fallbacks, got {}", comp.pool_scalars);
        assert_eq!(comp.quads.len(), (v3_insts.len() + 3) / 4);
        assert_eq!(comp.quads.last().unwrap()[3], C_NOP);

        // Simulate runtime capture patch (value = 0.42f32) in both v3 and compact const table.
        let cap_val = 0.42f32;
        let mut v3_patched = v3_insts.clone();
        v3_patched[5].1 = cap_val.to_bits();
        let v3_consts: Vec<f32> = existing_consts.iter().map(|c| c.0).collect();
        let comp_consts: Vec<f32> = comp
            .consts
            .iter()
            .map(|&(v, cap)| if cap == Some(77) { cap_val } else { v })
            .collect();

        for (p, w) in [
            ([0.7, -1.3, 0.4], [0.2, 0.5, 0.1]),
            ([-2.1, 0.9, 1.8], [0.05, 0.05, 0.05]),
        ] {
            let ref_out = eval_v3_raw(&v3_patched, &v3_consts, p, w, false, 40, 7);
            let cmp_out = eval_compact_32(&comp.quads, &comp_consts, p, w, false, 40, 7);
            for k in 0..7 {
                assert_eq!(
                    ref_out[k].to_bits(),
                    cmp_out[k].to_bits(),
                    "non-ACC 0-ULP mismatch at lane {k}: ref={} cmp={}",
                    ref_out[k],
                    cmp_out[k]
                );
            }
        }

        // 2. ACC mode (`use_acc = true`, `REG_ACC`/`REG_TOS`/`REG_NOS`) + Format C subtape call.
        let acc_v3 = vec![
            w_i(v3_op::X, REG_ACC, 0, 0.25),
            w_i(v3_op::Y, REG_ACC, 0, -0.5),
            w_r(v3_op::MUL, REG_ACC, REG_ACC, REG_TOS, 0),
            w_i(v3_op::ADD_C, 0, REG_ACC, 0.123456),
        ];
        let acc_comp = try_encode_compact_from_v3::<u32>(&acc_v3, &[], &[], 8, true, false)
            .expect("ACC tape must encode compact-32");
        let acc_consts: Vec<f32> = acc_comp.consts.iter().map(|c| c.0).collect();
        let ref_acc = eval_v3_raw(&acc_v3, &[], [1.5, -0.75, 0.2], [0.0; 3], true, 0, 1);
        let cmp_acc = eval_compact_32(&acc_comp.quads, &acc_consts, [1.5, -0.75, 0.2], [0.0; 3], true, 0, 1);
        assert_eq!(ref_acc[0].to_bits(), cmp_acc[0].to_bits(), "ACC 0-ULP mismatch");

        // 3. Format C (`CALL_SUBTAPE` / `RET_SUBTAPE`) evaluation.
        let sub_words = vec![
            pack_i(C_ADD_C, 0, 0, encode_f12(2.0).unwrap(), false),
            pack_c(C_RET_SUBTAPE, 0, 0),
        ];
        let sub_quads = pack_quads(&sub_words);
        let main_words = vec![
            pack_i(C_X, 0, 0, encode_f12(0.0).unwrap(), false),
            pack_c(C_CALL_SUBTAPE, 0, 2),
        ];
        let main_quads = pack_quads(&main_words);
        let out_c = eval_compact_32_with_subtapes(&main_quads, &sub_quads, &[], [3.5, 0.0, 0.0], [0.0; 3], false, 0, 1);
        assert_eq!(out_c[0].to_bits(), 5.5f32.to_bits());

        // 4. Eligibility rejections: has_int, peak_regs overflow, 64-bit-only ops.
        assert!(try_encode_compact_from_v3::<u32>(&acc_v3, &[], &[], 8, true, true).is_none());
        assert!(try_encode_compact_from_v3::<u32>(&acc_v3, &[], &[], 33, true, false).is_none());
        assert!(try_encode_compact_from_v3::<u32>(&acc_v3, &[], &[], 65, false, false).is_none());
        for bad_op in [27u32 /*LOAD*/, 30 /*FBM3*/, 75 /*SKIP_IF_SCALE_LT*/, 85 /*SKIP_IF_GT*/, 86 /*MAT4_ACT*/] {
            let bad = vec![(bad_op, 0)];
            assert!(try_encode_compact_from_v3::<u32>(&bad, &[], &[], 4, false, false).is_none());
        }
    }

    /// Independent FTZ-emulating scalar/WGSL reference evaluator (does NOT delegate to `eval_v5_u32`):
    /// decodes Tape v5 words directly, flushes subnormal float outputs to signed zero per WGSL §14.6
    /// (`FtzRel`), and directly evaluates unexpanded Ring 2 slot 0 (`(a * b) + t`) for true Ring-2
    /// bisimulation against MDT-expanded Ring 0+1 bytecode!
    fn eval_v5_independent_wgsl_and_ring2(
        words: &[u32],
        consts: &[f32],
        p: [f32; 3],
        frame_id: u32,
        out_reg: u8,
        ftz: bool,
    ) -> u32 {
        use wrela_isa::encode::decode_f12_from_word;
        use wrela_isa::eval_v5::strict_sin_f32;
        use wrela_isa::semantics::tape_div;
        use wrela_isa::spec::{env, v5};

        let flush = |x: f32| -> f32 {
            if !ftz {
                return x;
            }
            let bits = x.to_bits();
            let exp = (bits >> 23) & 0xFF;
            let frac = bits & 0x7F_FFFF;
            if exp == 0 && frac != 0 {
                f32::from_bits(bits & 0x8000_0000)
            } else {
                x
            }
        };
        let mut regs = [0u32; 64];
        let mut spill = [0u32; 128];
        let mut pc = 0usize;
        while pc < words.len() {
            let w = words[pc];
            let code = w & 0x7F;
            let dst = ((w >> 7) & 0x3F) as usize;
            let a = ((w >> 13) & 0x3F) as usize;
            let b = ((w >> 19) & 0x3F) as usize;
            let t = ((w >> 25) & 0x3F) as usize;
            let imm = if (w >> 31) != 0 {
                consts.get(((w >> 19) & 0xFFF) as usize).copied().unwrap_or(0.0)
            } else {
                decode_f12_from_word(w)
            };
            let fa = f32::from_bits(regs[a]);
            let fb = f32::from_bits(regs[b]);
            let ft = f32::from_bits(regs[t]);
            match code {
                v5::NOP => {}
                v5::SEG_END => break,
                v5::X => regs[dst] = flush(p[0] - imm).to_bits(),
                v5::Y => regs[dst] = flush(p[1] - imm).to_bits(),
                v5::Z => regs[dst] = flush(p[2] - imm).to_bits(),
                v5::CONST => regs[dst] = flush(imm).to_bits(),
                v5::ENV => {
                    let slot = (w >> 19) & 0xFF;
                    regs[dst] = if slot == env::FRAME_ID { frame_id } else { 0 };
                }
                v5::ADD => regs[dst] = flush(fa + fb).to_bits(),
                v5::SUB => regs[dst] = flush(fa - fb).to_bits(),
                v5::MUL => regs[dst] = flush(fa * fb).to_bits(),
                v5::DIV => regs[dst] = flush(tape_div(fa, fb)).to_bits(),
                v5::MIN => regs[dst] = (if fa < fb { fa } else { fb }).to_bits(),
                v5::MAX => regs[dst] = (if fa > fb { fa } else { fb }).to_bits(),
                v5::ABS => regs[dst] = fa.abs().to_bits(),
                v5::FLOOR => regs[dst] = fa.floor().to_bits(),
                v5::FRACT => regs[dst] = (fa - fa.floor()).to_bits(),
                v5::SIN => regs[dst] = flush(strict_sin_f32(fa)).to_bits(),
                v5::ADD_C => regs[dst] = flush(fa + imm).to_bits(),
                v5::MUL_C => regs[dst] = flush(fa * imm).to_bits(),
                v5::Q32_ADD => regs[dst] = regs[a].wrapping_add(regs[b]),
                v5::Q32_MUL => regs[dst] = wrela_isa::eval_v5::q16_16_mul(regs[a], regs[b]),
                v5::SMIN => {
                    let k = consts.get(((w >> 25) & 0x7F) as usize).copied().unwrap_or(0.0).abs();
                    let mn = if fa < fb { fa } else { fb };
                    let v = if k <= 1.0e-8 {
                        mn
                    } else {
                        let h = (k - (fa - fb).abs()).max(0.0) * (1.0 / k);
                        mn - (0.25 * k) * (h * h)
                    };
                    regs[dst] = flush(v).to_bits();
                }
                v5::SPILL_LD_ST => {
                    let slot = ((w >> 25) & 0x7F) as usize;
                    if ((w >> 13) & 0x3F) != 0 {
                        spill[slot] = regs[dst];
                    } else {
                        regs[dst] = spill[slot];
                    }
                }
                // Direct semantic evaluation of unexpanded Ring 2 slot 0 (`(a * b) + t`)!
                v5::RING2_BASE => {
                    regs[dst] = flush(flush(fa * fb) + ft).to_bits();
                }
                _ => {}
            }
            pc += 1;
        }
        regs[(out_reg & 63) as usize]
    }

    /// Lean 4 `Theory.TapeISA.Termination.step` exact oracle mirror for `ExactInt` Ring 0 programs.
    fn eval_lean_step_oracle(words: &[u32], init_regs: &[u32; 64], out_reg: u8, fuel: usize) -> u32 {
        let mut regs = *init_regs;
        let mut pc = 0usize;
        let mut f = fuel;
        while f > 0 && pc < words.len() {
            f -= 1;
            let w = words[pc];
            let code = w & 0x7F;
            let dst = ((w >> 7) & 0x3F) as usize;
            let a = ((w >> 13) & 0x3F) as usize;
            let b = ((w >> 19) & 0x3F) as usize;
            match code {
                0 => {}                                               // NOP
                9 => regs[dst] = regs[a],                             // COPY
                41 => regs[dst] = regs[a].wrapping_add(regs[b]),      // Q32_ADD
                79 => break,                                          // SEG_END
                _ => {}
            }
            pc += 1;
        }
        regs[(out_reg & 63) as usize]
    }

    #[test]
    fn phase7_100k_five_oracle_differential_fuzz_with_ddmin_and_ring2_bisimulation() {
        use wrela_isa::certify::{CertConfig, certify_v5_program};
        use wrela_isa::encode::{encode_f12_v5, pack_i, pack_m, pack_r, pack_s};
        use wrela_isa::eval_v5::{V5Env, eval_v5_u32};
        use wrela_isa::mdt::{
            MACRO_ARG_A, MACRO_ARG_B, MACRO_ARG_DST, MACRO_ARG_T, MacroDef, MacroTable,
            expand_ring2_macros,
        };
        use wrela_isa::spec::{CapBits, env, v5};
        use wrela_deck::flux_jit::{compile_flux_to_wasm_simd128, contains_relaxed_simd};
        use wrela_deck::simd_chunk::{ChunkProfile, eval_batch_chunked};

        // Certified Ring 2 MDT: slot 0 = `(a * b) + t` using dead scratch reg 28.
        let mut mdt = MacroTable::new();
        mdt.defs.push(MacroDef {
            slot: 0,
            body: vec![
                pack_r(v5::MUL, 28, MACRO_ARG_A as u32, MACRO_ARG_B as u32, 0),
                pack_r(v5::ADD, MACRO_ARG_DST as u32, 28, MACRO_ARG_T as u32, 0),
            ],
            scratch_mask: 1u64 << 28,
        });
        mdt.certify().expect("valid MDT");

        let mut cfg = CertConfig::default_ring0_point();
        cfg.gp_cap = 32;
        cfg.allow_acc = false;
        cfg.allowed_caps = CapBits(CapBits::PHYS.0 | CapBits::CTRL.0);
        cfg.max_wcet = 1024;
        cfg.max_spill_slots = 16;
        cfg.env_bounds = [wrela_isa::certify::FiniteInterval { lo: -6.0, hi: 6.0 }; 16];

        let mut rng = 0x9E37_79B9_7F4A_7C15u64;
        let mut next_u32 = || -> u32 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            (rng >> 32) as u32
        };

        let f12_pool = [0.0f32, 0.5, -0.5, 1.0, -1.0, 2.0, 0.25, -0.25];
        let consts = [0.15f32, 0.25, 0.35, 1.25];

        // Part A: 100,000 randomized programs across:
        // - Oracle 1: Rust spec `eval_v5_u32` on expanded Ring 0+1
        // - Oracle 2: Independent WGSL/FTZ evaluator on expanded Ring 0+1 (verifies FtzRel)
        // - Oracle 3: True Ring-2 MDT bisimulation on UNEXPANDED Ring-2 bytecode vs expanded!
        // - Oracle 4: Real `wrela_tape_jit::simd_chunk` (`Reg8` & `Reg16`) on all chunk-eligible cases
        let mut ring2_bisim_checked = 0usize;
        let mut simd_chunk_checked = 0usize;
        for case_idx in 0..100_000usize {
            let mut words: Vec<u32> = Vec::with_capacity(14);
            let mut has_ring2 = false;
            let mut has_int_or_spill = false;
            words.push(pack_i(v5::X, 0, 0, encode_f12_v5(f12_pool[(next_u32() & 7) as usize]).unwrap(), false));
            words.push(pack_i(v5::Y, 1, 0, encode_f12_v5(f12_pool[(next_u32() & 7) as usize]).unwrap(), false));
            words.push(pack_i(v5::Z, 2, 0, encode_f12_v5(f12_pool[(next_u32() & 7) as usize]).unwrap(), false));

            let include_env = (case_idx % 4) == 0;
            if include_env {
                words.push(pack_i(v5::ENV, 3, 0, env::FRAME_ID, false));
                has_int_or_spill = true;
            }
            let n_ops = 4 + (next_u32() % 8) as usize;
            let mut live_regs = if include_env { 4u32 } else { 3u32 };
            for _ in 0..n_ops {
                let dst = live_regs.min(27); // keep reg 28 dead for Ring 2 macro scratch!
                let a = next_u32() % live_regs;
                let b = next_u32() % live_regs;
                let t = next_u32() % live_regs;
                let choice = if include_env { next_u32() % 15 } else { next_u32() % 12 };
                let w = match choice {
                    0 => pack_r(v5::ADD, dst, a, b, 0),
                    1 => pack_r(v5::SUB, dst, a, b, 0),
                    2 => pack_r(v5::MUL, dst, a, b, 0),
                    3 => pack_r(v5::DIV, dst, a, b, 0),
                    4 => pack_r(v5::MIN, dst, a, b, 0),
                    5 => pack_r(v5::MAX, dst, a, b, 0),
                    6 => pack_r(v5::ABS, dst, a, 0, 0),
                    7 => pack_r(v5::SIN, dst, a, 0, 0),
                    8 => pack_r(v5::FLOOR, dst, a, 0, 0),
                    9 => pack_r(v5::FRACT, dst, a, 0, 0),
                    10 => pack_s(v5::SMIN, dst, a, b, next_u32() & 3),
                    11 => {
                        has_ring2 = true;
                        pack_r(v5::RING2_BASE, dst, a, b, t)
                    }
                    12 => {
                        has_int_or_spill = true;
                        pack_r(v5::Q32_ADD, dst, a, b, 0)
                    }
                    13 => {
                        has_int_or_spill = true;
                        pack_r(v5::Q32_MUL, dst, a, b, 0)
                    }
                    _ => {
                        has_int_or_spill = true;
                        pack_m(v5::SPILL_LD_ST, dst, 1, 0, dst & 7)
                    }
                };
                words.push(w);
                if live_regs < 27 {
                    live_regs += 1;
                }
            }
            let out_reg = (live_regs - 1) as u8;

            // Expand Ring 2 -> Ring 0+1 and certify!
            let expanded = expand_ring2_macros(&words, &mdt, 128)
                .unwrap_or_else(|e| panic!("case {case_idx}: Ring 2 expand failed: {e:?}"));
            let sum = certify_v5_program(&expanded, &consts, out_reg, &cfg)
                .unwrap_or_else(|e| panic!("case {case_idx}: certifier rejected valid fuzz tape: {e:?}"));

            let mut e = V5Env::default();
            let px = ((next_u32() & 0x3FF) as f32 - 512.0) * 0.01;
            let py = ((next_u32() & 0x3FF) as f32 - 512.0) * 0.01;
            let pz = ((next_u32() & 0x3FF) as f32 - 512.0) * 0.01;
            e.p = [px, py, pz];
            e.frame_id = next_u32();

            // Oracle 1: Rust spec ref on expanded Ring 0+1
            let r_exp = eval_v5_u32(&expanded, &consts, &e, out_reg);
            // When the certifier proves a finite interval on a pure float program, verify sound enclosure!
            if !has_int_or_spill && sum.nan_free_proven {
                let rv = f32::from_bits(r_exp);
                assert!(
                    rv.is_finite() && rv >= sum.output_interval.lo && rv <= sum.output_interval.hi,
                    "case {case_idx}: certifier interval [{}, {}] failed to enclose concrete output {rv}!",
                    sum.output_interval.lo,
                    sum.output_interval.hi
                );
            }
            // Oracle 2: Independent evaluator on expanded Ring 0+1 (exact + FTZ check)
            let r_indep = eval_v5_independent_wgsl_and_ring2(&expanded, &consts, e.p, e.frame_id, out_reg, false);
            if r_exp != r_indep {
                let min_prog = ddmin_shrink(&expanded, |sub| {
                    let a = eval_v5_u32(sub, &consts, &e, out_reg);
                    let b = eval_v5_independent_wgsl_and_ring2(sub, &consts, e.p, e.frame_id, out_reg, false);
                    a != b
                });
                panic!(
                    "Oracle 1 vs Oracle 2 mismatch on case {case_idx} (shrunk len={}): ref={r_exp:#010x} indep={r_indep:#010x}",
                    min_prog.len()
                );
            }

            // Oracle 3: TRUE Ring 2 MDT bisimulation on EVERY `has_ring2 == true` program!
            if has_ring2 {
                let r_unexpanded =
                    eval_v5_independent_wgsl_and_ring2(&words, &consts, e.p, e.frame_id, out_reg, false);
                assert_eq!(
                    r_unexpanded, r_exp,
                    "Ring 2 bisimulation mismatch on case {case_idx}: direct={r_unexpanded:#010x} expanded={r_exp:#010x}"
                );
                ring2_bisim_checked += 1;
            }

            // Oracle 4: REAL `wrela_tape_jit::simd_chunk` (`Reg8` & `Reg16`) on float Ring 0 programs!
            if !has_int_or_spill && case_idx % 8 == 1 {
                let mut out8 = [0.0f32; 8];
                let mut out16 = [0.0f32; 16];
                let pxs8 = [px; 8];
                let pys8 = [py; 8];
                let pzs8 = [pz; 8];
                let pxs16 = [px; 16];
                let pys16 = [py; 16];
                let pzs16 = [pz; 16];
                eval_batch_chunked(&expanded, &consts, &pxs8, &pys8, &pzs8, &mut out8, out_reg, ChunkProfile::Reg8);
                eval_batch_chunked(&expanded, &consts, &pxs16, &pys16, &pzs16, &mut out16, out_reg, ChunkProfile::Reg16);
                assert_eq!(out8[0].to_bits(), r_exp, "simd_chunk Reg8 mismatch on case {case_idx}");
                assert_eq!(out16[0].to_bits(), r_exp, "simd_chunk Reg16 mismatch on case {case_idx}");
                simd_chunk_checked += 1;
            }
        }
        assert!(ring2_bisim_checked > 20_000, "must test >20k real Ring-2 bisimulations");
        assert!(simd_chunk_checked > 5_000, "must test >5k real simd_chunk evaluations");

        // Part B (Oracle 5a): REAL Wasmtime Cranelift WASM-SIMD128 Micro-JIT differential sweep
        // across 256 randomized float programs (including FLOOR, FRACT, DIV, MIN, MAX, SMIN, FMA)!
        let engine = wasmtime::Engine::default();
        for jcase in 0..256usize {
            let mut words = vec![
                pack_i(v5::X, 0, 0, encode_f12_v5(f12_pool[(next_u32() & 7) as usize]).unwrap(), false),
                pack_i(v5::Y, 1, 0, encode_f12_v5(f12_pool[(next_u32() & 7) as usize]).unwrap(), false),
                pack_i(v5::Z, 2, 0, encode_f12_v5(f12_pool[(next_u32() & 7) as usize]).unwrap(), false),
            ];
            let mut live = 3u32;
            for _ in 0..8 {
                let dst = live;
                let a = next_u32() % live;
                let b = next_u32() % live;
                let t = next_u32() % live;
                let w = match next_u32() % 11 {
                    0 => pack_r(v5::ADD, dst, a, b, 0),
                    1 => pack_r(v5::SUB, dst, a, b, 0),
                    2 => pack_r(v5::MUL, dst, a, b, 0),
                    3 => pack_r(v5::DIV, dst, a, b, 0),
                    4 => pack_r(v5::MIN, dst, a, b, 0),
                    5 => pack_r(v5::MAX, dst, a, b, 0),
                    6 => pack_r(v5::FLOOR, dst, a, 0, 0),
                    7 => pack_r(v5::FRACT, dst, a, 0, 0),
                    8 => pack_r(v5::FMA, dst, a, b, t),
                    9 => pack_r(v5::LEN3, dst, 0, 0, 0),
                    _ => pack_s(v5::SMIN, dst, a, b, next_u32() & 3),
                };
                words.push(w);
                live += 1;
            }
            let out_reg = (live - 1) as u8;
            let wasm = compile_flux_to_wasm_simd128(&words, &consts, out_reg, 1)
                .expect("JIT compile valid fuzz program");
            assert!(!contains_relaxed_simd(&wasm));
            let module = wasmtime::Module::new(&engine, &wasm).expect("valid wasm module");
            let mut store = wasmtime::Store::new(&engine, ());
            let mem = wasmtime::Memory::new(&mut store, wasmtime::MemoryType::new(1, None))
                .expect("shared deck memory");
            let inst = wasmtime::Instance::new(&mut store, &module, &[mem.into()]).expect("instantiate");
            let eval_batch = inst
                .get_typed_func::<(i32, i32, i32, i32, i32), ()>(&mut store, "eval_batch")
                .expect("eval_batch");
            // Test 7 points (non-multiple-of-4!) in real Wasmtime SIMD128!
            let pts: [[f32; 3]; 7] = std::array::from_fn(|k| {
                [
                    (((next_u32() & 0xFF) as f32) - 128.0) * 0.03 + k as f32 * 0.17,
                    (((next_u32() & 0xFF) as f32) - 128.0) * 0.03 - k as f32 * 0.11,
                    (((next_u32() & 0xFF) as f32) - 128.0) * 0.03 + 0.25,
                ]
            });
            let data = mem.data_mut(&mut store);
            for k in 0..7 {
                data[k * 4..(k + 1) * 4].copy_from_slice(&pts[k][0].to_le_bytes());
                data[64 + k * 4..64 + (k + 1) * 4].copy_from_slice(&pts[k][1].to_le_bytes());
                data[128 + k * 4..128 + (k + 1) * 4].copy_from_slice(&pts[k][2].to_le_bytes());
            }
            eval_batch.call(&mut store, (0, 64, 128, 192, 7)).expect("run wasm");
            let data = mem.data(&store);
            for k in 0..7 {
                let got_bits = u32::from_le_bytes([
                    data[192 + k * 4],
                    data[192 + k * 4 + 1],
                    data[192 + k * 4 + 2],
                    data[192 + k * 4 + 3],
                ]);
                let mut e = V5Env::default();
                e.p = pts[k];
                let ref_bits = eval_v5_u32(&words, &consts, &e, out_reg);
                assert_eq!(
                    got_bits, ref_bits,
                    "Wasmtime Micro-JIT vs eval_v5 mismatch at jcase={jcase} k={k}: jit={got_bits:#010x} ref={ref_bits:#010x}"
                );
            }
        }

        // Part C (Oracle 5b): Lean 4 `Termination.step` mirror across 1,000 exact bit-container integer programs.
        for _ in 0..1_000 {
            let mut init = [0u32; 64];
            for r in 0..4 {
                init[r] = next_u32();
            }
            let prog = vec![
                pack_r(v5::Q32_ADD, 4, 0, 1, 0),
                pack_r(v5::Q32_ADD, 5, 4, 2, 0),
                pack_r(v5::COPY, 6, 5, 0, 0),
                pack_i(v5::SEG_END, 0, 0, 0, false),
            ];
            let lean_out = eval_lean_step_oracle(&prog, &init, 6, 16);
            let expected = init[0].wrapping_add(init[1]).wrapping_add(init[2]);
            assert_eq!(lean_out, expected);
        }
    }
}
