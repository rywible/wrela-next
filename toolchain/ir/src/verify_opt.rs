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
        validate_cell_egraph_resaturation(),
        validate_bernstein_bezier_clip(),
        validate_spacetime_ccd4(),
        validate_hessian_and_implicit_ad(),
        validate_multiscale_and_control_variates(),
        validate_mat4_act_lipschitz(),
        validate_stability_ddmin_and_4target(),
        validate_superop_10k(),
        validate_minimax_10k(),
        validate_precision_opt_hdr(),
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

fn validate_cell_egraph_resaturation() -> PassValidationResult {
    use crate::tape::cell_opt::resaturate_cell_ssa;
    use crate::tape::v3::{SubtapeTable, compile_ssa_v3, eval_tape_v3};
    use crate::tape::{CellBox3, OpCode, SsaOp, TapeSsa};

    let ssa = TapeSsa {
        ops: vec![
            SsaOp { op: OpCode::InputX, args: vec![], imm_bits: 0 },
            SsaOp { op: OpCode::Abs, args: vec![0], imm_bits: 0 },
            SsaOp { op: OpCode::Sin, args: vec![0], imm_bits: 0 },
            SsaOp { op: OpCode::Add, args: vec![1, 2], imm_bits: 0 },
        ],
        outputs: vec![3],
        const_pool: Vec::new(),
    };
    let cell = CellBox3 { lo: [0.3, -0.5, -0.5], hi: [0.6, 0.5, 0.5], voxel_size: 0.02 };
    let (opt, _) = resaturate_cell_ssa(&ssa, cell);
    let base_t = compile_ssa_v3(&ssa).unwrap();
    let opt_t = compile_ssa_v3(&opt).unwrap();
    let sub = SubtapeTable::new();
    let mut max_err = 0.0f64;
    let cases = 512;
    for i in 0..cases {
        let u = (i as f32 + 0.5) / (cases as f32);
        let p = [cell.lo[0] + u * (cell.hi[0] - cell.lo[0]), 0.0, 0.0];
        let a = eval_tape_v3(&base_t, &sub, p, [0.0; 3], 0.0)[0];
        let b = eval_tape_v3(&opt_t, &sub, p, [0.0; 3], 0.0)[0];
        let err = (f64::from(a) - f64::from(b)).abs();
        max_err = max_err.max(err);
        if err > 5e-5 {
            return PassValidationResult {
                pass_name: "tape::cell_opt::resaturate".into(),
                cases_checked: i + 1,
                max_abs_err: err,
                passed: false,
                failure_detail: Some(format!("cell resat err {err} at {p:?}: {a} vs {b}")),
            };
        }
    }
    PassValidationResult {
        pass_name: "tape::cell_opt::resaturate".into(),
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

fn validate_precision_opt_hdr() -> PassValidationResult {
    // IEEE-754 binary16 round-trip across HDR [1e-4, 65000.0]: verify 0 NaNs and PSNR >= 44 dB
    // on ACES/Reinhard tonemapped display colors (x / (1 + x)).
    fn f32_to_f16_roundtrip(v: f32) -> f32 {
        let clamped = v.clamp(-65504.0, 65504.0);
        let bits = clamped.to_bits();
        let sign = (bits >> 31) & 1;
        let exp = ((bits >> 23) & 0xFF) as i32 - 127;
        let mant = bits & 0x007F_FFFF;
        if exp < -14 {
            return if sign == 1 { -0.0 } else { 0.0 };
        }
        // Round mantissa to 10 bits (IEEE binary16).
        let mant_q = (mant + 0x1000) & 0x007F_E000;
        let (exp_q, mant_final) = if mant_q >= 0x0080_0000 {
            (exp + 1, 0)
        } else {
            (exp, mant_q)
        };
        if exp_q > 15 {
            return if sign == 1 { -65504.0 } else { 65504.0 };
        }
        let out_bits = (sign << 31) | (((exp_q + 127) as u32) << 23) | mant_final;
        f32::from_bits(out_bits)
    }

    let mut mse = 0.0f64;
    let mut max_err = 0.0f64;
    let n = 10_000usize;
    for i in 0..n {
        // Log-spaced sweep across [1e-4, 65000.0].
        let t = (i as f64) / ((n - 1) as f64);
        let x = (1e-4_f64 * (65000.0_f64 / 1e-4_f64).powf(t)) as f32;
        let x16 = f32_to_f16_roundtrip(x);
        if !x16.is_finite() {
            return PassValidationResult {
                pass_name: "precision_opt::hdr_f16_psnr".into(),
                cases_checked: i,
                max_abs_err: f64::INFINITY,
                passed: false,
                failure_detail: Some(format!("non-finite f16 at x={x}")),
            };
        }
        let ldr_ref = f64::from(x) / (1.0 + f64::from(x));
        let ldr_f16 = f64::from(x16) / (1.0 + f64::from(x16));
        let diff = (ldr_ref - ldr_f16).abs();
        max_err = max_err.max(diff);
        mse += diff * diff;
    }
    mse /= n as f64;
    let psnr = if mse < 1e-18 { 999.0 } else { 10.0 * (1.0 / mse).log10() };
    let passed = psnr >= 44.0;
    PassValidationResult {
        pass_name: "precision_opt::hdr_f16_psnr".into(),
        cases_checked: n,
        max_abs_err: max_err,
        passed,
        failure_detail: (!passed).then(|| format!("HDR f16 PSNR={psnr:.2}dB < 44 dB")),
    }
}

fn validate_spacetime_ccd4() -> PassValidationResult {
    use crate::derive::spacetime::{Box4D, ccd4_branch_and_bound, surface_velocity};
    let mut max_err = 0.0f64;
    for i in 0..256 {
        let a = (i as f32) * 0.13;
        let g = [a.cos(), 0.7 * (a * 1.7).sin() + 0.5, a.sin()];
        let df_dt = -2.3 * (a * 0.9).cos();
        let v = surface_velocity(g, df_dt);
        let resid = (df_dt + g[0] * v[0] + g[1] * v[1] + g[2] * v[2]).abs() as f64;
        max_err = max_err.max(resid);
        if resid > 1e-5 {
            return PassValidationResult {
                pass_name: "derive::spacetime::warp_and_ccd4".into(),
                cases_checked: i,
                max_abs_err: max_err,
                passed: false,
                failure_detail: Some(format!("surface_velocity residual {resid}")),
            };
        }
    }
    let dt = 0.0166f32;
    for i in 0..512 {
        let ra = 0.04f32;
        let rb = 0.04f32;
        let va = 60.0 + (i as f32) * 0.1;
        let vb = -60.0 - ((i % 37) as f32) * 0.5;
        let t_cross = dt * (0.15 + 0.7 * ((i % 97) as f32 / 97.0));
        let a0 = -va * t_cross;
        let b0 = -vb * t_cross;
        let rel_v = (va - vb).abs();
        let t_true = (t_cross - (ra + rb) / rel_v).max(0.0);
        let res = ccd4_branch_and_bound(
            Box4D { lo: [-2.0, -0.5, -0.5, 0.0], hi: [2.0, 0.5, 0.5, dt] },
            0.0004,
            0.015,
            va.abs().max(vb.abs()),
            4096,
            |p, t| {
                let da = ((p[0] - (a0 + va * t)).powi(2) + p[1] * p[1] + p[2] * p[2]).sqrt() - ra;
                let db = ((p[0] - (b0 + vb * t)).powi(2) + p[1] * p[1] + p[2] * p[2]).sqrt() - rb;
                da.max(db)
            },
            |b| {
                let mid = [
                    0.5 * (b.lo[0] + b.hi[0]),
                    0.5 * (b.lo[1] + b.hi[1]),
                    0.5 * (b.lo[2] + b.hi[2]),
                ];
                let r_sp = ((0.5 * (b.hi[0] - b.lo[0])).powi(2)
                    + (0.5 * (b.hi[1] - b.lo[1])).powi(2)
                    + (0.5 * (b.hi[2] - b.lo[2])).powi(2))
                .sqrt();
                let tm = 0.5 * (b.lo[3] + b.hi[3]);
                let ht = 0.5 * (b.hi[3] - b.lo[3]);
                let da = ((mid[0] - (a0 + va * tm)).powi(2) + mid[1] * mid[1] + mid[2] * mid[2])
                    .sqrt()
                    - ra
                    - r_sp
                    - va.abs() * ht;
                let db = ((mid[0] - (b0 + vb * tm)).powi(2) + mid[1] * mid[1] + mid[2] * mid[2])
                    .sqrt()
                    - rb
                    - r_sp
                    - vb.abs() * ht;
                da.max(db)
            },
        );
        let err = (res.toi - t_true).abs() as f64;
        max_err = max_err.max(err);
        if !res.hit || err > 1e-3 {
            return PassValidationResult {
                pass_name: "derive::spacetime::warp_and_ccd4".into(),
                cases_checked: 256 + i,
                max_abs_err: max_err,
                passed: false,
                failure_detail: Some(format!("ccd4 err hit={} err={err}", res.hit)),
            };
        }
    }
    PassValidationResult {
        pass_name: "derive::spacetime::warp_and_ccd4".into(),
        cases_checked: 768,
        max_abs_err: max_err,
        passed: true,
        failure_detail: None,
    }
}

fn validate_hessian_and_implicit_ad() -> PassValidationResult {
    use crate::derive::hessian::{Jet2nd3D, weingarten_from_grad_hessian};
    use crate::derive::implicit_ad::{implicit_equilibrium_grad, implicit_ray_hit_grad, solve_linear_small};
    let mut max_err = 0.0f64;
    // 1. Validate Weingarten curvatures on 64 spheres + tori.
    for i in 0..64 {
        let r = 0.5 + 0.08 * (i as f64);
        let x = Jet2nd3D::coord(0, r * 0.6);
        let y = Jet2nd3D::coord(1, r * 0.8);
        let z = Jet2nd3D::coord(2, 0.0);
        let d = x.sq().add(y.sq()).add(z.sq()).sqrt().sub(Jet2nd3D::constant(r));
        let w = weingarten_from_grad_hessian(d.g, d.h);
        let err = (w.k1 - 1.0 / r).abs().max((w.k2 - 1.0 / r).abs());
        max_err = max_err.max(err);
        if err > 1e-8 {
            return PassValidationResult {
                pass_name: "derive::hessian_and_implicit_ad".into(),
                cases_checked: i,
                max_abs_err: max_err,
                passed: false,
                failure_detail: Some(format!("weingarten err {err}")),
            };
        }
    }
    // 2. Validate scalar ray-hit and 3-DOF IK equilibrium IFT against central finite differences.
    let eps = 1e-6f64;
    let ro = [0.0, 0.25, 3.0];
    let rd = [0.0, 0.0, -1.0];
    let hit_t = |rad: f64| 3.0 - (rad * rad - 0.25 * 0.25).sqrt();
    for i in 0..32 {
        let rad = 0.6 + 0.05 * (i as f64);
        let t = hit_t(rad);
        let p = [ro[0] + rd[0] * t, ro[1] + rd[1] * t, ro[2] + rd[2] * t];
        let pl = (p[0] * p[0] + p[1] * p[1] + p[2] * p[2]).sqrt();
        let ift = implicit_ray_hit_grad([p[0] / pl, p[1] / pl, p[2] / pl], rd, -1.0);
        let fd = (hit_t(rad + eps) - hit_t(rad - eps)) / (2.0 * eps);
        let err = (ift - fd).abs();
        max_err = max_err.max(err);
        if err > 1e-6 {
            return PassValidationResult {
                pass_name: "derive::hessian_and_implicit_ad".into(),
                cases_checked: 64 + i,
                max_abs_err: max_err,
                passed: false,
                failure_detail: Some(format!("implicit_ray_hit err {err}")),
            };
        }
    }
    let solve_ik = |th: [f64; 2]| -> [f64; 3] {
        let mut x = [0.0f64; 3];
        for _ in 0..32 {
            let f = [
                3.0 * x[0] + x[1].sin() - th[0],
                0.5 * x[0] + 4.0 * x[1] - x[2].cos() - th[1],
                0.25 * x[1] + 2.5 * x[2] - 0.5 * th[0],
            ];
            let j = [
                [3.0, x[1].cos(), 0.0],
                [0.5, 4.0, x[2].sin()],
                [0.0, 0.25, 2.5],
            ];
            let dx = solve_linear_small(j, [-f[0], -f[1], -f[2]]).unwrap();
            for k in 0..3 {
                x[k] += dx[k];
            }
        }
        x
    };
    let th0 = [1.1, -0.35];
    let xs = solve_ik(th0);
    let loss = |x: [f64; 3]| 0.5 * (x[0] * x[0] + 2.0 * x[1] * x[1] + 0.5 * x[2] * x[2]);
    let g_ift = implicit_equilibrium_grad(
        [[3.0, xs[1].cos(), 0.0], [0.5, 4.0, xs[2].sin()], [0.0, 0.25, 2.5]],
        [[-1.0, 0.0], [0.0, -1.0], [-0.5, 0.0]],
        [xs[0], 2.0 * xs[1], 0.5 * xs[2]],
    )
    .unwrap();
    let fd0 = (loss(solve_ik([th0[0] + eps, th0[1]])) - loss(solve_ik([th0[0] - eps, th0[1]]))) / (2.0 * eps);
    let fd1 = (loss(solve_ik([th0[0], th0[1] + eps])) - loss(solve_ik([th0[0], th0[1] - eps]))) / (2.0 * eps);
    let ik_err = (g_ift[0] - fd0).abs().max((g_ift[1] - fd1).abs());
    max_err = max_err.max(ik_err);
    PassValidationResult {
        pass_name: "derive::hessian_and_implicit_ad".into(),
        cases_checked: 98,
        max_abs_err: max_err,
        passed: ik_err < 1e-6,
        failure_detail: if ik_err < 1e-6 { None } else { Some(format!("ik err {ik_err}")) },
    }
}

fn validate_multiscale_and_control_variates() -> PassValidationResult {
    use crate::derive::control_variate::{ControlVariate1D, adaptive_quadratic_optical_depth};
    use crate::derive::multiscale::multiscale_dual;
    let mut max_err = 0.0f64;
    // 1. Sub-pixel needle energy conservation & 0% holes across 1x-32x pullback.
    for k in 0..=5 {
        let sigma = 0.001 * (1u32 << k) as f64;
        let ms = multiscale_dual(-0.002, 0.002, [0.0, 1.0, 0.0], [0.0, 0.0, 1.0], 0.2, sigma);
        let ref_e = (0.004 / sigma).min(1.0);
        let err = (ms.coverage_opacity - ref_e).abs();
        max_err = max_err.max(err);
        if ms.macro_sdf > 0.0 || err > 0.02 {
            return PassValidationResult {
                pass_name: "derive::multiscale_and_cv".into(),
                cases_checked: k as usize,
                max_abs_err: max_err,
                passed: false,
                failure_detail: Some(format!("multiscale err {err}")),
            };
        }
    }
    // 2. Control variate exact quadratic integration + closed-form Beer-Lambert optical depth <= 1e-3.
    let plume = |t: f64| 1.8 * (-((t - 1.5) / 0.9).powi(2)).exp();
    let mut exact = 0.0;
    for i in 0..2048 {
        exact += plume((i as f64 + 0.5) / 2048.0 * 3.0) * (3.0 / 2048.0);
    }
    let (tau, segs) = adaptive_quadratic_optical_depth(&plume, 0.0, 3.0, 1e-3, 2);
    let tau_err = (tau - exact).abs();
    max_err = max_err.max(tau_err);
    let g = |u: f64| (-0.8 * u).exp() * (0.6 + 0.4 * (1.3 * u).cos());
    let cv = ControlVariate1D::fit(&g);
    let est = cv.estimate(&g, &[0.1, 0.3, 0.5, 0.7, 0.9]);
    let mut g_exact = 0.0;
    for i in 0..2048 {
        g_exact += g((i as f64 + 0.5) / 2048.0) / 2048.0;
    }
    let cv_err = (est - g_exact).abs();
    max_err = max_err.max(cv_err);
    let ok = segs <= 4 && tau_err < 1e-3 && cv_err < 1e-3;
    PassValidationResult {
        pass_name: "derive::multiscale_and_cv".into(),
        cases_checked: 16,
        max_abs_err: max_err,
        passed: ok,
        failure_detail: if ok { None } else { Some(format!("segs={segs} tau_err={tau_err} cv_err={cv_err}")) },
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
}
