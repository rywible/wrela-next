//! Automatic Implicit Function Theorem Differentiation (`std::derive::implicit_grad`,
//! `docs/plans/compiler-frontier.md` §15).
//!
//! Differentiates through converged root-finding (`f(ro + t*rd, theta) = 0`) and fixed-point
//! equilibrium (`F(x*, theta) = 0`, `N <= 16`) loops in **`O(1)` memory** independent of solver
//! iteration count:
//! - Scalar ray hit: `dt*/dtheta = -(df/dtheta) / dot(grad f, rd)` (with safe grazing clamp).
//! - Vector equilibrium (`N <= 16`): solves `(dF/dx)^T * lambda = dL/dx*` once via pivoted
//!   Gaussian elimination and returns `-lambda^T * (dF/dtheta)`.

/// Safe denominator threshold preventing blowup on zero-measure grazing silhouettes.
pub const GRAZING_EPS: f64 = 1.0e-5;

/// Scalar Implicit Function Theorem derivative for ray-surface intersection `f(ro + t*rd, theta) = 0`:
/// returns `dt*/dtheta = -(df/dtheta) / dot(grad f, rd)` with smooth grazing regularization.
#[inline]
pub fn implicit_ray_hit_grad(grad_f: [f64; 3], rd: [f64; 3], df_dtheta: f64) -> f64 {
    let denom = grad_f[0] * rd[0] + grad_f[1] * rd[1] + grad_f[2] * rd[2];
    let safe_denom = if denom.abs() < GRAZING_EPS {
        if denom < 0.0 { -GRAZING_EPS } else { GRAZING_EPS }
    } else {
        denom
    };
    -df_dtheta / safe_denom
}

/// Solves a small linear system `A * x = b` (`N <= 16`) in-place via Gaussian elimination with
/// partial pivoting (`O(1)` stack memory, zero heap allocations).
pub fn solve_linear_small<const N: usize>(mut a: [[f64; N]; N], mut b: [f64; N]) -> Option<[f64; N]> {
    for col in 0..N {
        let mut piv = col;
        let mut best = a[col][col].abs();
        for row in (col + 1)..N {
            let v = a[row][col].abs();
            if v > best {
                best = v;
                piv = row;
            }
        }
        if best < 1.0e-14 {
            return None;
        }
        if piv != col {
            a.swap(col, piv);
            b.swap(col, piv);
        }
        let inv_diag = 1.0 / a[col][col];
        for row in (col + 1)..N {
            let factor = a[row][col] * inv_diag;
            if factor != 0.0 {
                for k in col..N {
                    a[row][k] -= factor * a[col][k];
                }
                b[row] -= factor * b[col];
            }
        }
    }
    let mut x = [0.0; N];
    for row in (0..N).rev() {
        let mut sum = b[row];
        for k in (row + 1)..N {
            sum -= a[row][k] * x[k];
        }
        x[row] = sum / a[row][row];
    }
    Some(x)
}

/// Vector Implicit Function Theorem adjoint (`N <= 16` state variables, `M` parameters):
/// Given converged equilibrium `F(x*, theta) = 0`, Jacobian `j_x[i][j] = dF_i/dx_j`,
/// parameter Jacobian `j_theta[i][k] = dF_i/dtheta_k`, and upstream loss gradient `dL_dx[j]`,
/// solves `(dF/dx)^T * lambda = dL/dx*` once and returns `dL/dtheta = -lambda^T * (dF/dtheta)`.
pub fn implicit_equilibrium_grad<const N: usize, const M: usize>(
    j_x: [[f64; N]; N],
    j_theta: [[f64; M]; N],
    dl_dx: [f64; N],
) -> Option<[f64; M]> {
    let mut j_t = [[0.0; N]; N];
    for i in 0..N {
        for j in 0..N {
            j_t[i][j] = j_x[j][i];
        }
    }
    let lambda = solve_linear_small(j_t, dl_dx)?;
    let mut out = [0.0; M];
    for k in 0..M {
        let mut acc = 0.0;
        for i in 0..N {
            acc += lambda[i] * j_theta[i][k];
        }
        out[k] = -acc;
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn implicit_ray_hit_and_ik_equilibrium_match_finite_diff_within_1e5() {
        // 1. Ray hit against a parameterized sphere `f(p, r) = ||p - c|| - r = 0`.
        let ro = [0.0f64, 0.3, 3.0];
        let rd = [0.0f64, 0.0, -1.0];
        let solve_hit = |r: f64| -> f64 {
            // Converge via 128 sphere-tracing steps (O(1) memory regardless of step count!).
            let mut t = 0.0;
            for _ in 0..128 {
                let p = [ro[0] + rd[0] * t, ro[1] + rd[1] * t, ro[2] + rd[2] * t];
                let d = (p[0] * p[0] + p[1] * p[1] + p[2] * p[2]).sqrt() - r;
                t += d;
            }
            t
        };
        let r0 = 1.0;
        let t_star = solve_hit(r0);
        let p_star = [ro[0] + rd[0] * t_star, ro[1] + rd[1] * t_star, ro[2] + rd[2] * t_star];
        let p_len = (p_star[0] * p_star[0] + p_star[1] * p_star[1] + p_star[2] * p_star[2]).sqrt();
        let grad_f = [p_star[0] / p_len, p_star[1] / p_len, p_star[2] / p_len];
        let dt_dr_ift = implicit_ray_hit_grad(grad_f, rd, -1.0);
        let eps = 1.0e-6;
        let dt_dr_fd = (solve_hit(r0 + eps) - solve_hit(r0 - eps)) / (2.0 * eps);
        assert!(
            (dt_dr_ift - dt_dr_fd).abs() < 1.0e-7,
            "ray hit IFT mismatch: ift={dt_dr_ift} fd={dt_dr_fd}"
        );

        // 2. 3-DOF damped IK / elastic equilibrium `F(x, theta) = 0`:
        //    `F_0 = 3*x0 + sin(x1) - theta0 = 0`
        //    `F_1 = 0.5*x0 + 4*x1 - cos(x2) - theta1 = 0`
        //    `F_2 = 0.25*x1 + 2.5*x2 - theta0*0.5 = 0`
        let solve_eq = |th: [f64; 2]| -> [f64; 3] {
            let mut x = [0.0f64; 3];
            for _ in 0..40 {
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
                for i in 0..3 {
                    x[i] += dx[i];
                }
            }
            x
        };
        let th0 = [1.2, -0.4];
        let x_star = solve_eq(th0);
        let loss = |x: [f64; 3]| 0.5 * (x[0] * x[0] + 2.0 * x[1] * x[1] + 0.5 * x[2] * x[2]);
        let dl_dx = [x_star[0], 2.0 * x_star[1], 0.5 * x_star[2]];
        let j_x = [
            [3.0, x_star[1].cos(), 0.0],
            [0.5, 4.0, x_star[2].sin()],
            [0.0, 0.25, 2.5],
        ];
        let j_theta = [[-1.0, 0.0], [0.0, -1.0], [-0.5, 0.0]];
        let grad_ift = implicit_equilibrium_grad(j_x, j_theta, dl_dx).unwrap();
        let fd0 = (loss(solve_eq([th0[0] + eps, th0[1]])) - loss(solve_eq([th0[0] - eps, th0[1]])))
            / (2.0 * eps);
        let fd1 = (loss(solve_eq([th0[0], th0[1] + eps])) - loss(solve_eq([th0[0], th0[1] - eps])))
            / (2.0 * eps);
        assert!(
            (grad_ift[0] - fd0).abs() < 1.0e-7 && (grad_ift[1] - fd1).abs() < 1.0e-7,
            "IK equilibrium IFT mismatch: ift={grad_ift:?} fd=[{fd0}, {fd1}]"
        );
    }
}
