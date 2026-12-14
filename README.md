# Non-Exactness, Phase Structure, and Certified Global Resolution of the Convex Relaxation for Jerk-Limited Time-Optimal Speed Planning

This repository contains the manuscript, formal Lean 4 proofs, and reproducible Python verification code accompanying the paper:

> **Nathan Orlando Gowda**, *Non-Exactness, Phase Structure, and Certified Global Resolution of the Convex Relaxation for Jerk-Limited Time-Optimal Speed Planning* (2026).

## Overview

Consolini and Locatelli (*Automatica* **169**, 111864, 2024; `arXiv:2310.07583`) introduced a second-order cone programming (SOCP) convex relaxation of discretized time-optimal speed planning under constant acceleration ($A$) and jerk ($J$) limits and conjectured (Conjecture 4.1) that the relaxation is always exact.

Our main results resolve this conjecture and characterize the surrounding phase structure:

1. **Disproof of Conjecture 4.1 (Theorem 3.3).** On an explicit 77-point rational speed profile ($h = 1$, $A = 1$, $J = 9/5$), the SOCP relaxation strictly violates the positive jerk constraint at the central valley ($\Delta w_{38} = 10/9 > 1$) and achieves a strictly lower optimal value than the nonconvex problem ($G^* = 28.63170299 < F^* = 28.63663421$, gap $+0.00493122 = 0.01722\%$). A purely algebraic certificate establishes $F^* - G^* > 1/500$ for both the unperturbed discretization ($\rho = 0$) and every regularization $\rho \in [0, 1/250]$.
2. **Unbounded Periodic Gap and Minimal Dimension (Theorem 3.5).** Periodic tiling of $P$ valley units ($n_P = 37 P + 40$) yields an unbounded additive gap $F_P^* - G_P^* = 0.00493122\,P \to \infty$ with asymptotic relative gap $0.03555\%$. For an unconstrained single valley, non-exactness already appears at $n = 43$ ($A = 1$, $J = 99/50$), matching the theoretical ramp-length threshold $m_{\min} = 10$.
3. **Dimensionless Phase Structure and Continuous-Time Adjoint Wronskian (Theorems 4.1–4.4).** Introducing the scale-invariant mesh-jerk-to-acceleration ratio $\kappa_i = h J / (A \sqrt{w_i^{\max}})$, we remove the $\rho(h) > 0$ regularization from Propositions 5.1–5.2 and prove unconditional exactness whenever $\kappa_i \ge 2$ for all $i$. At $\kappa \le 1$, an exact sixth-degree polynomial factorization gives a strict midpoint-Jensen barrier ruling out single-valley ramp instability, whereas every $\kappa \in (1, 2)$ admits non-exact instances. In the continuous-time limit $h \to 0$, an adjoint Wronskian conservation law $W(s) = (1 - \lambda)w'' - (1 - \lambda)' w' = \mathrm{const}$ explains the re-entrant exactness observed under mesh refinement.
4. **Certified Global Resolution via Disjunctive Two-SOCP Branching (Theorem 5.1).** Branching an active violating valley into two linear-cut SOCP subproblems ($w_i \le (h J/(2A))^2$ versus $w_{i-1} + w_{i+1} \le M_i$) eliminates the positive-jerk violation in both branches and certifies the global nonconvex optimum $F^*$ without relying on local nonlinear solvers.

## Repository Contents

- `paper/jerk_speed_planning_gap.tex` and `paper/jerk_speed_planning_gap.pdf` — Complete manuscript with self-contained proofs and figures.
- `lean/ExactnessRegimes.lean` — Standalone Lean 4 formalization of the two-parameter scaling symmetries, the coarse-mesh exactness bound ($\kappa_i \ge 2$), the polynomial midpoint-Jensen barrier at $\kappa \le 1$, and the disjunctive two-SOCP dichotomy.
- `lean/RelaxationGapCertificate.lean` — Standalone Lean 4 formalization of the 77-point counterexample, certifying full feasibility of the relaxed profile and the strict global gap $F^* - G^* > 1/500$ for all $\rho \in [0, 1/250]$.
- `code/verify_jerk_gap.py` — Independent Python verification script (exact `fractions.Fraction` audit, CVXPY/CLARABEL SOCP solves, disjunctive two-SOCP global certificates, periodic tiling, and mesh-refinement phase sweep).

## Reproducing the Verification

### Lean 4

Tested with Lean 4.36.0 (standard library only, no external dependencies):

```bash
lean lean/ExactnessRegimes.lean
lean lean/RelaxationGapCertificate.lean
```

### Python

Requires `numpy`, `scipy`, and `cvxpy` (with the `CLARABEL` solver):

```bash
python code/verify_jerk_gap.py
```

## License

Released under the MIT License (see `LICENSE`).
