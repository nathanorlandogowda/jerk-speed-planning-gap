## Version 1.2 (18 December 2026): audited and revised

**Jerk-limited speed planning: a counterexample to relaxation exactness**

- `paper/` holds the revised manuscript (self-contained `.tex` and `.pdf`).
- `paper/source/` holds the manuscript source, `numbers.tex` and the programs that recompute every number in the paper (`verify_paper.py`; run `python -I verify_paper.py` from `paper/source`; needs numpy, cvxpy, scipy).
- The revision followed an independent audit and four rounds of referee-style review; earlier files (`code/`, older text) are kept for reference.

**Use of generative AI.** Use of generative AI: Gemini Neon (Google; product name shown in its interface, no version number available) was used on 13-14 December 2026 for the original research, the first proofs, a first Lean 4 formalization, first verification code and a first draft. Claude Opus 5.5 (Anthropic) was used on 17-18 December 2026 to audit every proof, correct errors, write the exact verification programs, search the literature and rewrite the manuscript; Claude Sonnet 5.5 (Anthropic) acted as an additional reviewer. The author directed the work, checked and reviewed the correctness of the results, and takes full responsibility for the content. AI tools are not authors.

---

# Counterexample and Exactness Regimes for the Convex Relaxation of Jerk-Limited Time-Optimal Speed Planning

Preprint and verification repository by Nathan Orlando Gowda (Universitas Padjadjaran), addressing Conjecture 4.1 of Consolini and Locatelli (*Automatica* **169**, 111864, 2024; `arXiv:2310.07583`) on the exactness of the SOCP convex relaxation for discretized jerk-limited time-optimal speed planning.

## Verification Status Table

| Result in Paper | Status | Notes on Coverage |
|---|---|---|
| **Theorem 3.3** (Counterexample to Conjecture 4.1 on a 77-point rational profile with $F^* - G^* > 1/500$ for all $\rho \in [0, 1/250]$) | PROVEN BY HAND; CHECKED BY COMPUTER; CHECKED IN LEAN 4 | Full feasibility of the relaxed 77-point profile and the algebraic lower bound $F^* - G^* > 1/500$ for all $\rho \in [0, 1/250]$ are verified in `lean/RelaxationGapCertificate.lean` and in exact Python `Fraction` arithmetic + CVXPY/CLARABEL solves. |
| **Theorem 3.5** (Unbounded additive gap via periodic tiling $n_P = 37P+40$; minimal non-exact instance at $n = 43$) | PROVEN BY HAND; CHECKED BY COMPUTER | Proved analytically and verified numerically with CVXPY/CLARABEL in `code/verify_jerk_gap.py`. Not formalized in Lean. |
| **Theorem 4.1 & Theorem 4.2** (Two-parameter scaling symmetry and unconditional exactness whenever $\kappa_i = hJ/(A\sqrt{w_i^{\max}}) \ge 2$) | PROVEN BY HAND; CHECKED IN LEAN 4 | Formalized in `lean/ExactnessRegimes.lean`. |
| **Theorem 4.3** (Degree-6 polynomial midpoint-Jensen barrier ruling out single-valley ramp instability at $\kappa \le 1$; non-exactness for every $\kappa \in (1,2)$) | PROVEN BY HAND; CHECKED IN LEAN 4 (polynomial barrier); CHECKED BY COMPUTER | Polynomial barrier at $\kappa \le 1$ formalized in `lean/ExactnessRegimes.lean`; phase sweep over $\kappa \in (1,2)$ verified in Python. |
| **Theorem 4.4** (Continuous-time adjoint Wronskian conservation law $W(s) = (1-\lambda)w'' - (1-\lambda)'w' = \text{const}$ as $h\to 0$) | PROVEN BY HAND; CHECKED BY COMPUTER (mesh refinement) | Proved analytically via Pontryagin/KKT stationarity; numerical mesh-refinement behavior checked in Python. Not formalized in Lean. |
| **Theorem 5.1** (Disjunctive two-SOCP branching eliminating an active violating valley) | PROVEN BY HAND; CHECKED IN LEAN 4 (disjunctive dichotomy); CHECKED BY COMPUTER | Logical dichotomy ($w_i \le (hJ/(2A))^2$ vs. $w_{i-1}+w_{i+1} \le M_i$) formalized in `lean/ExactnessRegimes.lean`; verified on the 77-point instance via CVXPY/CLARABEL. Global exactness across multiple simultaneous violating valleys requires branching on each active valley. |

## Files

- [`paper/jerk_speed_planning_gap.tex`](paper/jerk_speed_planning_gap.tex) and [`paper/jerk_speed_planning_gap.pdf`](paper/jerk_speed_planning_gap.pdf): Manuscript with proofs and figures.
- [`lean/ExactnessRegimes.lean`](lean/ExactnessRegimes.lean): Lean 4.36.0 core verification of scaling symmetries, the $\kappa_i \ge 2$ exactness condition, the $\kappa \le 1$ polynomial barrier, and the disjunctive two-SOCP dichotomy.
- [`lean/RelaxationGapCertificate.lean`](lean/RelaxationGapCertificate.lean): Lean 4.36.0 core verification of the 77-point counterexample and the strict gap $F^* - G^* > 1/500$ for all $\rho \in [0, 1/250]$. The Lean files do **not** formalize the continuous-time $h\to 0$ Wronskian limit (Theorem 4.4), the periodic tiling construction (Theorem 3.5), or the interior-point solver numerics.
- [`code/verify_jerk_gap.py`](code/verify_jerk_gap.py): Independent Python verification suite (`fractions.Fraction`, `numpy`, `scipy`, `cvxpy`/`CLARABEL`).

## Reproducing the Verification

```bash
lean lean/ExactnessRegimes.lean
lean lean/RelaxationGapCertificate.lean
python code/verify_jerk_gap.py
```

## License & Disclosure

Released under the MIT License (see `LICENSE`).

AI tools were used to assist with the computations, verification code, and drafting. The author takes full responsibility for the content.
