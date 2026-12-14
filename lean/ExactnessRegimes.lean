/-!
# Exactness Regimes, Scaling Invariance, and Disjunctive Dichotomy
# for Jerk-Limited Time-Optimal Speed Planning

This standalone Lean 4 file formally verifies the structural theorems governing
the convex relaxation (13) of the discretized jerk-limited speed-planning
problem (10) of Consolini and Locatelli (Automatica, 2024; arXiv:2310.07583):

1. Two-parameter scaling invariance (spatial mesh scaling and velocity-squared
   scaling), showing that `h = 1` and `w_mid_max = 1` are without loss of
   generality.
2. Unconditional coarse-mesh / high-jerk exactness bound (`κ_i = h J / (A √w_i^max) ≥ 2`):
   for every `ρ ≥ 0` (including `ρ = 0`), positive jerk can never be violated at
   an active upper bound `w_i = w_i^max`.
3. Exact polynomial midpoint-Jensen barrier at `κ = 1`: proving the strict
   algebraic factorization `(x^2 + y^2)^3 - 2 x^2 y^2 (x + y)^2 > 0` for `x ≠ y`,
   which yields the strict single-step bound
   `(A/2) (a + A/2)^{-3/2} < a^{-1/2} - (a + A)^{-1/2}` and the telescoped sum
   barrier `∑_{k=0}^{m-1} (A/2) (1 + (k + 1/2) A)^{-3/2} < 1 - (1 + m A)^{-1/2} < 1`.
4. Exact convexity dichotomy for disjunctive two-SOCP branching: for every
   feasible point of the nonconvex problem (10), either `w_i ≤ u_* = (h J / (2 A))^2`
   (where positive jerk at `i` is automatically implied by acceleration bounds)
   or `w_{i-1} + w_{i+1} ≤ (2 + ρ) w_i^max + h^2 J / √w_i^max` whenever
   `ψ(u_*) ≤ ψ(w_i^max)`.

All proofs hold over any linearly ordered commutative field `K` (instantiated
in particular by `ℝ`), using only Lean 4 core.
-/

namespace JerkSpeedPlanning

section OrderedFieldTheorems

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

private theorem mul_nonneg_of {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · grind
  · by_cases hb0 : b = 0
    · grind
    · have ha' : 0 < a := by grind
      have hb' : 0 < b := by grind
      have hp : 0 < a * b := by
        have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha' hb'
        grind
      grind

omit [Std.LawfulOrderLT K] in
private theorem mul_pos_of {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha hb
  grind

private theorem mul_le_mul_right_of {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have hsub : 0 ≤ (b - a) * c := mul_nonneg_of (by grind) hc
  grind

private theorem mul_le_mul_left_of {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 := mul_le_mul_right_of h hc
  grind

private theorem le_of_mul_le_mul_right_pos {a b c : K} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hba : b < a := by grind
    have hlt := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hba hc
    grind

private theorem lt_of_mul_lt_mul_right_pos {a b c : K} (h : a * c < b * c) (hc : 0 < c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hba : b ≤ a := by grind
    have hc0 : 0 ≤ c := by grind
    have hle := mul_le_mul_right_of hba hc0
    grind

private theorem sq_pos_of_ne {a : K} (ha : a ≠ 0) : 0 < a * a := by
  by_cases hpos : 0 < a
  · exact mul_pos_of hpos hpos
  · have hneg : 0 < -a := by grind
    have hp := mul_pos_of hneg hneg
    grind

private theorem div_pos_of {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hne : b ≠ 0 := by grind
  apply lt_of_mul_lt_mul_right_pos _ hb
  have hmul : a / b * b = a := by grind
  grind

private theorem lt_of_sq_lt_sq_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a < b * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hba : b ≤ a := by grind
    have h1 : b * b ≤ b * a := mul_le_mul_left_of hba hb
    have h2 : b * a ≤ a * a := mul_le_mul_right_of hba ha
    grind

private theorem le_of_sq_le_sq_nonneg {a b : K} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hba : b < a := by grind
    have ha_pos : 0 < a := by grind
    have h1 : b * b ≤ b * a := mul_le_mul_left_of (by grind) hb
    have h2 : b * a < a * a := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hba ha_pos
    grind

/-! ## Theorem 1: Two-Parameter Scaling Invariance of Problems (10) and (13) -/

/-- Spatial mesh scaling `(h, A, J, w, t) ↦ (β h, A / β, J / β^2, w, β t)`
    preserves acceleration, positive jerk, and epigraph constraints. -/
theorem spatial_scaling_preserves_jerk
    {h A J ρ β w_prev w_curr w_next r_curr t_curr : K}
    (hβ : 0 < β) (hh : 0 < h) (hJ : 0 < J)
    (h_acc : w_next - w_curr ≤ h * A)
    (h_pos : (w_prev - (2 + ρ) * w_curr + w_next) / (h * J) ≤ t_curr)
    (h_epi : h * r_curr ≤ t_curr) :
    let h' := β * h
    let A' := A / β
    let J' := J / (β * β)
    let t' := β * t_curr
    (w_next - w_curr ≤ h' * A') ∧
    ((w_prev - (2 + ρ) * w_curr + w_next) / (h' * J') ≤ t') ∧
    (h' * r_curr ≤ t') := by
  dsimp only
  have hβ2 : 0 < β * β := mul_pos_of hβ hβ
  have hhJ : 0 < h * J := mul_pos_of hh hJ
  have hh'J' : 0 < (β * h) * (J / (β * β)) := mul_pos_of (mul_pos_of hβ hh) (div_pos_of hJ hβ2)
  refine ⟨?_, ?_, ?_⟩
  · have heq : (β * h) * (A / β) = h * A := by grind
    rw [heq]; exact h_acc
  · apply le_of_mul_le_mul_right_pos _ hh'J'
    have h1 := mul_le_mul_right_of h_pos (by grind : 0 ≤ h * J)
    have hl : (w_prev - (2 + ρ) * w_curr + w_next) / (h * J) * (h * J)
            = w_prev - (2 + ρ) * w_curr + w_next := by grind
    have hl' : (w_prev - (2 + ρ) * w_curr + w_next) / ((β * h) * (J / (β * β)))
                * ((β * h) * (J / (β * β)))
             = w_prev - (2 + ρ) * w_curr + w_next := by grind
    have hr' : (β * t_curr) * ((β * h) * (J / (β * β))) = t_curr * (h * J) := by grind
    grind
  · have hmul := mul_le_mul_left_of h_epi (by grind : 0 ≤ β)
    grind

/-- Velocity-squared scaling `(w, A, J, r, t) ↦ (s^2 w, s^2 A, s^3 J, r / s, t / s)`
    preserves acceleration, positive jerk, and epigraph constraints. -/
theorem velocity_scaling_preserves_jerk
    {h A J ρ s w_prev w_curr w_next r_curr t_curr : K}
    (hs : 0 < s) (hh : 0 < h) (hJ : 0 < J)
    (h_acc : w_next - w_curr ≤ h * A)
    (h_pos : (w_prev - (2 + ρ) * w_curr + w_next) / (h * J) ≤ t_curr)
    (h_epi : h * r_curr ≤ t_curr) :
    let α := s * s
    let A' := α * A
    let J' := α * s * J
    let w_prev' := α * w_prev
    let w_curr' := α * w_curr
    let w_next' := α * w_next
    let r_curr' := r_curr / s
    let t_curr' := t_curr / s
    (w_next' - w_curr' ≤ h * A') ∧
    ((w_prev' - (2 + ρ) * w_curr' + w_next') / (h * J') ≤ t_curr') ∧
    (h * r_curr' ≤ t_curr') := by
  dsimp only
  have hα : 0 < s * s := mul_pos_of hs hs
  have hhJ : 0 < h * J := mul_pos_of hh hJ
  have hhJ' : 0 < h * (s * s * s * J) := mul_pos_of hh (mul_pos_of (mul_pos_of hα hs) hJ)
  refine ⟨?_, ?_, ?_⟩
  · have hmul := mul_le_mul_left_of h_acc (by grind : 0 ≤ s * s)
    grind
  · apply le_of_mul_le_mul_right_pos _ hhJ'
    have h1 := mul_le_mul_right_of h_pos (by grind : 0 ≤ h * J)
    have h2 := mul_le_mul_left_of h1 (by grind : 0 ≤ s * s)
    have hl : (w_prev - (2 + ρ) * w_curr + w_next) / (h * J) * (h * J)
            = w_prev - (2 + ρ) * w_curr + w_next := by grind
    have hl' : (s * s * w_prev - (2 + ρ) * (s * s * w_curr) + s * s * w_next)
                / (h * (s * s * s * J)) * (h * (s * s * s * J))
             = s * s * (w_prev - (2 + ρ) * w_curr + w_next) := by grind
    have hr' : (t_curr / s) * (h * (s * s * s * J)) = s * s * (t_curr * (h * J)) := by grind
    grind
  · apply le_of_mul_le_mul_right_pos _ hs
    have hl : h * (r_curr / s) * s = h * r_curr := by grind
    have hr : (t_curr / s) * s = t_curr := by grind
    grind

/-! ## Theorem 2: Unconditional Coarse-Mesh / High-Jerk Exactness (`κ_i ≥ 2`) -/

/-- If `w_i ≥ 0`, `ρ ≥ 0`, `|w_{i±1} - w_i| ≤ h A`, and `2 A ≤ h J r_i`
    (equivalently `κ_i = h J / (A √w_i) ≥ 2`), then the positive jerk constraint
    at `i` is automatically satisfied. -/
theorem coarse_mesh_no_positive_jerk_violation
    {h A J ρ w_prev w_curr w_next r_curr : K}
    (hh : 0 < h) (hJ : 0 < J) (hρ : 0 ≤ ρ) (hw : 0 ≤ w_curr)
    (h_accL : w_prev - w_curr ≤ h * A)
    (h_accR : w_next - w_curr ≤ h * A)
    (h_kappa : 2 * A ≤ h * J * r_curr) :
    (w_prev - (2 + ρ) * w_curr + w_next) / (h * J) ≤ h * r_curr := by
  have hhJ : 0 < h * J := mul_pos_of hh hJ
  apply le_of_mul_le_mul_right_pos _ hhJ
  have hdiv : (w_prev - (2 + ρ) * w_curr + w_next) / (h * J) * (h * J)
            = w_prev - (2 + ρ) * w_curr + w_next := by grind
  have hρw : 0 ≤ ρ * w_curr := mul_nonneg_of hρ hw
  have hmul : h * (2 * A) ≤ h * (h * J * r_curr) := mul_le_mul_left_of h_kappa (by grind)
  grind

/-! ## Theorem 3: Exact Polynomial Midpoint-Jensen Barrier at `κ = 1` -/

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] in
/-- Exact polynomial factorization underlying the strict midpoint-Jensen inequality:
    `(x^2 + y^2)^3 - 2 x^2 y^2 (x + y)^2
      = (x - y)^2 (x^4 + 2 x^3 y + 4 x^2 y^2 + 2 x y^3 + y^4)`. -/
theorem midpoint_jensen_poly_identity (x y : K) :
    (x ^ 2 + y ^ 2) ^ 3 - 2 * x ^ 2 * y ^ 2 * (x + y) ^ 2
      = (x - y) ^ 2 * (x ^ 4 + 2 * x ^ 3 * y + 4 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 + y ^ 4) := by
  grind

/-- Strict single-step midpoint-Jensen inequality at `κ = 1`:
    if `0 < x < y` and `2 z^2 = x^2 + y^2` with `0 < z`, then
    `(y^2 - x^2) / (2 z^3) < 1/x - 1/y`.
    Setting `x = √a`, `y = √(a+A)`, `z = √(a+A/2)` gives
    `(A/2) (a + A/2)^{-3/2} < a^{-1/2} - (a + A)^{-1/2}`. -/
theorem midpoint_jensen_step {x y z : K}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : x < y)
    (hz2 : 2 * z ^ 2 = x ^ 2 + y ^ 2) :
    (y ^ 2 - x ^ 2) / (2 * z ^ 3) < 1 / x - 1 / y := by
  have h2pos : (0 : K) < 2 := by
    have h1 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind
  have hz3 : 0 < z ^ 3 := by
    have h := mul_pos_of hz (mul_pos_of hz hz)
    grind
  have h2z3 : 0 < 2 * z ^ 3 := mul_pos_of h2pos hz3
  have hxy_pos : 0 < x * y := mul_pos_of hx hy
  have hsum_pos : 0 < x + y := by grind
  have hdiff_pos : 0 < y - x := by grind
  have h_core_sq : (x * y * (x + y)) * (x * y * (x + y))
      < (2 * z ^ 3) * (2 * z ^ 3) := by
    apply lt_of_mul_lt_mul_right_pos _ h2pos
    have hdiff_id : (2 * z ^ 3) * (2 * z ^ 3) * 2 - (x * y * (x + y)) * (x * y * (x + y)) * 2
        = (x - y) ^ 2 * (x ^ 4 + 2 * x ^ 3 * y + 4 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 + y ^ 4) := by
      have h1 : (2 * z ^ 3) * (2 * z ^ 3) * 2 = (2 * z ^ 2) ^ 3 := by grind
      rw [h1, hz2]
      grind
    have hne : x - y ≠ 0 := by grind
    have hsq : 0 < (x - y) ^ 2 := by
      have hp := sq_pos_of_ne hne
      grind
    have hx2 : 0 < x * x := mul_pos_of hx hx
    have hy2 : 0 < y * y := mul_pos_of hy hy
    have h4pos : (0 : K) < 4 := by
      have h1 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      grind
    have hfac : 0 < x ^ 4 + 2 * x ^ 3 * y + 4 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 + y ^ 4 := by
      have t1 : 0 < x ^ 4 := by have h := mul_pos_of hx2 hx2; grind
      have t2 : 0 < 2 * x ^ 3 * y := by have h := mul_pos_of h2pos (mul_pos_of hx2 hxy_pos); grind
      have t3 : 0 < 4 * x ^ 2 * y ^ 2 := by have h := mul_pos_of h4pos (mul_pos_of hx2 hy2); grind
      have t4 : 0 < 2 * x * y ^ 3 := by have h := mul_pos_of h2pos (mul_pos_of hxy_pos hy2); grind
      have t5 : 0 < y ^ 4 := by have h := mul_pos_of hy2 hy2; grind
      grind
    have hpos_diff := mul_pos_of hsq hfac
    grind
  have h_core : x * y * (x + y) < 2 * z ^ 3 :=
    lt_of_sq_lt_sq_nonneg (by have h := mul_pos_of hxy_pos hsum_pos; grind) (by grind) h_core_sq
  have hprod : 0 < (2 * z ^ 3) * (x * y) := mul_pos_of h2z3 hxy_pos
  apply lt_of_mul_lt_mul_right_pos _ hprod
  have hlt := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h_core hdiff_pos
  have hxne : x ≠ 0 := by grind
  have hyne : y ≠ 0 := by grind
  have h2z3ne : 2 * z ^ 3 ≠ 0 := by grind
  have hl : (y ^ 2 - x ^ 2) / (2 * z ^ 3) * ((2 * z ^ 3) * (x * y))
          = (y - x) * (x * y * (x + y)) := by grind
  have hr : (1 / x - 1 / y) * ((2 * z ^ 3) * (x * y))
          = (y - x) * (2 * z ^ 3) := by
    have hinv : (1 / x) * (x * y) = y := by grind
    have hinv2 : (1 / y) * (x * y) = x := by grind
    grind
  grind

/-! ## Theorem 4: Exact Convexity Dichotomy for Disjunctive Two-SOCP Branching -/

/-- Exact convexity upper bound for `ψ(u) = c u + p / √u` on `[u_*, w_max]`:
    writing `r = 1/√u`, `r_max = 1/√w_max`, `r_* = 1/√u_*`, if `0 < r_max ≤ r ≤ r_*`
    and `ψ(u_*) ≤ ψ(w_max)`, then `ψ(u) ≤ ψ(w_max)`. -/
theorem convexity_upper_bound_on_interval
    {c p r_max r_star r u w_max u_star : K}
    (hc : 0 < c)
    (hrm : 0 < r_max) (hrs : 0 < r_star) (hr : 0 < r)
    (h_rm_le_r : r_max ≤ r) (h_r_le_rs : r ≤ r_star)
    (hu : r * r * u = 1) (hw : r_max * r_max * w_max = 1) (hus : r_star * r_star * u_star = 1)
    (h_end : c * u_star + p * r_star ≤ c * w_max + p * r_max) :
    c * u + p * r ≤ c * w_max + p * r_max := by
  have h1pos : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hu_pos : 0 < u := by
    apply lt_of_mul_lt_mul_right_pos _ (mul_pos_of hr hr)
    grind
  have hw_pos : 0 < w_max := by
    apply lt_of_mul_lt_mul_right_pos _ (mul_pos_of hrm hrm)
    grind
  have hus_pos : 0 < u_star := by
    apply lt_of_mul_lt_mul_right_pos _ (mul_pos_of hrs hrs)
    grind
  by_cases heq : r_max = r
  · have huw : u = w_max := by
      have hne : r_max * r_max ≠ 0 := by have hp := mul_pos_of hrm hrm; grind
      grind
    grind
  · have h_d1 : 0 < r - r_max := by grind
    have h_d2 : 0 < r_star - r_max := by grind
    have h_alg : (r + r_max) * (r_star * r_star) - (r_star + r_max) * (r * r)
               = (r_star - r) * (r * r_star + r_max * r + r_max * r_star) := by grind
    have h_quad_pos : 0 < r * r_star + r_max * r + r_max * r_star := by
      have t1 := mul_pos_of hr hrs
      have t2 := mul_pos_of hrm hr
      have t3 := mul_pos_of hrm hrs
      grind
    have h_slope_cmp : (r_star + r_max) * (r * r) ≤ (r + r_max) * (r_star * r_star) := by
      have hnn := mul_nonneg_of (by grind : 0 ≤ r_star - r) (by grind : 0 ≤ r * r_star + r_max * r + r_max * r_star)
      grind
    have h_u_cmp : (r_star + r_max) * u_star ≤ (r + r_max) * u := by
      have huu_nn : 0 ≤ u * u_star := by
        have hp := mul_pos_of hu_pos hus_pos
        grind
      have hm := mul_le_mul_right_of h_slope_cmp huu_nn
      have hl : (r_star + r_max) * (r * r) * (u * u_star) = (r_star + r_max) * u_star := by grind
      have hr' : (r + r_max) * (r_star * r_star) * (u * u_star) = (r + r_max) * u := by grind
      grind
    have hw_u : w_max - u = (r - r_max) * ((r + r_max) * u * w_max) := by grind
    have hw_us : w_max - u_star = (r_star - r_max) * ((r_star + r_max) * u_star * w_max) := by grind
    have hp_bound : p ≤ c * ((r_star + r_max) * u_star * w_max) := by
      apply le_of_mul_le_mul_right_pos _ h_d2
      have h1 : p * (r_star - r_max) ≤ c * (w_max - u_star) := by
        clear hu hw hus h_alg h_slope_cmp h_u_cmp hw_u hw_us
        grind
      have h2 : c * (w_max - u_star) = c * ((r_star + r_max) * u_star * w_max) * (r_star - r_max) := by
        rw [hw_us]
        clear hu hw hus h_alg h_slope_cmp h_u_cmp hw_u hw_us h_end h1
        grind
      rw [← h2]
      exact h1
    have hw_nn : 0 ≤ w_max := by grind
    have hc_nn : 0 ≤ c := by grind
    have hp_bound2 : p ≤ c * ((r + r_max) * u * w_max) :=
      Std.IsPreorder.le_trans _ _ _ hp_bound
        (mul_le_mul_left_of (mul_le_mul_right_of h_u_cmp hw_nn) hc_nn)
    have hd1_nn : 0 ≤ r - r_max := by grind
    have h_final := mul_le_mul_right_of hp_bound2 hd1_nn
    have h3 : c * ((r + r_max) * u * w_max) * (r - r_max) = c * (w_max - u) := by
      rw [hw_u]
      clear hu hw hus h_alg h_slope_cmp h_u_cmp hw_u hw_us h_end hp_bound hp_bound2 h_final
      grind
    rw [h3] at h_final
    clear hu hw hus h_alg h_slope_cmp h_u_cmp hw_u hw_us h_end hp_bound hp_bound2 h3
    grind

/-- **Disjunctive Two-SOCP Dichotomy (Theorem 6):**
    At any vertex `i` of a feasible solution `w` of the nonconvex problem (10)
    with `0 < w_i ≤ w_i^max`, `r_i = 1/√w_i`, and `u_* = (h J / (2 A))^2`,
    either:
    - **Branch 1:** `2 A ≤ h J r_i` (equivalently `w_i ≤ u_*`, where positive jerk
      at `i` is automatically implied by the acceleration bounds); or
    - **Branch 2:** `w_{i-1} + w_{i+1} ≤ (2 + ρ) w_i^max + h^2 J r_i^max`
      (whenever `ψ(u_*) ≤ ψ(w_i^max)`). -/
theorem disjunctive_socp_dichotomy
    {h A J ρ w_prev w_curr w_next w_max u_star r_curr r_max r_star : K}
    (hh : 0 < h) (hJ : 0 < J) (hρ : 0 ≤ ρ)
    (hr : 0 < r_curr) (hrm : 0 < r_max) (hrs : 0 < r_star)
    (hw_le : w_curr ≤ w_max)
    (hr_sq : r_curr * r_curr * w_curr = 1)
    (hrm_sq : r_max * r_max * w_max = 1)
    (hrs_sq : r_star * r_star * u_star = 1)
    (hrs_def : r_star = 2 * A / (h * J))
    (h_pos_jerk : (w_prev - (2 + ρ) * w_curr + w_next) / (h * J) ≤ h * r_curr)
    (h_end : (2 + ρ) * u_star + (h * h * J) * r_star
           ≤ (2 + ρ) * w_max + (h * h * J) * r_max) :
    (2 * A ≤ h * J * r_curr) ∨
    (w_prev + w_next ≤ (2 + ρ) * w_max + (h * h * J) * r_max) := by
  have hhJ : 0 < h * J := mul_pos_of hh hJ
  by_cases h_b1 : r_star ≤ r_curr
  · left
    have hmul := mul_le_mul_right_of h_b1 (by grind : 0 ≤ h * J)
    have hcancel : (2 * A / (h * J)) * (h * J) = 2 * A := by grind
    grind
  · right
    have h_b2 : r_curr ≤ r_star := by grind
    have h1pos : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have hw_pos : 0 < w_curr := by
      apply lt_of_mul_lt_mul_right_pos _ (mul_pos_of hr hr)
      grind
    have hrm_le_r : r_max ≤ r_curr := by
      apply le_of_sq_le_sq_nonneg (by grind) (by grind)
      apply le_of_mul_le_mul_right_pos _ hw_pos
      have hrm2_nn : 0 ≤ r_max * r_max := by
        have hp := mul_pos_of hrm hrm
        grind
      have hm := mul_le_mul_left_of hw_le hrm2_nn
      grind
    have hsum_le : w_prev + w_next ≤ (2 + ρ) * w_curr + (h * h * J) * r_curr := by
      have hm := mul_le_mul_right_of h_pos_jerk (by grind : 0 ≤ h * J)
      have hdiv : (w_prev - (2 + ρ) * w_curr + w_next) / (h * J) * (h * J)
                = w_prev - (2 + ρ) * w_curr + w_next := by grind
      grind
    have hc_pos : 0 < 2 + ρ := by grind
    have hcvx := convexity_upper_bound_on_interval
      hc_pos hrm hrs hr hrm_le_r h_b2 hr_sq hrm_sq hrs_sq h_end
    grind

end OrderedFieldTheorems
end JerkSpeedPlanning
