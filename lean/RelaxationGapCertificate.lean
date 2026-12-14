/-!
# Certified Disproof of Consolini–Locatelli Conjecture 4.1 (`n = 77`, `A = 1`, `J = 9/5`)

This standalone Lean 4 file formally certifies that Conjecture 4.1 of
L. Consolini and M. Locatelli (*Is time-optimal speed planning under jerk
constraints a convex problem?*, Automatica, 2024; arXiv:2310.07583) is FALSE
for both the unperturbed discretization (`ρ = 0`) and every small regularization
`ρ ∈ [0, 1/250]`.

On an explicit 77-point symmetric rational instance (`h = 1`, `A = 1`, `J = 9/5`,
`w_0 = w_76 = 0`, valley `w_38^max = 1`, smooth 6-point parabolic cap of height
`18` flanking 16-step unit-slope ramps):

1. We define the explicit rational profile `wRel : Nat → K` (`wMax := wRel`)
   and epigraph vector `tRel : Nat → K`, and prove that `(wRel, tRel)` is
   feasible for the convex relaxation (13) for every `ρ ∈ [0, 1/250]` (every
   box bound, acceleration bound, positive/negative jerk bound, and epigraph
   bound verified).
2. We prove that `wRel` strictly violates the positive jerk constraint at the
   valley index `38` (1-indexed `39`):
   `(wRel 37 - (2 + ρ) * wRel 38 + wRel 39) / (9/5) > 1 = 1 / √(wRel 38)`.
3. We prove that for EVERY feasible solution `(w, r)` of the nonconvex problem
   (10) (where `r i > 0` and `(r i)^2 * w i = 1`, representing `r_i = 1 / √w_i`),
   the nonconvex objective strictly exceeds the relaxed objective by more than
   `1/500`:
   `sumLen (tRel ρ rRel) 1 75 + 1/500 < sumLen r 1 75`.
   Hence `G* ≤ g(tRel) < g(tRel) + 1/500 < F*`, certifying a strict macroscopic
   relaxation gap without relying on any numerical solver.

All proofs hold over any linearly ordered commutative field `K` (in particular
`ℝ`), using only Lean 4 core with no external dependencies.
-/

namespace JerkSpeedPlanningGap

section FieldAlgebra

variable {K : Type} [Lean.Grind.Field K]

/-- Canonical embedding of `Nat` into `K` via repeated addition of `1`. -/
def ofNatK (n : Nat) : K :=
  match n with
  | 0 => 0
  | m + 1 => ofNatK m + 1

private theorem ofNatK_add (a b : Nat) : ofNatK (K := K) (a + b) = ofNatK a + ofNatK b := by
  induction b with
  | zero => simp only [Nat.add_zero, ofNatK]; grind
  | succ m ih =>
    have hstep : a + (m + 1) = (a + m) + 1 := Nat.add_succ a m
    rw [hstep, ofNatK, ofNatK, ih]
    grind

private theorem ofNatK_mul (a b : Nat) : ofNatK (K := K) (a * b) = ofNatK a * ofNatK b := by
  induction b with
  | zero => simp only [Nat.mul_zero, ofNatK]; grind
  | succ m ih =>
    have hstep : a * (m + 1) = a * m + a := Nat.mul_succ a m
    rw [hstep, ofNatK_add, ofNatK, ih]
    grind

private theorem ofNatK_sub {a b : Nat} (h : b ≤ a) :
    ofNatK (K := K) (a - b) = ofNatK a - ofNatK b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hsub : b + d - b = d := by omega
  rw [hsub, ofNatK_add]
  grind

private theorem ofNatK_eq_lit_2 : ofNatK (K := K) 2 = 2 := by simp [ofNatK]; grind
private theorem ofNatK_eq_lit_18 : ofNatK (K := K) 18 = 18 := by simp [ofNatK]; grind
private theorem ofNatK_eq_lit_100 : ofNatK (K := K) 100 = 100 := by
  have h : 100 = 10 * 10 := by decide
  rw [h, ofNatK_mul]; simp [ofNatK]; grind
private theorem ofNatK_eq_lit_500 : ofNatK (K := K) 500 = 500 := by
  have h : 500 = 5 * 100 := by decide
  rw [h, ofNatK_mul, ofNatK_eq_lit_100]; simp [ofNatK]; grind
private theorem ofNatK_eq_lit_100000 : ofNatK (K := K) 100000 = 100000 := by
  have h : 100000 = 100 * 100 * 10 := by decide
  rw [h, ofNatK_mul, ofNatK_mul, ofNatK_eq_lit_100]; simp [ofNatK]; grind
private theorem ofNatK_eq_lit_5663 : ofNatK (K := K) 5663 = 5663 := by
  have h : 5663 = 56 * 100 + 63 := by decide
  have h56 : 56 = 7 * 8 := by decide
  have h63 : 63 = 7 * 9 := by decide
  rw [h, ofNatK_add, ofNatK_mul, ofNatK_eq_lit_100, h56, ofNatK_mul, h63, ofNatK_mul]
  simp [ofNatK]; grind

/-- Sum `f a + f (a+1) + ... + f (a + len - 1)`. -/
def sumLen (f : Nat → K) (a : Nat) : Nat → K
  | 0 => 0
  | len + 1 => sumLen f a len + f (a + len)

private theorem sumLen_add_split (f : Nat → K) (a n m : Nat) :
    sumLen f a (n + m) = sumLen f a n + sumLen f (a + n) m := by
  induction m with
  | zero => simp only [Nat.add_zero, sumLen]; grind
  | succ k ih =>
    have hstep : n + (k + 1) = (n + k) + 1 := Nat.add_succ n k
    rw [hstep, sumLen, sumLen, ih]
    have hidx : a + (n + k) = a + n + k := by omega
    rw [hidx]
    grind

private theorem sumLen_sub (f g : Nat → K) (a len : Nat) :
    sumLen f a len - sumLen g a len = sumLen (fun i => f i - g i) a len := by
  induction len with
  | zero => simp only [sumLen]; grind
  | succ k ih =>
    simp only [sumLen]
    rw [← ih]
    grind

private theorem sumLen_reverse (f : Nat → K) (a len : Nat) :
    sumLen f a len = sumLen (fun j => f (a + len - 1 - j)) 0 len := by
  induction len generalizing a with
  | zero => simp only [sumLen]
  | succ k ih =>
    have hleft : sumLen f a (k + 1) = f a + sumLen f (a + 1) k := by
      have h1 := sumLen_add_split f a 1 k
      have h1' : 1 + k = k + 1 := by omega
      rw [h1'] at h1
      have hbase : sumLen f a 1 = f a := by simp only [sumLen, Nat.add_zero]; grind
      rw [hbase] at h1
      exact h1
    rw [hleft, ih (a + 1)]
    simp only [sumLen, Nat.zero_add]
    have hlast : a + (k + 1) - 1 - k = a := by omega
    rw [hlast]
    have hstep : sumLen (fun j => f (a + 1 + k - 1 - j)) 0 k
               = sumLen (fun j => f (a + (k + 1) - 1 - j)) 0 k := by
      have heq : ∀ j, a + 1 + k - 1 - j = a + (k + 1) - 1 - j := by intro j; omega
      simp only [heq]
    rw [hstep]
    grind

/-- Half-profile `w_rel(0..38)` (0-indexed; valley at index `38`):
    - `0..17`: linear climb `0, 1, ..., 17`
    - `18..21`: smooth parabolic cap `53/3, 18, 18, 53/3` (constant curvature `-1/3`)
    - `22..38`: linear descending ramp `17, 16, ..., 2, 1`. -/
def wRelHalf (i : Nat) : K :=
  if i ≤ 17 then ofNatK i
  else if i = 18 then (53 : K) / 3
  else if i = 19 then 18
  else if i = 20 then 18
  else if i = 21 then (53 : K) / 3
  else if i ≤ 38 then ofNatK (39 - i)
  else 0

/-- Full symmetric 77-point speed-squared profile `wRel : Nat → K` (`wRel (76 - i) = wRel i`). -/
def wRel (i : Nat) : K :=
  if i ≤ 38 then wRelHalf i else wRelHalf (76 - i)

/-- Epigraph variable `tRel` for the convex relaxation (13) at `wRel`:
    equals `rRel i = 1/√(wRel i)` for every `i ≠ 38`, and `(2 - ρ) / (9/5)` at `i = 38`. -/
def tRel (ρ : K) (rRel : Nat → K) (i : Nat) : K :=
  if i = 38 then (2 - ρ) / ((9 : K) / 5) else rRel i

private theorem wRel_symm {i : Nat} (hi : i ≤ 76) : wRel (K := K) (76 - i) = wRel i := by
  unfold wRel
  by_cases h : i ≤ 38
  · by_cases h38 : i = 38
    · subst h38; simp
    · have hgt : ¬(76 - i ≤ 38) := by omega
      have hback : 76 - (76 - i) = i := by omega
      simp [h, hgt, hback]
  · have hle : 76 - i ≤ 38 := by omega
    simp [h, hle]

/-- Exact rational square-root lower/upper brackets `(L_j, U_j)` with common
    denominator `Q = 100000` for `j = 0..15` (`k = j + 1 = 1..16`). -/
private def lowerNum (j : Nat) : Nat :=
  match j with
  | 0  => 72509 | 1  => 58701 | 2  => 50623 | 3  => 45166
  | 4  => 41162 | 5  => 38063 | 6  => 35573 | 7  => 33516
  | 8  => 31778 | 9  => 30286 | 10 => 28986 | 11 => 27840
  | 12 => 26820 | 13 => 25904 | 14 => 25076 | _  => 24323

private def upperNum (j : Nat) : Nat :=
  match j with
  | 0  => 70711 | 1  => 57736 | 2  => 50001 | 3  => 44722
  | 4  => 40825 | 5  => 37797 | 6  => 35356 | 7  => 33334
  | 8  => 31623 | 9  => 30152 | 10 => 28868 | 11 => 27736
  | 12 => 26727 | 13 => 25820 | 14 => 25001 | _  => 24254

private def sumNatDiff : Nat → Nat
  | 0 => 0
  | n + 1 => sumNatDiff n + (lowerNum n - upperNum n)

private theorem bracket_diff_sum_nat : sumNatDiff 16 = 5663 := by decide

private theorem sumLen_ofNatK_diff (n : Nat) :
    sumLen (fun j => ofNatK (K := K) (lowerNum j - upperNum j)) 0 n
      = ofNatK (sumNatDiff n) := by
  induction n with
  | zero => simp only [sumLen, sumNatDiff, ofNatK]
  | succ m ih =>
    simp only [sumLen, sumNatDiff, Nat.zero_add, ofNatK_add]
    rw [ih]

private theorem decomp_75 (ρ : K) (r rRel : Nat → K) :
    let diff (i : Nat) : K := r i - tRel ρ rRel i
    let pairDiff (j : Nat) : K := (r (37 - j) + r (39 + j)) - (rRel (37 - j) + rRel (39 + j))
    sumLen r 1 75 - sumLen (tRel ρ rRel) 1 75
      = sumLen diff 1 21 + sumLen diff 55 21
        + (r 38 - tRel ρ rRel 38)
        + sumLen pairDiff 0 16 := by
  dsimp only
  let diff (i : Nat) : K := r i - tRel ρ rRel i
  let pairDiff (j : Nat) : K := (r (37 - j) + r (39 + j)) - (rRel (37 - j) + rRel (39 + j))
  rw [sumLen_sub]
  have s1 : sumLen diff 1 75 = sumLen diff 1 21 + sumLen diff 22 54 := sumLen_add_split diff 1 21 54
  have s2 : sumLen diff 22 54 = sumLen diff 22 16 + sumLen diff 38 38 := sumLen_add_split diff 22 16 38
  have s3 : sumLen diff 38 38 = sumLen diff 38 1 + sumLen diff 39 37 := sumLen_add_split diff 38 1 37
  have s4 : sumLen diff 39 37 = sumLen diff 39 16 + sumLen diff 55 21 := sumLen_add_split diff 39 16 21
  have h38 : sumLen diff 38 1 = r 38 - tRel ρ rRel 38 := by
    simp only [sumLen, diff, Nat.add_zero]; grind
  have hrev : sumLen diff 22 16 = sumLen (fun j => r (37 - j) - rRel (37 - j)) 0 16 := by
    rw [sumLen_reverse diff 22 16]
    have heq : ∀ n, n ≤ 16 →
        sumLen (fun j => diff (22 + 16 - 1 - j)) 0 n
          = sumLen (fun j => r (37 - j) - rRel (37 - j)) 0 n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hms
        simp only [sumLen, Nat.zero_add]
        rw [ih (by omega)]
        have hi : 22 + 16 - 1 - m = 37 - m := by omega
        have hne : 37 - m ≠ 38 := by omega
        simp only [diff, tRel, hi, hne, ite_false]
    exact heq 16 (Nat.le_refl 16)
  have hright : sumLen diff 39 16 = sumLen (fun j => r (39 + j) - rRel (39 + j)) 0 16 := by
    have heq : ∀ n, n ≤ 16 →
        sumLen diff 39 n = sumLen (fun j => r (39 + j) - rRel (39 + j)) 0 n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hms
        simp only [sumLen, Nat.zero_add]
        rw [ih (by omega)]
        have hne : 39 + m ≠ 38 := by omega
        simp only [diff, tRel, hne, ite_false]
    exact heq 16 (Nat.le_refl 16)
  have hpair_eq : sumLen (fun j => r (37 - j) - rRel (37 - j)) 0 16
                  + sumLen (fun j => r (39 + j) - rRel (39 + j)) 0 16
                = sumLen pairDiff 0 16 := by
    have hgen : ∀ n, sumLen (fun j => r (37 - j) - rRel (37 - j)) 0 n
                     + sumLen (fun j => r (39 + j) - rRel (39 + j)) 0 n
                   = sumLen pairDiff 0 n := by
      intro n
      induction n with
      | zero => simp only [sumLen]; grind
      | succ m ih =>
        simp only [sumLen, Nat.zero_add, pairDiff]
        rw [← ih]; grind
    exact hgen 16
  grind

end FieldAlgebra

section GapCertificate

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

/-! ## Elementary Ordered-Field Helpers -/

omit [Std.LawfulOrderLT K] in
private theorem one_pos : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one

omit [Std.LawfulOrderLT K] in
private theorem mul_pos_of {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha hb
  grind

private theorem mul_nonneg_of {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · grind
  · by_cases hb0 : b = 0
    · grind
    · have ha' : 0 < a := by grind
      have hb' : 0 < b := by grind
      have hp := mul_pos_of ha' hb'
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

private theorem le_of_sq_le_sq_nonneg {a b : K} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hba : b < a := by grind
    have ha_pos : 0 < a := by grind
    have h1 : b * b ≤ b * a := mul_le_mul_left_of (by grind) hb
    have h2 : b * a < a * a := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hba ha_pos
    grind

private theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK n := by
  induction n with
  | zero => simp only [ofNatK]; grind
  | succ m ih =>
    simp only [ofNatK]
    have h1 := one_pos (K := K)
    grind

private theorem ofNatK_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNatK n := by
  cases n with
  | zero => contradiction
  | succ m =>
    simp only [ofNatK]
    have h1 := one_pos (K := K)
    have hm := ofNatK_nonneg (K := K) m
    grind

private theorem ofNatK_le {a b : Nat} (h : a ≤ b) : ofNatK (K := K) a ≤ ofNatK b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ofNatK_add]
  have hd := ofNatK_nonneg (K := K) d
  grind

private theorem inv_sqrt_lower_bound {w r q : K}
    (hr : 0 < r) (hq : 0 ≤ q) (hrw : r * r * w = 1) (hqw : q * q * w ≤ 1) :
    q ≤ r := by
  have h1 := one_pos (K := K)
  have hw : 0 < w := by
    apply lt_of_mul_lt_mul_right_pos _ (mul_pos_of hr hr)
    grind
  apply le_of_sq_le_sq_nonneg hq (by grind)
  apply le_of_mul_le_mul_right_pos _ hw
  grind

private theorem inv_sqrt_upper_bound {w r q : K}
    (hr : 0 < r) (hq : 0 ≤ q) (hrw : r * r * w = 1) (hqw : 1 ≤ q * q * w) :
    r ≤ q := by
  have h1 := one_pos (K := K)
  have hw : 0 < w := by
    apply lt_of_mul_lt_mul_right_pos _ (mul_pos_of hr hr)
    grind
  apply le_of_sq_le_sq_nonneg (by grind) hq
  apply le_of_mul_le_mul_right_pos _ hw
  grind

private theorem inv_sqrt_antitone {w1 w2 r1 r2 : K}
    (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h1 : r1 * r1 * w1 = 1) (h2 : r2 * r2 * w2 = 1)
    (hle : w1 ≤ w2) : r2 ≤ r1 := by
  have h1pos := one_pos (K := K)
  have hw1 : 0 < w1 := by
    apply lt_of_mul_lt_mul_right_pos _ (mul_pos_of hr1 hr1)
    grind
  apply le_of_sq_le_sq_nonneg (by grind) (by grind)
  apply le_of_mul_le_mul_right_pos _ hw1
  have hr2_sq_nn : 0 ≤ r2 * r2 := by have hp := mul_pos_of hr2 hr2; grind
  have hm := mul_le_mul_left_of hle hr2_sq_nn
  grind

private theorem inv_sqrt_pair_jensen {a b c r_a r_b q : K}
    (hra : 0 < r_a) (hrb : 0 < r_b) (hq : 0 ≤ q)
    (ha : r_a * r_a * a = 1) (hb : r_b * r_b * b = 1)
    (hsum : a + b ≤ 2 * c) (hqc : q * q * c ≤ 1) :
    2 * q ≤ r_a + r_b := by
  have h1pos := one_pos (K := K)
  have ha_pos : 0 < a := by
    apply lt_of_mul_lt_mul_right_pos _ (mul_pos_of hra hra)
    grind
  have hb_pos : 0 < b := by
    apply lt_of_mul_lt_mul_right_pos _ (mul_pos_of hrb hrb)
    grind
  have hc_pos : 0 < c := by
    have h2 : (0 : K) < 2 := by grind
    apply lt_of_mul_lt_mul_right_pos _ h2
    grind
  have h_jensen_ab : 8 ≤ (r_a + r_b) * (r_a + r_b) * (a + b) := by
    have hra2 : 0 < r_a * r_a := mul_pos_of hra hra
    have hrb2 : 0 < r_b * r_b := mul_pos_of hrb hrb
    have hprod : 0 < (r_a * r_a) * (r_b * r_b) := mul_pos_of hra2 hrb2
    apply le_of_mul_le_mul_right_pos _ hprod
    have hid : (r_a + r_b) * (r_a + r_b) * (a + b) * ((r_a * r_a) * (r_b * r_b))
               - 8 * ((r_a * r_a) * (r_b * r_b))
             = (r_a - r_b) * (r_a - r_b) * (r_a * r_a + 4 * r_a * r_b + r_b * r_b) := by
      have hterm : (a + b) * ((r_a * r_a) * (r_b * r_b)) = r_b * r_b + r_a * r_a := by grind
      have hassoc : (r_a + r_b) * (r_a + r_b) * (a + b) * ((r_a * r_a) * (r_b * r_b))
                  = (r_a + r_b) * (r_a + r_b) * ((a + b) * ((r_a * r_a) * (r_b * r_b))) := by grind
      rw [hassoc, hterm]
      clear ha hb hsum hqc ha_pos hb_pos hc_pos hprod hassoc hterm
      grind
    have hsq_nn : 0 ≤ (r_a - r_b) * (r_a - r_b) := by
      by_cases h0 : 0 ≤ r_a - r_b
      · exact mul_nonneg_of h0 h0
      · have hneg : 0 ≤ -(r_a - r_b) := by grind
        have hp := mul_nonneg_of hneg hneg
        grind
    have hquad_nn : 0 ≤ r_a * r_a + 4 * r_a * r_b + r_b * r_b := by
      have h4 : (0 : K) < 4 := by grind
      have h4ab : 0 < 4 * r_a * r_b := mul_pos_of (mul_pos_of h4 hra) hrb
      grind
    have hnn := mul_nonneg_of hsq_nn hquad_nn
    grind
  have hsum_pos : 0 < r_a + r_b := by grind
  have hsum_sq_nn : 0 ≤ (r_a + r_b) * (r_a + r_b) := by
    have hp := mul_pos_of hsum_pos hsum_pos; grind
  have h1 := mul_le_mul_left_of hsum hsum_sq_nn
  have h2 : 8 ≤ (r_a + r_b) * (r_a + r_b) * (2 * c) := Std.IsPreorder.le_trans _ _ _ h_jensen_ab h1
  have h4_le : 4 ≤ (r_a + r_b) * (r_a + r_b) * c := by
    have h2pos : (0 : K) < 2 := by grind
    apply le_of_mul_le_mul_right_pos _ h2pos
    grind
  have h4_ge : (2 * q) * (2 * q) * c ≤ 4 := by
    have h4nn : (0 : K) ≤ 4 := by grind
    have hm := mul_le_mul_left_of hqc h4nn
    grind
  have hsq_le : (2 * q) * (2 * q) ≤ (r_a + r_b) * (r_a + r_b) := by
    apply le_of_mul_le_mul_right_pos _ hc_pos
    exact Std.IsPreorder.le_trans _ _ _ h4_ge h4_le
  exact le_of_sq_le_sq_nonneg (by grind) (by grind) hsq_le

private theorem sumLen_nonneg (f : Nat → K) (a len : Nat)
    (h : ∀ k, k < len → 0 ≤ f (a + k)) : 0 ≤ sumLen f a len := by
  induction len with
  | zero => simp only [sumLen]; grind
  | succ k ih =>
    simp only [sumLen]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (by omega)
    clear h ih
    grind

private theorem sumLen_le_sumLen (f g : Nat → K) (a len : Nat)
    (h : ∀ k, k < len → f (a + k) ≤ g (a + k)) : sumLen f a len ≤ sumLen g a len := by
  induction len with
  | zero => simp only [sumLen]; grind
  | succ k ih =>
    simp only [sumLen]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (by omega)
    clear h ih
    grind

/-! ## Part 1: Certified Feasibility of `(wRel, tRel)` for Relaxation (13) -/

private theorem wRelHalf_accel (i : Nat) (hi : i ≤ 37) :
    wRelHalf (K := K) (i + 1) - wRelHalf i ≤ 1 ∧
    wRelHalf (K := K) i - wRelHalf (i + 1) ≤ 1 := by
  have h1 := one_pos (K := K)
  by_cases h16 : i ≤ 16
  · have h17 : i ≤ 17 := by omega
    have h17' : i + 1 ≤ 17 := by omega
    simp only [wRelHalf, h17, h17', ite_true, ofNatK]
    grind
  · by_cases h17 : i = 17
    · subst h17
      simp only [wRelHalf]
      have hof17 : ofNatK (K := K) 17 = 17 := by
        have h18 := ofNatK_eq_lit_18 (K := K)
        have h17s : ofNatK (K := K) 17 + 1 = ofNatK 18 := rfl
        grind
      rw [hof17]; grind
    · by_cases h18 : i = 18
      · subst h18; simp only [wRelHalf]; grind
      · by_cases h19 : i = 19
        · subst h19; simp only [wRelHalf]; grind
        · by_cases h20 : i = 20
          · subst h20; simp only [wRelHalf]; grind
          · by_cases h21 : i = 21
            · subst h21
              simp only [wRelHalf]
              have hof17 : ofNatK (K := K) 17 = 17 := by
                have h18 := ofNatK_eq_lit_18 (K := K)
                have h17s : ofNatK (K := K) 17 + 1 = ofNatK 18 := rfl
                grind
              have hsub : 39 - 22 = 17 := by decide
              rw [hsub, hof17]; grind
            · have hc1 : ¬(i ≤ 17) := by omega
              have hc2 : ¬(i + 1 ≤ 17) := by omega
              have hc3 : i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 21 := by omega
              have hc4 : i + 1 ≠ 18 ∧ i + 1 ≠ 19 ∧ i + 1 ≠ 20 ∧ i + 1 ≠ 21 := by omega
              have hc5 : i ≤ 38 := by omega
              have hc6 : i + 1 ≤ 38 := by omega
              simp only [wRelHalf, hc1, hc2, hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2,
                hc4.1, hc4.2.1, hc4.2.2.1, hc4.2.2.2, hc5, hc6, ite_false, ite_true]
              have hstep : 39 - i = (39 - (i + 1)) + 1 := by omega
              rw [hstep, ofNatK]
              grind

/-- Exact acceleration feasibility: `|wRel (i+1) - wRel i| ≤ 1` for EVERY `i ∈ {0..75}`. -/
theorem wRel_accel_feasible (i : Nat) (hi : i ≤ 75) :
    wRel (K := K) (i + 1) - wRel i ≤ 1 ∧
    wRel (K := K) i - wRel (i + 1) ≤ 1 := by
  by_cases h37 : i ≤ 37
  · have h1 : i ≤ 38 := by omega
    have h2 : i + 1 ≤ 38 := by omega
    simp only [wRel, h1, h2, ite_true]
    exact wRelHalf_accel i h37
  · have hj : 75 - i ≤ 37 := by omega
    have hs1 : wRel (K := K) i = wRel (76 - i) := (wRel_symm (by omega)).symm
    have hs2 : wRel (K := K) (i + 1) = wRel (75 - i) := by
      have h := wRel_symm (K := K) (i := i + 1) (by omega)
      have hsub : 76 - (i + 1) = 75 - i := by omega
      rw [hsub] at h
      exact h.symm
    rw [hs1, hs2]
    have hsub2 : 76 - i = (75 - i) + 1 := by omega
    rw [hsub2]
    have hle1 : 75 - i ≤ 38 := by omega
    have hle2 : (75 - i) + 1 ≤ 38 := by omega
    simp only [wRel, hle1, hle2, ite_true]
    have hacc := wRelHalf_accel (K := K) (75 - i) hj
    exact ⟨hacc.2, hacc.1⟩

private theorem wRelHalf_second_diff (i : Nat) (hi1 : 1 ≤ i) (hi2 : i ≤ 37) :
    wRelHalf (K := K) i ≤ 18 ∧
    (wRelHalf (K := K) (i - 1) - 2 * wRelHalf i + wRelHalf (i + 1) = 0 ∨
     wRelHalf (K := K) (i - 1) - 2 * wRelHalf i + wRelHalf (i + 1) = -((1 : K) / 3)) := by
  have h1 := one_pos (K := K)
  have hof16 : ofNatK (K := K) 16 = 16 := by
    have h18 := ofNatK_eq_lit_18 (K := K)
    have s1 : ofNatK (K := K) 16 + 1 + 1 = ofNatK 18 := rfl
    grind
  have hof17 : ofNatK (K := K) 17 = 17 := by
    have h18 := ofNatK_eq_lit_18 (K := K)
    have s1 : ofNatK (K := K) 17 + 1 = ofNatK 18 := rfl
    grind
  by_cases h16 : i ≤ 16
  · have hle : ofNatK (K := K) i ≤ 18 := by
      rw [← ofNatK_eq_lit_18]; exact ofNatK_le (by omega)
    have ha : i - 1 ≤ 17 := by omega
    have hb : i ≤ 17 := by omega
    have hc : i + 1 ≤ 17 := by omega
    simp only [wRelHalf, ha, hb, hc, ite_true]
    have hstep1 : i = (i - 1) + 1 := by omega
    have hstep2 : i + 1 = (i - 1) + 2 := by omega
    refine ⟨hle, Or.inl ?_⟩
    rw [hstep2, hstep1]; simp only [ofNatK]; grind
  · by_cases h17 : i = 17
    · subst h17; simp only [wRelHalf, hof16, hof17]; exact ⟨by grind, Or.inr (by grind)⟩
    · by_cases h18 : i = 18
      · subst h18; simp only [wRelHalf, hof17]; exact ⟨by grind, Or.inr (by grind)⟩
      · by_cases h19 : i = 19
        · subst h19; simp only [wRelHalf]; exact ⟨by grind, Or.inr (by grind)⟩
        · by_cases h20 : i = 20
          · subst h20; simp only [wRelHalf]; exact ⟨by grind, Or.inr (by grind)⟩
          · by_cases h21 : i = 21
            · subst h21
              simp only [wRelHalf]
              have hsub : 39 - 22 = 17 := by decide
              rw [hsub, hof17]
              exact ⟨by grind, Or.inr (by grind)⟩
            · by_cases h22 : i = 22
              · subst h22
                simp only [wRelHalf]
                have s1 : 39 - 22 = 17 := by decide
                have s2 : 39 - 23 = 16 := by decide
                rw [s1, s2, hof16, hof17]
                exact ⟨by grind, Or.inr (by grind)⟩
              · have c1 : ¬(i - 1 ≤ 17) ∧ i - 1 ≠ 18 ∧ i - 1 ≠ 19 ∧ i - 1 ≠ 20 ∧ i - 1 ≠ 21 ∧ i - 1 ≤ 38 := by omega
                have c2 : ¬(i ≤ 17) ∧ i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 21 ∧ i ≤ 38 := by omega
                have c3 : ¬(i + 1 ≤ 17) ∧ i + 1 ≠ 18 ∧ i + 1 ≠ 19 ∧ i + 1 ≠ 20 ∧ i + 1 ≠ 21 ∧ i + 1 ≤ 38 := by omega
                simp only [wRelHalf, c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2.1, c1.2.2.2.2.2,
                  c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2.1, c2.2.2.2.2.2,
                  c3.1, c3.2.1, c3.2.2.1, c3.2.2.2.1, c3.2.2.2.2.1, c3.2.2.2.2.2,
                  ite_false, ite_true]
                have hle : ofNatK (K := K) (39 - i) ≤ 18 := by
                  rw [← ofNatK_eq_lit_18]; exact ofNatK_le (by omega)
                have hstep1 : 39 - i = (39 - (i + 1)) + 1 := by omega
                have hstep2 : 39 - (i - 1) = (39 - (i + 1)) + 2 := by omega
                refine ⟨hle, Or.inl ?_⟩
                rw [hstep2, hstep1]; simp only [ofNatK]; grind

private theorem jerk_bound_from_d2 {ρ wi d2 ri : K}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ (1 : K) / 250)
    (hwi_le : wi ≤ 18) (hri_pos : 0 < ri) (hri_sq : ri * ri * wi = 1)
    (hd2 : d2 = 0 ∨ d2 = -((1 : K) / 3)) :
    (d2 - ρ * wi) / ((9 : K) / 5) ≤ ri ∧ -((d2 - ρ * wi) / ((9 : K) / 5)) ≤ ri := by
  have h1 := one_pos (K := K)
  have hJ : (0 : K) < (9 : K) / 5 := by
    apply lt_of_mul_lt_mul_right_pos _ (by grind : (0 : K) < 5); grind
  have hwi_pos : 0 < wi := by
    apply lt_of_mul_lt_mul_right_pos _ (mul_pos_of hri_pos hri_pos); grind
  have hq_nn : (0 : K) ≤ (152 : K) / 675 := by
    apply le_of_mul_le_mul_right_pos _ (by grind : (0 : K) < 675); grind
  have hq_sq_le : ((152 : K) / 675) * ((152 : K) / 675) * wi ≤ 1 := by
    have h18 := mul_le_mul_left_of hwi_le (mul_nonneg_of hq_nn hq_nn)
    have hconst : ((152 : K) / 675) * ((152 : K) / 675) * 18 ≤ 1 := by
      have hd : (0 : K) < 675 * 675 := mul_pos_of (by grind) (by grind)
      apply le_of_mul_le_mul_right_pos _ hd; grind
    exact Std.IsPreorder.le_trans _ _ _ h18 hconst
  have h_r_lb : (152 : K) / 675 ≤ ri := inv_sqrt_lower_bound hri_pos hq_nn hri_sq hq_sq_le
  have h_ρw_lb : 0 ≤ ρ * wi := mul_nonneg_of hρ0 (by grind)
  have h_ρw_ub : ρ * wi ≤ (1 : K) / 250 * 18 := by
    have h1' := mul_le_mul_right_of hρ1 (by grind : 0 ≤ wi)
    have h250nn : (0 : K) ≤ (1 : K) / 250 := by
      apply le_of_mul_le_mul_right_pos _ (by grind : (0 : K) < 250); grind
    exact Std.IsPreorder.le_trans _ _ _ h1' (mul_le_mul_left_of hwi_le h250nn)
  have hJr : (152 : K) / 375 ≤ ((9 : K) / 5) * ri := by
    have hm := mul_le_mul_left_of h_r_lb (by grind : 0 ≤ (9 : K) / 5)
    have hconst : (152 : K) / 375 = ((9 : K) / 5) * ((152 : K) / 675) := by grind
    grind
  constructor
  · apply le_of_mul_le_mul_right_pos _ hJ
    have hdiv : (d2 - ρ * wi) / ((9 : K) / 5) * ((9 : K) / 5) = d2 - ρ * wi := by grind
    rcases hd2 with h0 | h3 <;> grind
  · apply le_of_mul_le_mul_right_pos _ hJ
    have hdiv : -((d2 - ρ * wi) / ((9 : K) / 5)) * ((9 : K) / 5) = -d2 + ρ * wi := by grind
    rcases hd2 with h0 | h3 <;> grind

/-- Second-difference feasibility at EVERY non-valley interior index `i ∈ {1..75} \ {38}`
    and EVERY `ρ ∈ [0, 1/250]`. -/
theorem wRel_nonvalley_jerk_feasible
    {ρ : K} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ (1 : K) / 250)
    {rRel : Nat → K}
    (hr_pos : ∀ i, 1 ≤ i → i ≤ 75 → 0 < rRel i)
    (hr_sq : ∀ i, 1 ≤ i → i ≤ 75 → rRel i * rRel i * wRel i = 1)
    (i : Nat) (hi1 : 1 ≤ i) (hi2 : i ≤ 75) (hne : i ≠ 38) :
    let J : K := (9 : K) / 5
    let Δ := (wRel (i - 1) - (2 + ρ) * wRel i + wRel (i + 1)) / J
    Δ ≤ rRel i ∧ -Δ ≤ rRel i := by
  dsimp only
  have h_bound_w : wRel (K := K) i ≤ 18 ∧
      (wRel (K := K) (i - 1) - 2 * wRel i + wRel (i + 1) = 0 ∨
       wRel (K := K) (i - 1) - 2 * wRel i + wRel (i + 1) = -((1 : K) / 3)) := by
    by_cases hlt : i ≤ 37
    · have a1 : i - 1 ≤ 38 := by omega
      have a2 : i ≤ 38 := by omega
      have a3 : i + 1 ≤ 38 := by omega
      simp only [wRel, a1, a2, a3, ite_true]
      exact wRelHalf_second_diff i hi1 hlt
    · have hj1 : 1 ≤ 76 - i := by omega
      have hj2 : 76 - i ≤ 37 := by omega
      have hs0 : wRel (K := K) i = wRel (76 - i) := (wRel_symm (by omega)).symm
      have hsL : wRel (K := K) (i - 1) = wRel ((76 - i) + 1) := by
        have h := wRel_symm (K := K) (i := i - 1) (by omega)
        have hsub : 76 - (i - 1) = (76 - i) + 1 := by omega
        rw [hsub] at h; exact h.symm
      have hsR : wRel (K := K) (i + 1) = wRel ((76 - i) - 1) := by
        have h := wRel_symm (K := K) (i := i + 1) (by omega)
        have hsub : 76 - (i + 1) = (76 - i) - 1 := by omega
        rw [hsub] at h; exact h.symm
      rw [hs0, hsL, hsR]
      have a1 : (76 - i) - 1 ≤ 38 := by omega
      have a2 : 76 - i ≤ 38 := by omega
      have a3 : (76 - i) + 1 ≤ 38 := by omega
      simp only [wRel, a1, a2, a3, ite_true]
      have hsd := wRelHalf_second_diff (K := K) (76 - i) hj1 hj2
      refine ⟨hsd.1, ?_⟩
      clear hr_pos hr_sq
      rcases hsd.2 with h0 | h3
      · left; grind
      · right; grind
  have hmain := jerk_bound_from_d2 hρ0 hρ1 h_bound_w.1 (hr_pos i hi1 hi2) (hr_sq i hi1 hi2) h_bound_w.2
  have heq : wRel (K := K) (i - 1) - (2 + ρ) * wRel i + wRel (i + 1)
           = (wRel (i - 1) - 2 * wRel i + wRel (i + 1)) - ρ * wRel i := by
    clear hr_pos hr_sq h_bound_w hmain; grind
  rw [heq]
  exact hmain

/-- At the valley index `38` (1-indexed `39`), `wRel` strictly violates the positive
    jerk constraint for every `ρ ∈ [0, 1/250]`, and `tRel 38 = (2 - ρ) / (9/5) > 1 = rRel 38`. -/
theorem wRel_valley_strict_violation
    {ρ : K} (_hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ (1 : K) / 250)
    {rRel : Nat → K} (hr38_pos : 0 < rRel 38)
    (hr38_sq : rRel 38 * rRel 38 * wRel 38 = 1) :
    let J : K := (9 : K) / 5
    let Δ38 := (wRel 37 - (2 + ρ) * wRel 38 + wRel 39) / J
    rRel 38 = 1 ∧ Δ38 = tRel ρ rRel 38 ∧ rRel 38 < Δ38 ∧ -Δ38 ≤ tRel ρ rRel 38 := by
  dsimp only
  have h1 := one_pos (K := K)
  have hw37 : wRel (K := K) 37 = 2 := by
    simp only [wRel, wRelHalf]; exact ofNatK_eq_lit_2
  have hw38 : wRel (K := K) 38 = 1 := by
    simp only [wRel, wRelHalf, ofNatK]; grind
  have hw39 : wRel (K := K) 39 = 2 := by
    have h := wRel_symm (K := K) (i := 37) (by omega)
    exact Eq.trans h hw37
  have hr38_eq : rRel 38 = 1 := by
    rw [hw38] at hr38_sq
    have hle1 := le_of_sq_le_sq_nonneg (by grind) (by grind) (by grind : rRel 38 * rRel 38 ≤ 1 * 1)
    have hge1 := le_of_sq_le_sq_nonneg (by grind) (by grind) (by grind : 1 * 1 ≤ rRel 38 * rRel 38)
    grind
  have ht38 : tRel ρ rRel 38 = (2 - ρ) / ((9 : K) / 5) := by simp only [tRel, ite_true]
  have hJ : (0 : K) < (9 : K) / 5 := by
    apply lt_of_mul_lt_mul_right_pos _ (by grind : (0 : K) < 5); grind
  refine ⟨hr38_eq, ?_, ?_, ?_⟩
  · rw [hw37, hw38, hw39, ht38]; grind
  · rw [hw37, hw38, hw39, hr38_eq]
    apply lt_of_mul_lt_mul_right_pos _ hJ; grind
  · rw [hw37, hw38, hw39, ht38]
    apply le_of_mul_le_mul_right_pos _ hJ; grind

/-! ## Part 2: Certified Strict Global Value Gap `g(tRel) + 1/500 < f(w)` -/

private theorem lower_bracket_nat (j : Nat) (hj : j < 16) :
    lowerNum j * lowerNum j * (500 * (j + 1) + 451) ≤ 500 * 100000 * 100000 := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

private theorem upper_bracket_nat (j : Nat) (hj : j < 16) :
    100000 * 100000 ≤ upperNum j * upperNum j * (j + 2) := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

private theorem lower_ge_upper_nat (j : Nat) (hj : j < 16) : upperNum j ≤ lowerNum j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

private theorem lower_bracket_K (j : Nat) (hj : j < 16) :
    let q : K := ofNatK (lowerNum j) / 100000
    let c : K := ofNatK (j + 1) + (451 : K) / 500
    0 ≤ q ∧ q * q * c ≤ 1 := by
  dsimp only
  have h1 := one_pos (K := K)
  have hQ : (0 : K) < 100000 := by rw [← ofNatK_eq_lit_100000]; exact ofNatK_pos (by decide)
  have h500 : (0 : K) < 500 := by rw [← ofNatK_eq_lit_500]; exact ofNatK_pos (by decide)
  have hLnn : (0 : K) ≤ ofNatK (lowerNum j) := ofNatK_nonneg _
  constructor
  · apply le_of_mul_le_mul_right_pos _ hQ; grind
  · have hnat : ofNatK (K := K) (lowerNum j * lowerNum j * (500 * (j + 1) + 451))
              ≤ ofNatK (500 * 100000 * 100000) := ofNatK_le (lower_bracket_nat j hj)
    have h451 : ofNatK (K := K) 451 = 451 := by
      have h : 451 = 4 * 100 + 51 := by decide
      have h51 : 51 = 5 * 10 + 1 := by decide
      rw [h, ofNatK_add, ofNatK_mul, ofNatK_eq_lit_100, h51, ofNatK_add, ofNatK_mul]
      simp [ofNatK]; grind
    simp only [ofNatK_mul, ofNatK_add, ofNatK_eq_lit_500, ofNatK_eq_lit_100000, h451] at hnat
    have hden : (0 : K) < 500 * 100000 * 100000 := mul_pos_of (mul_pos_of h500 hQ) hQ
    apply le_of_mul_le_mul_right_pos _ hden
    rw [ofNatK_add j 1]
    grind

private theorem upper_bracket_K (j : Nat) (hj : j < 16) :
    let q : K := ofNatK (upperNum j) / 100000
    let b : K := ofNatK (j + 2)
    0 ≤ q ∧ 1 ≤ q * q * b := by
  dsimp only
  have h1 := one_pos (K := K)
  have hQ : (0 : K) < 100000 := by rw [← ofNatK_eq_lit_100000]; exact ofNatK_pos (by decide)
  have hUnn : (0 : K) ≤ ofNatK (upperNum j) := ofNatK_nonneg _
  constructor
  · apply le_of_mul_le_mul_right_pos _ hQ; grind
  · have hnat : ofNatK (K := K) (100000 * 100000)
              ≤ ofNatK (upperNum j * upperNum j * (j + 2)) := ofNatK_le (upper_bracket_nat j hj)
    simp only [ofNatK_mul, ofNatK_eq_lit_100000] at hnat
    have hden : (0 : K) < 100000 * 100000 := mul_pos_of hQ hQ
    apply le_of_mul_le_mul_right_pos _ hden
    grind

private theorem valley_case2_sum_bound
    {ρ w37 w38 w39 r38 : K}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ (1 : K) / 250)
    (hr_ge1 : 1 ≤ r38) (hr_le : r38 ≤ (10 : K) / 9)
    (hr_sq : r38 * r38 * w38 = 1)
    (h_pos_jerk : (w37 - (2 + ρ) * w38 + w39) / ((9 : K) / 5) ≤ r38) :
    w37 + w39 ≤ 2 * (1 + (451 : K) / 500) := by
  have h1 := one_pos (K := K)
  have hJ : (0 : K) < (9 : K) / 5 := by
    apply lt_of_mul_lt_mul_right_pos _ (by grind : (0 : K) < 5); grind
  have hsum : w37 + w39 ≤ (2 + ρ) * w38 + ((9 : K) / 5) * r38 := by
    have hm := mul_le_mul_right_of h_pos_jerk (by grind : 0 ≤ (9 : K) / 5)
    have hdiv : (w37 - (2 + ρ) * w38 + w39) / ((9 : K) / 5) * ((9 : K) / 5)
              = w37 - (2 + ρ) * w38 + w39 := by grind
    grind
  have hr_pos : 0 < r38 := by grind
  have hr2_pos : 0 < 5 * (r38 * r38) := mul_pos_of (by grind) (mul_pos_of hr_pos hr_pos)
  have h109_nn : (0 : K) ≤ (10 : K) / 9 := by
    apply le_of_mul_le_mul_right_pos _ (by grind : (0 : K) < 9); grind
  have hcvx : (2 + ρ) * w38 + ((9 : K) / 5) * r38 ≤ (2 + ρ) + (9 : K) / 5 := by
    apply le_of_mul_le_mul_right_pos _ hr2_pos
    have hid : ((2 + ρ) + (9 : K) / 5) * (5 * (r38 * r38))
               - ((2 + ρ) * w38 + ((9 : K) / 5) * r38) * (5 * (r38 * r38))
             = (r38 - 1) * (5 * (2 + ρ) * (r38 + 1) - 9 * (r38 * r38)) := by
      clear hρ0 hρ1 hr_ge1 hr_le h_pos_jerk hsum hr_pos hr2_pos h109_nn; grind
    have hr2_ub : r38 * r38 ≤ ((10 : K) / 9) * ((10 : K) / 9) := by
      have h1' := mul_le_mul_left_of hr_le (by grind : 0 ≤ r38)
      have h2' := mul_le_mul_right_of hr_le h109_nn
      exact Std.IsPreorder.le_trans _ _ _ h1' h2'
    have h9r2 : 9 * (r38 * r38) ≤ 9 * (((10 : K) / 9) * ((10 : K) / 9)) :=
      mul_le_mul_left_of hr2_ub (by grind)
    have hlin : (20 : K) ≤ 5 * (2 + ρ) * (r38 + 1) := by
      have h52 : (10 : K) ≤ 5 * (2 + ρ) := by grind
      have h1' := mul_le_mul_right_of h52 (by grind : 0 ≤ r38 + 1)
      exact Std.IsPreorder.le_trans _ _ _ (by grind : (20 : K) ≤ 10 * (r38 + 1)) h1'
    have h100 : 9 * (((10 : K) / 9) * ((10 : K) / 9)) ≤ 20 := by
      apply le_of_mul_le_mul_right_pos _ (by grind : (0 : K) < 9); grind
    have hfac_nn : 0 ≤ 5 * (2 + ρ) * (r38 + 1) - 9 * (r38 * r38) := by
      clear hr_sq h_pos_jerk hsum hid hr2_ub; grind
    have hprod_nn := mul_nonneg_of (by grind : 0 ≤ r38 - 1) hfac_nn
    clear hr_sq h_pos_jerk hsum hr2_ub h9r2 hlin h100 hfac_nn; grind
  have hfinal : (2 + ρ) + (9 : K) / 5 ≤ 2 * (1 + (451 : K) / 500) := by
    have h500 : (0 : K) < 500 := by rw [← ofNatK_eq_lit_500]; exact ofNatK_pos (by decide)
    apply le_of_mul_le_mul_right_pos _ h500
    clear hr_sq h_pos_jerk hsum hcvx; grind
  exact Std.IsPreorder.le_trans _ _ _ hsum (Std.IsPreorder.le_trans _ _ _ hcvx hfinal)

private theorem combine_gap {sumR sumT outL outR vR vT pairs gap : K}
    (h_decomp : sumR - sumT = outL + outR + (vR - vT) + pairs)
    (hoL : 0 ≤ outL) (hoR : 0 ≤ outR) (hmid : gap < (vR - vT) + pairs) :
    sumT + gap < sumR := by
  grind

private theorem case1_w38_bound {w38 r38 : K}
    (hr38_pos : 0 < r38) (hr38_sq : r38 * r38 * w38 = 1) (hcase : (10 : K) / 9 ≤ r38) :
    w38 ≤ (81 : K) / 100 := by
  have h1 := one_pos (K := K)
  have h100 : (0 : K) < 100 := by rw [← ofNatK_eq_lit_100]; exact ofNatK_pos (by decide)
  have h109 : (0 : K) ≤ (10 : K) / 9 := by
    apply le_of_mul_le_mul_right_pos _ (by grind : (0 : K) < 9); grind
  have hsq : ((10 : K) / 9) * ((10 : K) / 9) ≤ r38 * r38 :=
    Std.IsPreorder.le_trans _ _ _ (mul_le_mul_left_of hcase h109)
      (mul_le_mul_right_of hcase (by grind))
  have hw38_pos : 0 < w38 := by
    apply lt_of_mul_lt_mul_right_pos _ (mul_pos_of hr38_pos hr38_pos); grind
  have hm := mul_le_mul_right_of hsq (by grind : 0 ≤ w38)
  apply le_of_mul_le_mul_right_pos _ h100
  grind

private theorem case1_pair0_bound {w37 w39 r37 r39 rRel37 rRel39 : K}
    (hr37_pos : 0 < r37) (hr39_pos : 0 < r39)
    (hr37_sq : r37 * r37 * w37 = 1) (hr39_sq : r39 * r39 * w39 = 1)
    (hRel37_pos : 0 < rRel37) (hRel39_pos : 0 < rRel39)
    (hRel37_sq : rRel37 * rRel37 * 2 = 1) (hRel39_sq : rRel39 * rRel39 * 2 = 1)
    (hw37_39 : w37 + w39 ≤ 2 * ((181 : K) / 100)) :
    (6 : K) / 100 ≤ (r37 + r39) - (rRel37 + rRel39) := by
  have h1 := one_pos (K := K)
  have h100 : (0 : K) < 100 := by rw [← ofNatK_eq_lit_100]; exact ofNatK_pos (by decide)
  have hqL_nn : (0 : K) ≤ (74 : K) / 100 := by apply le_of_mul_le_mul_right_pos _ h100; grind
  have hqL_sq : ((74 : K) / 100) * ((74 : K) / 100) * ((181 : K) / 100) ≤ 1 := by
    have hd : (0 : K) < 100 * 100 * 100 := mul_pos_of (mul_pos_of h100 h100) h100
    apply le_of_mul_le_mul_right_pos _ hd; grind
  have hjen0 := inv_sqrt_pair_jensen hr37_pos hr39_pos hqL_nn hr37_sq hr39_sq hw37_39 hqL_sq
  have hqU_nn : (0 : K) ≤ (71 : K) / 100 := by apply le_of_mul_le_mul_right_pos _ h100; grind
  have hqU_sq : 1 ≤ ((71 : K) / 100) * ((71 : K) / 100) * 2 := by
    apply le_of_mul_le_mul_right_pos _ (mul_pos_of h100 h100); grind
  have h37_ub : rRel37 ≤ (71 : K) / 100 := inv_sqrt_upper_bound hRel37_pos hqU_nn hRel37_sq hqU_sq
  have h39_ub : rRel39 ≤ (71 : K) / 100 := inv_sqrt_upper_bound hRel39_pos hqU_nn hRel39_sq hqU_sq
  clear hr37_sq hr39_sq hRel37_sq hRel39_sq hw37_39 hqL_sq hqU_sq
  grind

/-- **MAIN THEOREM (Certified Strict Relaxation Gap — Disproof of Conjecture 4.1):**
    For EVERY `ρ ∈ [0, 1/250]` (including `ρ = 0`), EVERY valid square-root
    witness `rRel` for `wRel`, and EVERY feasible solution `(w, r)` of the
    nonconvex problem (10) with `wMax = wRel`, `h = 1`, `A = 1`, `J = 9/5`,
    the nonconvex objective strictly exceeds the relaxed objective by more than
    `1/500`:
    `sumLen (tRel ρ rRel) 1 75 + 1/500 < sumLen r 1 75`. -/
theorem consolini_locatelli_conjecture_4_1_disproved
    {ρ : K} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ (1 : K) / 250)
    (rRel : Nat → K)
    (hrRel_pos : ∀ i, 1 ≤ i → i ≤ 75 → 0 < rRel i)
    (hrRel_sq : ∀ i, 1 ≤ i → i ≤ 75 → rRel i * rRel i * wRel i = 1)
    (w r : Nat → K)
    (hw_ub : ∀ i, i ≤ 76 → w i ≤ wRel i)
    (hr_pos : ∀ i, 1 ≤ i → i ≤ 75 → 0 < r i)
    (hr_sq : ∀ i, 1 ≤ i → i ≤ 75 → r i * r i * w i = 1)
    (hw_acc : ∀ i, i ≤ 75 → w (i + 1) - w i ≤ 1 ∧ w i - w (i + 1) ≤ 1)
    (hw_jerk38 : (w 37 - (2 + ρ) * w 38 + w 39) / ((9 : K) / 5) ≤ r 38) :
    sumLen (tRel ρ rRel) 1 75 + (1 : K) / 500 < sumLen r 1 75 := by
  have h1 := one_pos (K := K)
  let diff (i : Nat) : K := r i - tRel ρ rRel i
  let pairDiff (j : Nat) : K := (r (37 - j) + r (39 + j)) - (rRel (37 - j) + rRel (39 + j))
  have h_decomp := decomp_75 ρ r rRel
  have h_outerL_nn : 0 ≤ sumLen diff 1 21 := by
    apply sumLen_nonneg
    intro k hk
    have hne : 1 + k ≠ 38 := by omega
    simp only [diff, tRel, hne, ite_false]
    have hle := inv_sqrt_antitone (hr_pos (1 + k) (by omega) (by omega))
                  (hrRel_pos (1 + k) (by omega) (by omega))
                  (hr_sq (1 + k) (by omega) (by omega))
                  (hrRel_sq (1 + k) (by omega) (by omega))
                  (hw_ub (1 + k) (by omega))
    clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp
    grind
  have h_outerR_nn : 0 ≤ sumLen diff 55 21 := by
    apply sumLen_nonneg
    intro k hk
    have hne : 55 + k ≠ 38 := by omega
    simp only [diff, tRel, hne, ite_false]
    have hle := inv_sqrt_antitone (hr_pos (55 + k) (by omega) (by omega))
                  (hrRel_pos (55 + k) (by omega) (by omega))
                  (hr_sq (55 + k) (by omega) (by omega))
                  (hrRel_sq (55 + k) (by omega) (by omega))
                  (hw_ub (55 + k) (by omega))
    clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn
    grind
  have h_ramp_prop : ∀ j, j < 16 →
      w (37 - j) + w (39 + j) ≤ w 37 + w 39 + 2 * ofNatK j := by
    intro j
    induction j with
    | zero =>
      intro _; simp only [Nat.sub_zero, Nat.add_zero, ofNatK]
      clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn
      grind
    | succ m ih =>
      intro hms
      have ihm := ih (by omega)
      have hL := (hw_acc (37 - (m + 1)) (by omega)).2
      have hR := (hw_acc (39 + m) (by omega)).1
      have hsub : 37 - (m + 1) + 1 = 37 - m := by omega
      rw [hsub] at hL
      have hadd : 39 + m + 1 = 39 + (m + 1) := by omega
      rw [hadd] at hR
      simp only [ofNatK]
      clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn ih
      grind
  have hwRel_ramp : ∀ j, j < 16 →
      wRel (K := K) (37 - j) = ofNatK (j + 2) ∧ wRel (K := K) (39 + j) = ofNatK (j + 2) := by
    intro j hj
    have hL : wRel (K := K) (37 - j) = ofNatK (j + 2) := by
      have c0 : 37 - j ≤ 38 := by omega
      have c1 : ¬(37 - j ≤ 17) ∧ 37 - j ≠ 18 ∧ 37 - j ≠ 19 ∧ 37 - j ≠ 20 ∧ 37 - j ≠ 21 := by omega
      simp only [wRel, wRelHalf, c0, c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2, ite_true, ite_false]
      have hs : 39 - (37 - j) = j + 2 := by omega
      rw [hs]
    have hR : wRel (K := K) (39 + j) = wRel (37 - j) := by
      have h := wRel_symm (K := K) (i := 39 + j) (by omega)
      have hs : 76 - (39 + j) = 37 - j := by omega
      rw [hs] at h; exact h.symm
    exact ⟨hL, by rw [hR, hL]⟩
  have ht38_ub : tRel ρ rRel 38 ≤ (10 : K) / 9 := by
    simp only [tRel, ite_true]
    clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp
    apply le_of_mul_le_mul_right_pos _ (by grind : (0 : K) < 9)
    grind
  have h500 : (0 : K) < 500 := by rw [← ofNatK_eq_lit_500]; exact ofNatK_pos (by decide)
  by_cases hcase : (10 : K) / 9 ≤ r 38
  · -- **CASE 1: `r 38 ≥ 10/9`** (`w 38 ≤ 81/100`).
    have hw38_ub := case1_w38_bound (hr_pos 38 (by omega) (by omega)) (hr_sq 38 (by omega) (by omega)) hcase
    have hw37_39 : w 37 + w 39 ≤ 2 * ((181 : K) / 100) := by
      have hL := (hw_acc 37 (by omega)).2
      have hR := (hw_acc 38 (by omega)).1
      clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp
      grind
    have hpair_nn : ∀ j, j < 16 → 0 ≤ pairDiff j := by
      intro j hj
      dsimp only [pairDiff]
      have hsum_j := h_ramp_prop j hj
      have h100 : (0 : K) < 100 := by rw [← ofNatK_eq_lit_100]; exact ofNatK_pos (by decide)
      have h181 : (181 : K) / 100 ≤ 2 := by
        clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp hsum_j
        apply le_of_mul_le_mul_right_pos _ h100; grind
      have hsum_ub : w (37 - j) + w (39 + j) ≤ 2 * ofNatK (j + 2) := by
        have hcast : ofNatK (K := K) (j + 2) = ofNatK j + 2 := by
          rw [ofNatK_add, ofNatK_eq_lit_2]
        rw [hcast]
        clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp
        grind
      have hwR := hwRel_ramp j hj
      have h1p := hrRel_pos (37 - j) (by omega) (by omega)
      have h2p := hrRel_pos (39 + j) (by omega) (by omega)
      have h1s := hrRel_sq (37 - j) (by omega) (by omega)
      have h2s := hrRel_sq (39 + j) (by omega) (by omega)
      rw [hwR.1] at h1s; rw [hwR.2] at h2s
      have hrel_eq : rRel (37 - j) = rRel (39 + j) := by
        have hle1 := inv_sqrt_antitone h1p h2p h1s h2s (Std.IsPreorder.le_refl _)
        have hle2 := inv_sqrt_antitone h2p h1p h2s h1s (Std.IsPreorder.le_refl _)
        exact Std.IsPartialOrder.le_antisymm _ _ hle2 hle1
      have h1p_nn : 0 ≤ rRel (37 - j) := by
        clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp h1s h2s hsum_j hsum_ub hrel_eq
        grind
      have hq_sq : rRel (37 - j) * rRel (37 - j) * ofNatK (j + 2) ≤ 1 := by
        rw [h1s]; exact Std.IsPreorder.le_refl 1
      have hjen := inv_sqrt_pair_jensen
        (hr_pos (37 - j) (by omega) (by omega))
        (hr_pos (39 + j) (by omega) (by omega))
        h1p_nn
        (hr_sq (37 - j) (by omega) (by omega))
        (hr_sq (39 + j) (by omega) (by omega))
        hsum_ub hq_sq
      clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp h1s h2s hsum_j hsum_ub hq_sq
      grind
    have hwR0 := hwRel_ramp 0 (by omega)
    have hRel37_sq : rRel 37 * rRel 37 * 2 = 1 := by
      have h := hrRel_sq 37 (by omega) (by omega)
      rw [hwR0.1, ofNatK_eq_lit_2] at h; exact h
    have hRel39_sq : rRel 39 * rRel 39 * 2 = 1 := by
      have h := hrRel_sq 39 (by omega) (by omega)
      rw [hwR0.2, ofNatK_eq_lit_2] at h; exact h
    have hpair0 : (6 : K) / 100 ≤ pairDiff 0 :=
      case1_pair0_bound (hr_pos 37 (by omega) (by omega)) (hr_pos 39 (by omega) (by omega))
        (hr_sq 37 (by omega) (by omega)) (hr_sq 39 (by omega) (by omega))
        (hrRel_pos 37 (by omega) (by omega)) (hrRel_pos 39 (by omega) (by omega))
        hRel37_sq hRel39_sq hw37_39
    have hpairs_ge : (6 : K) / 100 ≤ sumLen pairDiff 0 16 := by
      have hsplit : sumLen pairDiff 0 16 = sumLen pairDiff 0 1 + sumLen pairDiff 1 15 :=
        sumLen_add_split pairDiff 0 1 15
      have hbase : sumLen pairDiff 0 1 = pairDiff 0 := by
        clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp hpair_nn hRel37_sq hRel39_sq hw37_39 hsplit
        simp only [sumLen, Nat.add_zero]; grind
      have htail : 0 ≤ sumLen pairDiff 1 15 :=
        sumLen_nonneg pairDiff 1 15 (fun k hk => hpair_nn (1 + k) (by omega))
      clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp hpair_nn hRel37_sq hRel39_sq hw37_39
      grind
    have hmid : (1 : K) / 500 < (r 38 - tRel ρ rRel 38) + sumLen pairDiff 0 16 := by
      have h6_gt : (1 : K) / 500 < (6 : K) / 100 := by
        clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp hpair_nn hRel37_sq hRel39_sq hw37_39 hpair0 hpairs_ge
        apply lt_of_mul_lt_mul_right_pos _ h500; grind
      clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp hpair_nn hRel37_sq hRel39_sq hw37_39 hpair0
      grind
    exact combine_gap h_decomp h_outerL_nn h_outerR_nn hmid
  · -- **CASE 2: `r 38 < 10/9` (and `1 ≤ r 38`).**
    have hr38_pos := hr_pos 38 (by omega) (by omega)
    have hr38_sq := hr_sq 38 (by omega) (by omega)
    have hw38_le1 : w 38 ≤ 1 := by
      have h := hw_ub 38 (by omega)
      have hw38 : wRel (K := K) 38 = 1 := by
        clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp h
        simp only [wRel, wRelHalf, ofNatK]; grind
      rw [hw38] at h; exact h
    have hr38_ge1 : 1 ≤ r 38 :=
      inv_sqrt_lower_bound hr38_pos (by clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp; grind)
        hr38_sq (by clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp; grind)
    have hr38_le : r 38 ≤ (10 : K) / 9 := by
      clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp; grind
    have hw37_39 : w 37 + w 39 ≤ 2 * (1 + (451 : K) / 500) :=
      valley_case2_sum_bound hρ0 hρ1 hr38_ge1 hr38_le hr38_sq hw_jerk38
    have hpair_lb : ∀ j, j < 16 →
        2 * (ofNatK (lowerNum j - upperNum j) / 100000) ≤ pairDiff j := by
      intro j hj
      dsimp only [pairDiff]
      have hsum_j := h_ramp_prop j hj
      have hsum_ub : w (37 - j) + w (39 + j) ≤ 2 * (ofNatK (j + 1) + (451 : K) / 500) := by
        simp only [ofNatK]
        clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp
        grind
      have hL := lower_bracket_K (K := K) j hj
      have hU := upper_bracket_K (K := K) j hj
      have hjen := inv_sqrt_pair_jensen
        (hr_pos (37 - j) (by omega) (by omega))
        (hr_pos (39 + j) (by omega) (by omega))
        hL.1
        (hr_sq (37 - j) (by omega) (by omega))
        (hr_sq (39 + j) (by omega) (by omega))
        hsum_ub hL.2
      have hwR := hwRel_ramp j hj
      have hrelL : rRel (37 - j) ≤ ofNatK (upperNum j) / 100000 := by
        have h1s := hrRel_sq (37 - j) (by omega) (by omega)
        rw [hwR.1] at h1s
        exact inv_sqrt_upper_bound (hrRel_pos (37 - j) (by omega) (by omega)) hU.1 h1s hU.2
      have hrelR : rRel (39 + j) ≤ ofNatK (upperNum j) / 100000 := by
        have h2s := hrRel_sq (39 + j) (by omega) (by omega)
        rw [hwR.2] at h2s
        exact inv_sqrt_upper_bound (hrRel_pos (39 + j) (by omega) (by omega)) hU.1 h2s hU.2
      rw [ofNatK_sub (lower_ge_upper_nat j hj)]
      clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp hsum_j hsum_ub hL hU hwR
      grind
    have hpairs_sum_lb : 2 * ((5663 : K) / 100000) ≤ sumLen pairDiff 0 16 := by
      have hle := sumLen_le_sumLen
        (fun j => 2 * (ofNatK (K := K) (lowerNum j - upperNum j) / 100000))
        pairDiff 0 16 (fun k hk => by simp only [Nat.zero_add]; exact hpair_lb k hk)
      have hfactor : ∀ n, sumLen (fun j => 2 * (ofNatK (K := K) (lowerNum j - upperNum j) / 100000)) 0 n
                        = 2 * (sumLen (fun j => ofNatK (K := K) (lowerNum j - upperNum j)) 0 n / 100000) := by
        intro n
        clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp hpair_lb hle
        induction n with
        | zero => simp only [sumLen]; grind
        | succ m ih =>
          simp only [sumLen, Nat.zero_add]
          rw [ih]; grind
      rw [hfactor 16, sumLen_ofNatK_diff 16, bracket_diff_sum_nat, ofNatK_eq_lit_5663] at hle
      exact hle
    have hmid : (1 : K) / 500 < (r 38 - tRel ρ rRel 38) + sumLen pairDiff 0 16 := by
      have hgap_num : (1 : K) / 500 < (1 - (10 : K) / 9) + 2 * ((5663 : K) / 100000) := by
        clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp hpair_lb hpairs_sum_lb hr38_sq hw37_39
        have h900 : (0 : K) < 900 := by grind
        have hd : (0 : K) < 450000 := by
          have hp := mul_pos_of h500 h900
          grind
        apply lt_of_mul_lt_mul_right_pos _ hd; grind
      clear hrRel_pos hrRel_sq hw_ub hr_pos hr_sq hw_acc hw_jerk38 h_decomp h_outerL_nn h_outerR_nn h_ramp_prop hwRel_ramp hpair_lb hr38_sq hw37_39
      grind
    exact combine_gap h_decomp h_outerL_nn h_outerR_nn hmid

end GapCertificate
end JerkSpeedPlanningGap
