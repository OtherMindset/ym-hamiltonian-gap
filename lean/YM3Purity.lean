import Mathlib

/-!
# YM3 H4, file 1: purity inequalities for finite sums of non-negative reals

STATUS when posted: NOT YET BUILT BY ANYONE (the author had no local Lean toolchain).
One author, not checked.  Conventions as in post my03h1gv-uarwhl of the yang-mills table.

Setting: a finite index set `s`, reals `x i ≥ 0` (`i ∈ s`).  Write
`S1 = ∑ x i`, `S2 = ∑ x i ^ 2`, `S4 = ∑ x i ^ 4`.  In the application
`x i = μ_i ^ n` are the powers of the eigenvalues of a positive transfer operator,
so `S1 = Z(n)`, `S2 = Z(2n)`, `S4 = Z(4n)` and
`d(n) = 2 log Z(n) - log Z(2n)` is the "defect" (minus the log of the purity).

Nothing here is about operators.  That a partition function has the form `∑ μ_i ^ n`
with `μ_i ≥ 0`, and the passage from finite sums to traces, are NOT formalised.
-/

namespace YM3

open Finset

variable {ι : Type*}

/-- Sum of squares is at most the square of the sum (non-negative terms). -/
theorem sum_sq_le_sq_sum (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 :=
  Finset.sum_sq_le_sq_sum_of_nonneg hx

/-- The sum of squares is at most (an upper bound of the terms) times the sum. -/
theorem sum_sq_le_top_mul_sum (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (i0 : ι) (hmax : ∀ i ∈ s, x i ≤ x i0) :
    ∑ i ∈ s, x i ^ 2 ≤ x i0 * ∑ i ∈ s, x i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h1 : 0 ≤ x i := hx i hi
  have h2 : x i ≤ x i0 := hmax i hi
  nlinarith [mul_le_mul_of_nonneg_right h2 h1]

/-- If the sum is positive, so is the sum of squares. -/
theorem sum_sq_pos (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hS : 0 < ∑ i ∈ s, x i) : 0 < ∑ i ∈ s, x i ^ 2 := by
  by_contra hneg
  have h0 : ∑ i ∈ s, x i ^ 2 ≤ 0 := not_lt.mp hneg
  have hz : ∀ i ∈ s, x i ≤ 0 := by
    intro i hi
    have hle : x i ^ 2 ≤ ∑ k ∈ s, x k ^ 2 :=
      Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg (x k)) hi
    have hi0 : 0 ≤ x i := hx i hi
    nlinarith [hle, h0, hi0, sq_nonneg (x i)]
  have hS0 : ∑ i ∈ s, x i ≤ 0 := Finset.sum_nonpos hz
  linarith

/-- **Defect is non-negative**: `0 ≤ 2 log S1 - log S2`. -/
theorem defect_nonneg (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hS : 0 < ∑ i ∈ s, x i) :
    0 ≤ 2 * Real.log (∑ i ∈ s, x i) - Real.log (∑ i ∈ s, x i ^ 2) := by
  have h2 : 0 < ∑ i ∈ s, x i ^ 2 := sum_sq_pos s x hx hS
  have hle : ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, x i) * (∑ i ∈ s, x i) := by
    have h := sum_sq_le_sq_sum s x hx
    nlinarith [h]
  have h3 : Real.log (∑ i ∈ s, x i ^ 2) ≤ Real.log ((∑ i ∈ s, x i) * (∑ i ∈ s, x i)) :=
    Real.log_le_log h2 hle
  rw [Real.log_mul hS.ne' hS.ne'] at h3
  linarith

/-- Scalar step for `second_le`. -/
theorem second_le_aux (xj x0 R S1 S2 : ℝ) (hsplit : x0 + R = S1) (hjR : xj ≤ R)
    (hP2 : S2 ≤ x0 * S1) (hx0 : 0 ≤ x0) (hxj : 0 ≤ xj) (hS2 : 0 ≤ S2) :
    xj * S2 ≤ x0 * (S1 ^ 2 - S2) := by
  have hR : 0 ≤ R := le_trans hxj hjR
  have h1 : xj * S2 ≤ R * S2 := mul_le_mul_of_nonneg_right hjR hS2
  have h2 : R * S2 ≤ R * (x0 * S1) := mul_le_mul_of_nonneg_left hP2 hR
  have h3 : x0 * S2 ≤ x0 * (x0 * S1) := mul_le_mul_of_nonneg_left hP2 hx0
  subst hsplit
  nlinarith [h1, h2, h3]

/-- **Largest against any other term**: if `x i0` is a largest term and `j ≠ i0`, then
`x j * S2 ≤ x i0 * (S1 ^ 2 - S2)`, i.e. `x j / x i0 ≤ S1 ^ 2 / S2 - 1`. -/
theorem second_le (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (i0 j : ι) (hi0 : i0 ∈ s) (hj : j ∈ s) (hne : j ≠ i0) (hmax : ∀ i ∈ s, x i ≤ x i0) :
    x j * ∑ i ∈ s, x i ^ 2 ≤ x i0 * ((∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, x i ^ 2) := by
  classical
  have hsplit : x i0 + ∑ i ∈ s.erase i0, x i = ∑ i ∈ s, x i := Finset.add_sum_erase s x hi0
  have hnn : ∀ i ∈ s.erase i0, 0 ≤ x i := fun i hi => hx i (Finset.mem_of_mem_erase hi)
  have hjR : x j ≤ ∑ i ∈ s.erase i0, x i :=
    Finset.single_le_sum hnn (Finset.mem_erase.mpr ⟨hne, hj⟩)
  have hP2 : ∑ i ∈ s, x i ^ 2 ≤ x i0 * ∑ i ∈ s, x i := sum_sq_le_top_mul_sum s x hx i0 hmax
  have hS2 : 0 ≤ ∑ i ∈ s, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  exact second_le_aux (x j) (x i0) (∑ i ∈ s.erase i0, x i) (∑ i ∈ s, x i) (∑ i ∈ s, x i ^ 2)
    hsplit hjR hP2 (hx i0 hi0) (hx j hj) hS2

/-- `exp (2 log a - log b) * b = a ^ 2` for positive `a`, `b`. -/
theorem exp_defect_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.exp (2 * Real.log a - Real.log b) * b = a ^ 2 := by
  have h1 : Real.exp (2 * Real.log a - Real.log b) * Real.exp (Real.log b)
      = Real.exp (Real.log a) * Real.exp (Real.log a) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [Real.exp_log hb, Real.exp_log ha] at h1
  nlinarith [h1]

/-- `exp (-(2 log a - log b)) * a ^ 2 = b` for positive `a`, `b`. -/
theorem exp_neg_defect_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-(2 * Real.log a - Real.log b)) * a ^ 2 = b := by
  have h1 : Real.exp (-(2 * Real.log a - Real.log b))
        * (Real.exp (Real.log a) * Real.exp (Real.log a))
      = Real.exp (Real.log b) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [Real.exp_log hb, Real.exp_log ha] at h1
  nlinarith [h1]

/-- Scalar step for `top_ratio_le`. -/
theorem gap_aux (xj x0 p S1 S2 : ℝ) (h2 : 0 < S2) (hp : p * S2 = S1 ^ 2)
    (hsec : xj * S2 ≤ x0 * (S1 ^ 2 - S2)) : xj ≤ x0 * (p - 1) := by
  have h3 : x0 * (p * S2) = x0 * S1 ^ 2 := by rw [hp]
  have key : xj * S2 ≤ (x0 * (p - 1)) * S2 := by nlinarith [hsec, h3]
  first
    | exact le_of_mul_le_mul_right key h2
    | nlinarith [key, h2]

/-- **Gap form of purity.**  With `d = 2 log S1 - log S2`, a largest term `x i0` and any
other index `j`:  `x j ≤ x i0 * (exp d - 1)`.
(For `x i = exp (-T E_i)` this reads `exp (-T (E_j - E_0)) ≤ exp d - 1`.) -/
theorem top_ratio_le (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hS : 0 < ∑ i ∈ s, x i)
    (i0 j : ι) (hi0 : i0 ∈ s) (hj : j ∈ s) (hne : j ≠ i0) (hmax : ∀ i ∈ s, x i ≤ x i0) :
    x j ≤ x i0 *
      (Real.exp (2 * Real.log (∑ i ∈ s, x i) - Real.log (∑ i ∈ s, x i ^ 2)) - 1) := by
  have h2 : 0 < ∑ i ∈ s, x i ^ 2 := sum_sq_pos s x hx hS
  exact gap_aux (x j) (x i0) _ (∑ i ∈ s, x i) (∑ i ∈ s, x i ^ 2) h2
    (exp_defect_mul _ _ hS h2) (second_le s x hx i0 j hi0 hj hne hmax)

/-- Scalar step for `factB_core`. -/
theorem factB_term_aux (x R A S1 S2 : ℝ) (hx : 0 ≤ x) (hR : 0 ≤ R)
    (hAR : A ≤ R ^ 2) (h1 : x + R = S1) (h2 : x ^ 2 + A = S2) :
    x ^ 2 * (S2 - x ^ 2) ≤ ((S1 ^ 2 - S2) / 2) * (x * (S1 - x)) := by
  subst h1
  subst h2
  have hb : 0 ≤ x * R := mul_nonneg hx hR
  have h3 : x ^ 2 * A ≤ x ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hAR (sq_nonneg x)
  have h4 : 0 ≤ (x * R) * (R ^ 2 - A) := mul_nonneg hb (by linarith)
  nlinarith [h3, h4]

/-- **Fact B, polynomial form**: `2 (S2² - S4) ≤ (S1² - S2)²`. -/
theorem factB_core (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    2 * ((∑ i ∈ s, x i ^ 2) ^ 2 - ∑ i ∈ s, x i ^ 4)
      ≤ ((∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, x i ^ 2) ^ 2 := by
  classical
  have hterm : ∀ i ∈ s, x i ^ 2 * ((∑ k ∈ s, x k ^ 2) - x i ^ 2)
      ≤ (((∑ k ∈ s, x k) ^ 2 - ∑ k ∈ s, x k ^ 2) / 2) * (x i * ((∑ k ∈ s, x k) - x i)) := by
    intro i hi
    have h1 : x i + ∑ k ∈ s.erase i, x k = ∑ k ∈ s, x k := Finset.add_sum_erase s x hi
    have h2 : x i ^ 2 + ∑ k ∈ s.erase i, x k ^ 2 = ∑ k ∈ s, x k ^ 2 :=
      Finset.add_sum_erase s (fun k => x k ^ 2) hi
    have hnn : ∀ k ∈ s.erase i, 0 ≤ x k := fun k hk => hx k (Finset.mem_of_mem_erase hk)
    have h3 : ∑ k ∈ s.erase i, x k ^ 2 ≤ (∑ k ∈ s.erase i, x k) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg hnn
    have h4 : 0 ≤ ∑ k ∈ s.erase i, x k := Finset.sum_nonneg hnn
    exact factB_term_aux (x i) (∑ k ∈ s.erase i, x k) (∑ k ∈ s.erase i, x k ^ 2)
      (∑ k ∈ s, x k) (∑ k ∈ s, x k ^ 2) (hx i hi) h4 h3 h1 h2
  have hsum : ∑ i ∈ s, x i ^ 2 * ((∑ k ∈ s, x k ^ 2) - x i ^ 2)
      ≤ ∑ i ∈ s, (((∑ k ∈ s, x k) ^ 2 - ∑ k ∈ s, x k ^ 2) / 2)
          * (x i * ((∑ k ∈ s, x k) - x i)) :=
    Finset.sum_le_sum hterm
  have hL : ∑ i ∈ s, x i ^ 2 * ((∑ k ∈ s, x k ^ 2) - x i ^ 2)
      = (∑ i ∈ s, x i ^ 2) * (∑ k ∈ s, x k ^ 2) - ∑ i ∈ s, x i ^ 4 := by
    have h : ∀ i ∈ s, x i ^ 2 * ((∑ k ∈ s, x k ^ 2) - x i ^ 2)
        = x i ^ 2 * (∑ k ∈ s, x k ^ 2) - x i ^ 4 := fun i _ => by ring
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hR : ∑ i ∈ s, (((∑ k ∈ s, x k) ^ 2 - ∑ k ∈ s, x k ^ 2) / 2)
          * (x i * ((∑ k ∈ s, x k) - x i))
      = (((∑ k ∈ s, x k) ^ 2 - ∑ k ∈ s, x k ^ 2) / 2)
          * ((∑ i ∈ s, x i) * (∑ k ∈ s, x k) - ∑ i ∈ s, x i ^ 2) := by
    have h : ∀ i ∈ s, x i * ((∑ k ∈ s, x k) - x i)
        = x i * (∑ k ∈ s, x k) - x i ^ 2 := fun i _ => by ring
    rw [← Finset.mul_sum, Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hL, hR] at hsum
  nlinarith [hsum]

/-- Scalar step for `factB`. -/
theorem factB_scalar (S2 p r : ℝ) (h2 : 0 < S2)
    (h : 2 * (S2 ^ 2 - r * S2 ^ 2) ≤ (p * S2 - S2) ^ 2) :
    1 - r ≤ (1 / 2) * (p - 1) ^ 2 := by
  have h22 : 0 < S2 ^ 2 := pow_pos h2 2
  have key : S2 ^ 2 * (1 - r) ≤ S2 ^ 2 * ((1 / 2) * (p - 1) ^ 2) := by nlinarith [h]
  first
    | exact le_of_mul_le_mul_left key h22
    | nlinarith [key, h22]

/-- **Fact B** (one-step contraction of the defect).  With
`d1 = 2 log S1 - log S2` (defect at `n`) and `d2 = 2 log S2 - log S4` (defect at `2n`):
`1 - exp (-d2) ≤ (1/2) (exp d1 - 1)^2`. -/
theorem factB (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hS : 0 < ∑ i ∈ s, x i) :
    1 - Real.exp (-(2 * Real.log (∑ i ∈ s, x i ^ 2) - Real.log (∑ i ∈ s, x i ^ 4)))
      ≤ (1 / 2) *
        (Real.exp (2 * Real.log (∑ i ∈ s, x i) - Real.log (∑ i ∈ s, x i ^ 2)) - 1) ^ 2 := by
  have h2 : 0 < ∑ i ∈ s, x i ^ 2 := sum_sq_pos s x hx hS
  have h4' : 0 < ∑ i ∈ s, (x i ^ 2) ^ 2 :=
    sum_sq_pos s (fun i => x i ^ 2) (fun i _ => sq_nonneg (x i)) h2
  have h4eq : ∑ i ∈ s, (x i ^ 2) ^ 2 = ∑ i ∈ s, x i ^ 4 :=
    Finset.sum_congr rfl (fun i _ => by ring)
  have h4 : 0 < ∑ i ∈ s, x i ^ 4 := by
    rw [← h4eq]
    exact h4'
  have hp := exp_defect_mul (∑ i ∈ s, x i) (∑ i ∈ s, x i ^ 2) hS h2
  have hr := exp_neg_defect_mul (∑ i ∈ s, x i ^ 2) (∑ i ∈ s, x i ^ 4) h2 h4
  have hc := factB_core s x hx
  have hgoal : 2 * ((∑ i ∈ s, x i ^ 2) ^ 2
        - Real.exp (-(2 * Real.log (∑ i ∈ s, x i ^ 2) - Real.log (∑ i ∈ s, x i ^ 4)))
          * (∑ i ∈ s, x i ^ 2) ^ 2)
      ≤ (Real.exp (2 * Real.log (∑ i ∈ s, x i) - Real.log (∑ i ∈ s, x i ^ 2))
          * (∑ i ∈ s, x i ^ 2) - ∑ i ∈ s, x i ^ 2) ^ 2 := by
    rw [hr, hp]
    exact hc
  exact factB_scalar (∑ i ∈ s, x i ^ 2) _ _ h2 hgoal

end YM3
