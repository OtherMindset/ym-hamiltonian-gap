import Mathlib
import LongTable.P_my0km8yr_cqdzf0
import LongTable.P_my0kt2os_cvnjiy
import LongTable.P_my0ln994_8dbzjg

/-!
# YM3 H4, file 13: the one-step contraction in y-form

STATUS when posted: NOT YET BUILT BY ANYONE (the author had no local Lean toolchain).
One author, not checked.  Imports file 1 (post my0km8yr-cqdzf0), file 3 (post
my0kt2os-cvnjiy) and file 6 (post my0ln994-8dbzjg).

`defect_le_y`: for `x i ≥ 0` with a largest term `x i0 > 0`, `d = 2 log S1 - log S2` and
`exp d < 2`:  `2 log S2 - log S4 ≤ 2 log (1 + y(d)²)`.
With `x i = μ_i^n` this is `d(2n) ≤ f(d(n))` for the function `f(d) = 2 log (1 + y(d)²)` of
the free-end doubling lemma (post my05msp0-zosyg7; statements (T) and (P) there).
The other form of the contraction, with `f(d) = -log (1 - (exp d - 1)²/2)`, is
`YM3.factB` (file 1) with `YM3.le_fpur` (file 2).
-/

namespace YM3

open Finset

variable {ι : Type*}

/-- **One-step contraction, y-form.** -/
theorem defect_le_y (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (i0 : ι) (hi0 : i0 ∈ s) (hmax : ∀ i ∈ s, x i ≤ x i0) (h0 : 0 < x i0)
    (d : ℝ) (hdef : d = 2 * Real.log (∑ i ∈ s, x i) - Real.log (∑ i ∈ s, x i ^ 2))
    (hd : Real.exp d < 2) :
    2 * Real.log (∑ i ∈ s, x i ^ 2) - Real.log (∑ i ∈ s, x i ^ 4)
      ≤ 2 * Real.log (1 + ypur d ^ 2) := by
  classical
  have hsplit : x i0 + ∑ i ∈ s.erase i0, x i = ∑ i ∈ s, x i := Finset.add_sum_erase s x hi0
  have hsplit2 : x i0 ^ 2 + ∑ i ∈ s.erase i0, x i ^ 2 = ∑ i ∈ s, x i ^ 2 :=
    Finset.add_sum_erase s (fun i => x i ^ 2) hi0
  have hnn : ∀ i ∈ s.erase i0, 0 ≤ x i := fun i hi => hx i (Finset.mem_of_mem_erase hi)
  have hr : 0 ≤ ∑ i ∈ s.erase i0, x i := Finset.sum_nonneg hnn
  have hρ : 0 ≤ ∑ i ∈ s.erase i0, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hAr : ∑ i ∈ s.erase i0, x i ^ 2 ≤ (∑ i ∈ s.erase i0, x i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg hnn
  have hS : 0 < ∑ i ∈ s, x i := by linarith
  have hS2 : 0 < ∑ i ∈ s, x i ^ 2 := by linarith [pow_pos h0 2]
  have h4 : x i0 ^ 4 ≤ ∑ i ∈ s, x i ^ 4 :=
    Finset.single_le_sum (f := fun i => x i ^ 4) (fun i hi => pow_nonneg (hx i hi) 4) hi0
  have hS4 : 0 < ∑ i ∈ s, x i ^ 4 := lt_of_lt_of_le (pow_pos h0 4) h4
  have hrest : (∑ i ∈ s, x i) - x i0 ≤ x i0 * ypur d :=
    rest_le_y s x hx hS i0 hi0 hmax d hdef hd
  have hrle : ∑ i ∈ s.erase i0, x i ≤ x i0 * ypur d := by linarith
  have hrsq : (∑ i ∈ s.erase i0, x i) ^ 2 ≤ (x i0 * ypur d) ^ 2 :=
    fe_sq_mono _ _ hr hrle
  have hS2le : ∑ i ∈ s, x i ^ 2 ≤ x i0 ^ 2 * (1 + ypur d ^ 2) := by nlinarith [hrsq, hAr]
  have h1y : 0 < 1 + ypur d ^ 2 := by linarith [sq_nonneg (ypur d)]
  have hb0 : 0 ≤ x i0 ^ 2 * (1 + ypur d ^ 2) := mul_nonneg (sq_nonneg _) h1y.le
  have hS2sq : (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, x i ^ 2)
      ≤ (x i0 ^ 2 * (1 + ypur d ^ 2)) * (x i0 ^ 2 * (1 + ypur d ^ 2)) :=
    mul_le_mul hS2le hS2le hS2.le hb0
  have hyy : 0 ≤ (1 + ypur d ^ 2) * (1 + ypur d ^ 2) := mul_nonneg h1y.le h1y.le
  have h4' : x i0 ^ 4 * ((1 + ypur d ^ 2) * (1 + ypur d ^ 2))
      ≤ (∑ i ∈ s, x i ^ 4) * ((1 + ypur d ^ 2) * (1 + ypur d ^ 2)) :=
    mul_le_mul_of_nonneg_right h4 hyy
  have hfin : (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, x i ^ 2)
      ≤ (∑ i ∈ s, x i ^ 4) * ((1 + ypur d ^ 2) * (1 + ypur d ^ 2)) := by
    nlinarith [hS2sq, h4']
  have hlog := Real.log_le_log (mul_pos hS2 hS2) hfin
  rw [Real.log_mul hS2.ne' hS2.ne', Real.log_mul hS4.ne' (mul_pos h1y h1y).ne',
    Real.log_mul h1y.ne' h1y.ne'] at hlog
  linarith

end YM3
