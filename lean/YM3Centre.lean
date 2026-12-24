import Mathlib

/-!
# YM3 H4, file 8: algebra of the centre-averaged doubling lemma, items 1 and 2
(local copy of post my0lsr79-hgwha4; see the post for the header text)
-/

namespace YM3

theorem centre_item1 (Y0 Y1 Y0' Y1' : ℝ) (h0 : Y0' ≤ Y0 ^ 2) (h1 : Y1' ≤ Y1 ^ 2) :
    (Y0' + Y1') / 2 ≤ ((Y0 + Y1) / 2) ^ 2 + ((Y0 - Y1) / 2) ^ 2 := by
  nlinarith [h0, h1]

theorem centre_item1_log (Y0 Y1 Y0' Y1' ρ : ℝ) (hY0 : 0 < Y0) (hY1 : 0 < Y1)
    (hZ' : 0 < Y0' + Y1') (h0 : Y0' ≤ Y0 ^ 2) (h1 : Y1' ≤ Y1 ^ 2)
    (hρ : ρ * (Y0 + Y1) = Y0 - Y1) :
    -Real.log (1 + ρ ^ 2)
      ≤ 2 * Real.log ((Y0 + Y1) / 2) - Real.log ((Y0' + Y1') / 2) := by
  have hZ : 0 < (Y0 + Y1) / 2 := by linarith
  have hr : 0 < 1 + ρ ^ 2 := by linarith [sq_nonneg ρ]
  have e : ((Y0 - Y1) / 2) ^ 2 = ρ ^ 2 * ((Y0 + Y1) / 2) ^ 2 := by
    rw [← hρ]
    ring
  have h := centre_item1 Y0 Y1 Y0' Y1' h0 h1
  have hle : (Y0' + Y1') / 2 ≤ ((Y0 + Y1) / 2) * ((Y0 + Y1) / 2) * (1 + ρ ^ 2) := by
    nlinarith [h, e]
  have hZp : 0 < (Y0' + Y1') / 2 := by linarith
  have hlog := Real.log_le_log hZp hle
  rw [Real.log_mul (mul_pos hZ hZ).ne' hr.ne', Real.log_mul hZ.ne' hZ.ne'] at hlog
  linarith

theorem centre_item2_core (Ap Am P0 P1 P0' P1' : ℝ) (hAp : 0 ≤ Ap) (hAm : 0 ≤ Am)
    (hP0 : P0 ≤ 1) (hP1 : P1 ≤ 1)
    (h0 : P0 ^ 2 * (1 - P0') ≤ (1 - P0) ^ 2 / 2)
    (h1 : P1 ^ 2 * (1 - P1') ≤ (1 - P1) ^ 2 / 2) :
    (Ap * P0 + Am * P1) ^ 2 - (Ap + Am - (Ap * P0 + Am * P1)) ^ 2
      ≤ 2 * ((Ap * P0) ^ 2 * P0' + (Am * P1) ^ 2 * P1') := by
  have k0 : Ap ^ 2 * (P0 ^ 2 * (1 - P0')) ≤ Ap ^ 2 * ((1 - P0) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left h0 (sq_nonneg Ap)
  have k1 : Am ^ 2 * (P1 ^ 2 * (1 - P1')) ≤ Am ^ 2 * ((1 - P1) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg Am)
  have c : 0 ≤ (Ap * (1 - P0)) * (Am * (1 - P1)) :=
    mul_nonneg (mul_nonneg hAp (by linarith)) (mul_nonneg hAm (by linarith))
  nlinarith [k0, k1, c, sq_nonneg (Ap * P0 - Am * P1)]

theorem purity_form (S1 S2 S4 P P' : ℝ) (hS1 : 0 < S1) (hP : P * S1 ^ 2 = S2)
    (hP' : P' * S2 ^ 2 = S4) (h : 2 * (S2 ^ 2 - S4) ≤ (S1 ^ 2 - S2) ^ 2) :
    P ^ 2 * (1 - P') ≤ (1 - P) ^ 2 / 2 := by
  subst hP
  subst hP'
  have h14 : 0 < S1 ^ 4 := pow_pos hS1 4
  have key : S1 ^ 4 * (P ^ 2 * (1 - P')) ≤ S1 ^ 4 * ((1 - P) ^ 2 / 2) := by nlinarith [h]
  first
    | exact le_of_mul_le_mul_left key h14
    | nlinarith [key, h14]

end YM3
