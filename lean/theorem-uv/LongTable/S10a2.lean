/- Reply 22, job A1 (part 2): `LieEst3` for `SU(2)`. No `sorry`. -/
import LongTable.S10a1

open MeasureTheory

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

theorem expq_sub_one_norm_sq (y : Quaternion ℝ) (hy : y.re = 0) :
    ‖expq y - 1‖ ^ 2 = 2 - 2 * Real.cos (‖y‖ / 2) := by
  have hr := Quaternion.normSq_eq_norm_mul_self y
  rw [Quaternion.normSq_def', hy] at hr
  set k : ℝ := (1 / 2) * Real.sinc (‖y‖ / 2) with hk
  have hkr := sinc_mul ‖y‖ (norm_nonneg y)
  rw [← hk] at hkr
  have hq := Quaternion.normSq_eq_norm_mul_self (expq y - 1)
  rw [Quaternion.normSq_def'] at hq
  have e0 : (expq y - 1).re = Real.cos (‖y‖ / 2) - 1 := by simp [expq, hy]
  have e1 : (expq y - 1).imI = k * y.imI := by simp [expq, hk]
  have e2 : (expq y - 1).imJ = k * y.imJ := by simp [expq, hk]
  have e3 : (expq y - 1).imK = k * y.imK := by simp [expq, hk]
  rw [e0, e1, e2, e3] at hq
  have hsum : y.imI ^ 2 + y.imJ ^ 2 + y.imK ^ 2 = ‖y‖ ^ 2 := by nlinarith
  have h1 : k ^ 2 * ‖y‖ ^ 2 = Real.sin (‖y‖ / 2) ^ 2 := by rw [← hkr]; ring
  have h2 := Real.sin_sq_add_cos_sq (‖y‖ / 2)
  nlinarith

theorem dist_expq_le (y : Quaternion ℝ) (hy : y.re = 0) : ‖expq y - 1‖ ≤ ‖y‖ := by
  have h := expq_sub_one_norm_sq y hy
  have hc := Real.one_sub_sq_div_two_le_cos (x := ‖y‖ / 2)
  have hy0 := norm_nonneg y
  by_contra hcon
  push_neg at hcon
  nlinarith [norm_nonneg (expq y - 1)]

theorem logq_expq (y : Quaternion ℝ) (hy : y.re = 0) (hs : ‖y‖ ≤ 1 / 8) :
    logq (mkS3 (expq y) (norm_expq hy)) = y := by
  set k : ℝ := (1 / 2) * Real.sinc (‖y‖ / 2) with hk
  have hkr := sinc_mul ‖y‖ (norm_nonneg y)
  rw [← hk] at hkr
  have e_re : (S3.val (mkS3 (expq y) (norm_expq hy))).re = Real.cos (‖y‖ / 2) := by
    simp [val_mkS3, expq, hy]
  have e_im : (S3.val (mkS3 (expq y) (norm_expq hy))).im = k • y := by
    rw [val_mkS3]
    ext <;> simp [expq, hy, hk]
  unfold logq
  rw [e_re, e_im]
  by_cases h0 : ‖y‖ = 0
  · have : y = 0 := norm_eq_zero.1 h0
    subst this; simp
  · have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm h0)
    have hsin : 0 < Real.sin (‖y‖ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
    have hkpos : 0 < k := by
      by_contra hc
      push_neg at hc
      nlinarith
    have harc : Real.arccos (Real.cos (‖y‖ / 2)) = ‖y‖ / 2 :=
      Real.arccos_cos (by positivity) (by linarith [Real.pi_gt_three])
    rw [harc, norm_smul, Real.norm_eq_abs, abs_of_pos hkpos, smul_smul]
    have : k * ‖y‖ = Real.sin (‖y‖ / 2) := hkr
    rw [this]
    have hc : 2 * (‖y‖ / 2 / Real.sin (‖y‖ / 2)) * k = 1 := by
      field_simp
      nlinarith
    rw [hc, one_smul]

end LieSU2

theorem lieEst3_SU2 : LieEst3 lieSU2 := by
  refine ⟨fun y => ?_, fun y hy => ?_⟩
  · exact LieSU2.dist_expq_le y.1 y.2
  · apply Subtype.ext
    exact LieSU2.logq_expq y.1 y.2 hy

end Lat3
end UVLean
