/- `GaussData` for SU(2) from the hypothesis `GaussSU2`; `SL_SU2`. -/
import LongTable.SLGeneric
import LongTable.Gauss
import LongTable.SliceSU2
import LongTable.KernelSU2

open MeasureTheory

namespace UVLean
namespace Gauss

theorem cont_dist2 : Continuous dist2 := by
  unfold dist2
  exact continuous_const.mul (Real.continuous_arccos.comp ((Quaternion.continuous_re).comp S3.continuous_val))

/-- `‖g − 1‖ ≤ dist2 g`. -/
theorem norm_sub_one_le_dist2 (g : S3) : ‖S3.val g - 1‖ ≤ dist2 g := by
  have hn : ‖S3.val g‖ = 1 := S3.norm_val g
  set x : ℝ := (S3.val g).re with hx
  have h1 : ‖S3.val g - 1‖ ^ 2 = 2 - 2 * x := by
    have := SU2k.sq_norm_sub_one (S3.val g)
    rw [this, hn, hx]; ring
  have hxb : |x| ≤ 1 := SU2k.abs_re_le g
  set θ := Real.arccos x with hθ
  have hcos : Real.cos θ = x := Real.cos_arccos (abs_le.1 hxb).1 (abs_le.1 hxb).2
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg x
  have h2 : 2 - 2 * x = (2 * Real.sin (θ / 2)) ^ 2 := by
    have : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h5 := Real.cos_two_mul (θ / 2)
      have e : 2 * (θ / 2) = θ := by ring
      rw [e] at h5
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [← hcos, this]; ring
  have hs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hnn : 0 ≤ ‖S3.val g - 1‖ := norm_nonneg _
  have h3 : ‖S3.val g - 1‖ = |2 * Real.sin (θ / 2)| := by
    rw [← Real.sqrt_sq hnn, h1, h2, Real.sqrt_sq_eq_abs]
  rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold dist2
  rw [abs_of_nonneg (by linarith : 0 ≤ θ / 2)] at hs
  rw [← hθ]
  nlinarith

end Gauss

open Gauss in
/-- `GaussData` for SU(2), given `GaussSU2`. -/
noncomputable def gdSU2 (h : GaussSU2) : GaussData SU2 sliceSU2 :=
  { d := dist2
    cont := cont_dist2
    nonneg := fun g => by unfold dist2; have := Real.arccos_nonneg (S3.val g).re; linarith
    dd_le := fun g => norm_sub_one_le_dist2 g
    t0 := 1 / 4
    t0_pos := by norm_num
    CG := max h.choose 1
    one_le := le_max_right _ _
    gauss := fun t ht ht4 g => by
      refine (h.choose_spec t ht ht4 g).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (SU2k.kernelFacts_SU2.pos _ (by linarith) g).le }

/-- Lemma SL for SU(2), conditional on `GaussSU2` alone. -/
theorem SL_SU2_of_gauss (h : Gauss.GaussSU2) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (lam : ℝ), 0 ≤ lam → ∀ m : ℕ, 2 ≤ m → 2 * T ≤ m →
      |Real.log (Zn SU2 lam T L m) - Real.log (Zfun SU2 lam L T)| ≤
        C * lam * (L : ℝ) ^ 2 * Real.sqrt (1 + lam * T / m) / Real.sqrt m := by
  obtain ⟨C, hC0, hC⟩ := SL_generic SU2 SU2k.kernelFacts_SU2 SU2_plaq SU2_plaqConj sliceSU2 (gdSU2 h) hT
  refine ⟨C, hC0, fun L _ lam hl m hm hm2 => hC L lam hl m hm ?_⟩
  show T / 2 ≤ 1 / 4 * (m : ℝ)
  linarith

end UVLean
