/- Reply 22, job A1(2), part 9: `∫_shell f(q/|q|) dq = ∫_Dom (a³K²/2) f(expo(im w)) dw`. No `sorry`. -/
import LongTable.S10b8

open MeasureTheory

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

local notation "ℍ" => Quaternion ℝ

theorem shell_cov (f : S3 → ENNReal) (hf : Measurable f)
    (hs : ∀ h, f h ≠ 0 → lieSU2.dist1 h < 1 / 4 ∧ ‖lieSU2.Log h‖ ≤ 1 / 8) :
    ∫⁻ q in shell, f (nrm q) =
      ∫⁻ w in Dom, ENNReal.ofReal (w.re ^ 3 * Kf (tq w) ^ 2 / 2) * f (expoS (imP w)) := by
  have hG : Measurable (fun q : ℍ => f (nrm q)) := hf.comp measurable_nrm
  have hI : MeasurableSet (Psi '' Dom) :=
    measurable_image_of_fderivWithin measurableSet_Dom hasFDerivWithinAt_Psi Psi_injOn
  have hZ : MeasurableSet {q : ℍ | imq q = 0} := by
    have : Measurable imq := imL.continuous.measurable
    exact this (measurableSet_singleton 0)
  have hS : MeasurableSet (Psi '' Dom ∪ {q : ℍ | imq q = 0}) := hI.union hZ
  -- step 1: the integral over the shell is the integral over `Ψ(Dom)`
  have h1 : ∫⁻ q in shell, f (nrm q) = ∫⁻ q in Psi '' Dom, f (nrm q) := by
    apply le_antisymm
    · calc ∫⁻ q in shell, f (nrm q)
          = ∫⁻ q in shell, (Psi '' Dom ∪ {q : ℍ | imq q = 0}).indicator (fun q => f (nrm q)) q := by
            refine setLIntegral_congr_fun measurableSet_shell (fun q hq => ?_)
            by_cases h0 : f (nrm q) = 0
            · by_cases hm : q ∈ Psi '' Dom ∪ {q : ℍ | imq q = 0}
              · rw [Set.indicator_of_mem hm, h0]
              · rw [Set.indicator_of_notMem hm, h0]
            · have := support_cover f hs q hq h0
              rw [Set.indicator_of_mem (by simpa [or_comm] using this)]
        _ ≤ ∫⁻ q, (Psi '' Dom ∪ {q : ℍ | imq q = 0}).indicator (fun q => f (nrm q)) q :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ q in Psi '' Dom ∪ {q : ℍ | imq q = 0}, f (nrm q) := (lintegral_indicator hS _)
        _ ≤ (∫⁻ q in Psi '' Dom, f (nrm q)) + ∫⁻ q in {q : ℍ | imq q = 0}, f (nrm q) :=
            lintegral_union_le _ _ _
        _ = ∫⁻ q in Psi '' Dom, f (nrm q) := by
            rw [Measure.restrict_eq_zero.2 null_real, lintegral_zero_measure, add_zero]
    · exact lintegral_mono_set Psi_image_sub
  rw [h1, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_Dom
    hasFDerivWithinAt_Psi Psi_injOn]
  refine setLIntegral_congr_fun measurableSet_Dom (fun w hw => ?_)
  rw [det_DPsi w hw.2.2.1, nrm_Psi w hw]
  have hnn : 0 ≤ w.re ^ 3 * Kf (tq w) ^ 2 / 2 := by
    have : 0 < w.re := by linarith [hw.1]
    positivity
  rw [abs_of_nonneg hnn]

end LieSU2
end Lat3
end UVLean
