/- Reply 22, job A1(2), part 2: `∫ f dhaarP = Z⁻¹ ∫_shell f(q/|q|) dq`. No `sorry`. -/
import LongTable.S10b1

open MeasureTheory

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

local notation "ℍ" => Quaternion ℝ

theorem shell_pos : 0 < volume shell := by
  have ho : IsOpen shell := by
    unfold shell
    exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine ho.measure_pos volume ⟨((3 / 2 : ℝ) : ℍ), ?_⟩
  have : ‖((3 / 2 : ℝ) : ℍ)‖ = 3 / 2 := by
    rw [Quaternion.norm_coe, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  unfold shell
  simp only [Set.mem_setOf_eq, this]
  constructor <;> norm_num

theorem shell_fin : volume shell < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (s := shell) (t := Metric.closedBall (0 : ℍ) 2) ?_) measure_closedBall_lt_top
  intro q hq
  simpa using hq.2.le

theorem nuS_univ : nuS Set.univ = volume shell := by
  unfold nuS
  rw [Measure.map_apply measurable_nrm MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]

theorem haarP_eq_nuS : haarP S3 = (volume shell)⁻¹ • nuS := by
  haveI : IsFiniteMeasure nuS := ⟨by rw [nuS_univ]; exact shell_fin⟩
  haveI := nuS_leftInv
  have h1 : ((volume shell)⁻¹ • nuS) Set.univ = 1 := by
    rw [Measure.smul_apply, nuS_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel shell_pos.ne' shell_fin.ne
  haveI : IsProbabilityMeasure ((volume shell)⁻¹ • nuS) := ⟨h1⟩
  exact (eq_haarP_of_leftInv S3 _).symm

theorem lintegral_haar (f : S3 → ENNReal) (hf : Measurable f) :
    ∫⁻ h, f h ∂(haarP S3) = (volume shell)⁻¹ * ∫⁻ q in shell, f (nrm q) := by
  rw [haarP_eq_nuS, lintegral_smul_measure, smul_eq_mul]
  congr 1
  unfold nuS
  rw [lintegral_map hf measurable_nrm]

end LieSU2
end Lat3
end UVLean
