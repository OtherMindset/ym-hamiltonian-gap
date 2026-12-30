/- Reply 21, job C (part 4): `C1 (c)`.  No `sorry`. -/
import LongTable.S8c3

open MeasureTheory Finset ENNReal

namespace UVLean
namespace Gauss
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem pd_smul_id (c : ℝ) (hc : 0 < c) : PD (c • (LinearMap.id : F →ₗ[ℝ] F)) where
  symm := fun x y => by simp [real_inner_smul_left, real_inner_smul_right]
  pos := fun x hx => by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have : 0 < ‖x‖ := norm_pos_iff.2 hx
    positivity

/-- scaling: `Z(c·id) = (√c^D)⁻¹ Z(id)` -/
theorem Zl_scale (c : ℝ) (hc : 0 < c) :
    Zl (c • (LinearMap.id : F →ₗ[ℝ] F)) =
      ENNReal.ofReal ((Real.sqrt c ^ Module.finrank ℝ F)⁻¹) * Zl (LinearMap.id : F →ₗ[ℝ] F) := by
  have hr : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hm := Measure.map_addHaar_smul (volume : Measure F) hr
  have hf : Measurable (dens (LinearMap.id : F →ₗ[ℝ] F)) := measurable_dens _
  have e1 : ∀ g : F, dens (c • (LinearMap.id : F →ₗ[ℝ] F)) g =
      dens (LinearMap.id : F →ₗ[ℝ] F) (Real.sqrt c • g) := by
    intro g
    unfold dens qf
    simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right, real_inner_smul_left]
    congr 2
    have : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    nlinarith [this, real_inner_self_eq_norm_sq g]
  unfold Zl
  simp_rw [e1]
  rw [← lintegral_map hf (measurable_const_smul (Real.sqrt c)), hm, lintegral_smul_measure]
  have : |(Real.sqrt c ^ Module.finrank ℝ F)⁻¹| = (Real.sqrt c ^ Module.finrank ℝ F)⁻¹ :=
    abs_of_nonneg (by positivity)
  rw [this, smul_eq_mul]

/-- `∫ exp(a|g|²) dγ_id = (√(1-2a)^D)⁻¹`, `0 ≤ a < 1/2` -/
theorem lintegral_exp_normsq (a : ℝ) (ha0 : 0 ≤ a) (ha : a < 1 / 2) :
    ∫⁻ g : F, ENNReal.ofReal (Real.exp (a * ‖g‖ ^ 2)) ∂(gam (LinearMap.id : F →ₗ[ℝ] F)) =
      ENNReal.ofReal ((Real.sqrt (1 - 2 * a) ^ Module.finrank ℝ F)⁻¹) := by
  have hc : 0 < 1 - 2 * a := by linarith
  have hid : PD (LinearMap.id : F →ₗ[ℝ] F) := by
    have := pd_smul_id (F := F) 1 one_pos
    simpa using this
  obtain ⟨h0, h1⟩ := Zl_pos_fin hid
  have hm : Measurable fun g : F => ENNReal.ofReal (Real.exp (a * ‖g‖ ^ 2)) := by fun_prop
  unfold gam
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (measurable_dens _) hm]
  have : ∀ g : F, ((dens (LinearMap.id : F →ₗ[ℝ] F) : F → ℝ≥0∞) * (fun g : F => ENNReal.ofReal (Real.exp (a * ‖g‖ ^ 2)))) g =
      dens ((1 - 2 * a) • (LinearMap.id : F →ₗ[ℝ] F)) g := by
    intro g
    simp only [Pi.mul_apply, dens, qf]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    congr 2
    ring
  simp_rw [this]
  change (Zl (LinearMap.id : F →ₗ[ℝ] F))⁻¹ • Zl ((1 - 2 * a) • (LinearMap.id : F →ₗ[ℝ] F)) = _
  rw [Zl_scale _ hc, smul_eq_mul, mul_comm, mul_assoc, ENNReal.mul_inv_cancel h0.ne' h1.ne, mul_one]

end

end Gauss
end UVLean
