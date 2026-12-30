/- Reply 21, job C (part 3): `C1 (a), (b)`.  No `sorry`. -/
import LongTable.S8c2

open MeasureTheory Finset ENNReal

namespace UVLean
namespace Gauss
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- a positive definite `H` has a two-sided inverse -/
theorem PD.exists_inv {H : E →ₗ[ℝ] E} (hH : PD H) :
    ∃ Hi : E →ₗ[ℝ] E, (∀ x, H (Hi x) = x) ∧ (∀ x, Hi (H x) = x) := by
  have hinj : Function.Injective H := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have := hH.pos x hne
    rw [hx] at this
    simp at this
  let e := LinearEquiv.ofInjectiveEndo H hinj
  exact ⟨e.symm.toLinearMap, fun x => e.apply_symm_apply x, fun x => e.symm_apply_apply x⟩

theorem measurable_qf (H : E →ₗ[ℝ] E) : Measurable (qf H) := by
  unfold qf
  fun_prop

theorem measurable_dens (H : E →ₗ[ℝ] E) : Measurable (dens H) := by
  unfold dens
  have := measurable_qf H
  fun_prop

/-- **C1 (a)**: the Gaussian integral is finite and positive -/
theorem Zl_pos_fin {H : E →ₗ[ℝ] E} (hH : PD H) : 0 < Zl H ∧ Zl H < ⊤ := by
  obtain ⟨Hi, hHi, -⟩ := hH.exists_inv
  obtain ⟨Z0, hZ0, hc⟩ := lintegral_core hH Hi hHi
  have := hc 0
  have e : Zl H = ENNReal.ofReal Z0 := by
    unfold Zl dens
    simpa using this
  rw [e]
  exact ⟨ENNReal.ofReal_pos.2 hZ0, ENNReal.ofReal_lt_top⟩

theorem gam_isProb {H : E →ₗ[ℝ] E} (hH : PD H) : IsProbabilityMeasure (gam H) := by
  obtain ⟨h0, h1⟩ := Zl_pos_fin hH
  refine ⟨?_⟩
  unfold gam
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel h0.ne' h1.ne

/-- **C1 (b)**, as a lower integral: `∫ exp⟨l,x⟩ dγ_H = exp(½⟨l, H⁻¹ l⟩)` -/
theorem mgf_lintegral {H : E →ₗ[ℝ] E} (hH : PD H) (Hi : E → E) (hHi : ∀ x, H (Hi x) = x) (l : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (inner ℝ l x)) ∂(gam H) =
      ENNReal.ofReal (Real.exp (1 / 2 * inner ℝ l (Hi l))) := by
  obtain ⟨Z0, hZ0, hc⟩ := lintegral_core hH Hi hHi
  have hZ : Zl H = ENNReal.ofReal Z0 := by
    have := hc 0
    unfold Zl dens
    simpa using this
  have hm : Measurable fun x : E => ENNReal.ofReal (Real.exp (inner ℝ l x)) := by fun_prop
  unfold gam
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (measurable_dens H) hm]
  have : ∀ x : E, (dens H * fun x => ENNReal.ofReal (Real.exp (inner ℝ l x))) x =
      ENNReal.ofReal (Real.exp (-(1 / 2) * qf H x + inner ℝ l x)) := by
    intro x
    simp only [Pi.mul_apply, dens]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp_rw [this]
  rw [hc l, hZ, smul_eq_mul]
  have hZne : ENNReal.ofReal Z0 ≠ 0 := (ENNReal.ofReal_pos.2 hZ0).ne'
  rw [ENNReal.ofReal_mul hZ0.le, ← mul_assoc, ENNReal.inv_mul_cancel hZne ENNReal.ofReal_ne_top, one_mul]

end

end Gauss
end UVLean
