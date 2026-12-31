/- Reply 33, job K3: scaling and shift of Lebesgue measure under `lintegral`. No `sorry`. -/
import Mathlib

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean

theorem lintegral_scale_shift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (g : ℝ) (hg : 0 < g) (w : V) (Φ : V → ENNReal) (hΦ : Measurable Φ) :
    ENNReal.ofReal (g ^ finrank ℝ V) * ∫⁻ y, Φ y ∂μ = ∫⁻ z, Φ (g⁻¹ • z - w) ∂μ := by
  have hm : Measurable (fun z : V => Φ (g⁻¹ • z - w)) :=
    hΦ.comp ((measurable_const_smul g⁻¹).sub_const w)
  have h1 := map_addHaar_smul μ (E := V) hg.ne'
  have hpos : (0 : ℝ) < g ^ finrank ℝ V := pow_pos hg _
  have h2 : μ = ENNReal.ofReal (g ^ finrank ℝ V) • Measure.map (g • ·) μ := by
    rw [h1, smul_smul, abs_of_pos (inv_pos.2 hpos), ← ENNReal.ofReal_mul hpos.le,
      mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul]
  conv_rhs => rw [h2]
  rw [lintegral_smul_measure, lintegral_map hm (measurable_const_smul g)]
  congr 1
  have : ∀ y : V, Φ (g⁻¹ • (g • y) - w) = Φ (y - w) := by
    intro y; rw [inv_smul_smul₀ hg.ne']
  simp_rw [this]
  exact (lintegral_sub_right_eq_self (μ := μ) Φ w).symm

end UVLean
