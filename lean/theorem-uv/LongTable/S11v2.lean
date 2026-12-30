/- Reply 26, job G4 (part 2): the Gaussian law as a probability measure, its moment generating function
`E[e^{tℓ}] = e^{t²σ²/2}`, `ℓ = b(v,·)`, `σ² = b(v,v)`. No `sorry`. -/
import LongTable.S11v1
import Mathlib.Probability.Moments.MGFAnalytic

open MeasureTheory Module Real ProbabilityTheory

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- the Gaussian law `γ_a` -/
noncomputable def gam (a : E → ℝ) : Measure E :=
  μ.withDensity (fun x => ENNReal.ofReal (gw a x / Zg μ a))

theorem gam_integral {a : E → ℝ} (h : PD a) (g : E → ℝ) : ∫ x, g x ∂(gam μ a) = Eav μ a g := by
  unfold gam Eav
  have hm : Measurable (fun x => ENNReal.ofReal (gw a x / Zg μ a)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have : Measurable (gw a) := (Real.measurable_exp.comp (measurable_const.mul h.cont.measurable).neg)
    exact this.div_const _
  rw [integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have : 0 ≤ gw a x / Zg μ a := div_nonneg (Real.exp_pos _).le (Zg_pos μ h).le
  simp only [smul_eq_mul, ENNReal.toReal_ofReal this]
  ring

theorem gam_prob {a : E → ℝ} (h : PD a) : IsProbabilityMeasure (gam μ a) := by
  constructor
  unfold gam
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hn := normalised μ h
  have hnn : 0 ≤ᵐ[μ] fun x => gw a x / Zg μ a :=
    Filter.Eventually.of_forall fun x => div_nonneg (Real.exp_pos _).le (Zg_pos μ h).le
  rw [← ofReal_integral_eq_lintegral_ofReal hn.1 hnn, hn.2]
  simp

end Gauss
end UVLean
