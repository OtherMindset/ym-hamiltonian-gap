/- Reply 25, C4 (abstract part 1): Gaussian tails via the scaling lemma. No `sorry`. -/
import LongTable.S11s4

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem tail_quarter {s : E → ℝ} (hs : PD s) (T : ℝ) :
    ∫ x in {x | T < s x}, gw s x ∂μ ≤ Real.exp (-(T / 4)) * ((Real.sqrt 2) ^ finrank ℝ E * Zg μ s) := by
  have hq := Zg_quarter μ hs
  have iq : Integrable (fun x => Real.exp (-((1 / 4) * s x))) μ := hs.integrable μ (by norm_num)
  have hm : MeasurableSet {x | T < s x} := measurableSet_lt measurable_const hs.cont.measurable
  calc ∫ x in {x | T < s x}, gw s x ∂μ
      ≤ ∫ x in {x | T < s x}, Real.exp (-(T / 4)) * Real.exp (-((1 / 4) * s x)) ∂μ := by
        refine setIntegral_mono_on (gw_integrable μ hs).integrableOn
          ((iq.const_mul _).integrableOn) hm fun x hx => ?_
        simp only [gw, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by simp only [Set.mem_setOf_eq] at hx; linarith)
    _ ≤ ∫ x, Real.exp (-(T / 4)) * Real.exp (-((1 / 4) * s x)) ∂μ :=
        setIntegral_le_integral (iq.const_mul _) (Filter.Eventually.of_forall fun x => by positivity)
    _ = _ := by rw [integral_const_mul, hq]

theorem tail_threeeighth {s : E → ℝ} (hs : PD s) (T : ℝ) :
    ∫ x in {x | T < s x}, Real.exp (-((3 / 8) * s x)) ∂μ ≤
      Real.exp (-(T / 8)) * ((Real.sqrt 2) ^ finrank ℝ E * Zg μ s) := by
  have hq := Zg_quarter μ hs
  have iq : Integrable (fun x => Real.exp (-((1 / 4) * s x))) μ := hs.integrable μ (by norm_num)
  have i3 : Integrable (fun x => Real.exp (-((3 / 8) * s x))) μ := hs.integrable μ (by norm_num)
  have hm : MeasurableSet {x | T < s x} := measurableSet_lt measurable_const hs.cont.measurable
  calc ∫ x in {x | T < s x}, Real.exp (-((3 / 8) * s x)) ∂μ
      ≤ ∫ x in {x | T < s x}, Real.exp (-(T / 8)) * Real.exp (-((1 / 4) * s x)) ∂μ := by
        refine setIntegral_mono_on i3.integrableOn ((iq.const_mul _).integrableOn) hm fun x hx => ?_
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.2 (by simp only [Set.mem_setOf_eq] at hx; linarith)
    _ ≤ ∫ x, Real.exp (-(T / 8)) * Real.exp (-((1 / 4) * s x)) ∂μ :=
        setIntegral_le_integral (iq.const_mul _) (Filter.Eventually.of_forall fun x => by positivity)
    _ = _ := by rw [integral_const_mul, hq]

end Gauss
end UVLean
