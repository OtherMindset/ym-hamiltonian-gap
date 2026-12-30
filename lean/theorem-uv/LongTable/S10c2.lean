/- Reply 22, job A1(2), part 11: the Haar measure of `SU(2)` in exponential coordinates. No `sorry`. -/
import LongTable.S10c1

open MeasureTheory MeasureTheory.Measure

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

local notation "ℍ" => Quaternion ℝ

/-- `j(y) = (sin(|y|/2)/(|y|/2))²` -/
noncomputable def jS (y : P) : ℝ := (Real.sinc (‖y‖ / 2)) ^ 2

theorem measurable_jS : Measurable jS := by
  have : Continuous jS := ((Real.continuous_sinc.comp (continuous_norm.div_const 2)).pow 2)
  exact this.measurable

theorem Kf_norm {y : P} (hy : 0 < ‖y‖) : Kf (‖y‖ ^ 2) = (1 / 2) * Real.sinc (‖y‖ / 2) := by
  rw [Kf_eq_sinc (by positivity), Real.sqrt_sq (norm_nonneg _)]

theorem Kf_sq_norm {y : P} (hy : 0 < ‖y‖) : Kf (‖y‖ ^ 2) ^ 2 = jS y / 4 := by
  rw [Kf_norm hy]; unfold jS; ring

instance : Nontrivial P := ⟨⟨0, ⟨⟨0, 1, 0, 0⟩, rfl⟩, by
  intro h
  have := congrArg (fun x : P => (x : ℍ).imI) h
  simp at this⟩⟩

theorem dom_iff (w : ℍ) : w ∈ Dom ↔ (1 < w.re ∧ w.re < 2) ∧ (0 < ‖imP w‖ ∧ ‖imP w‖ ≤ 1 / 8) := by
  have h : ‖imP w‖ = Real.sqrt (tq w) := norm_imq w
  have hn : ‖imP w‖ ^ 2 = tq w := norm_imq_sq w
  unfold Dom
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, b, c, d⟩
    refine ⟨⟨a, b⟩, ?_, ?_⟩
    · rw [h]; exact Real.sqrt_pos.2 c
    · rw [h]
      calc Real.sqrt (tq w) ≤ Real.sqrt ((1 / 8) ^ 2) := Real.sqrt_le_sqrt d
        _ = 1 / 8 := Real.sqrt_sq (by norm_num)
  · rintro ⟨⟨a, b⟩, c, d⟩
    refine ⟨a, b, ?_, ?_⟩
    · rw [← hn]; positivity
    · rw [← hn]; nlinarith [norm_nonneg (imP w)]

/-- the radial factor -/
noncomputable def Af (a : ℝ) : ENNReal := if 1 < a ∧ a < 2 then ENNReal.ofReal (a ^ 3 / 2) else 0

theorem measurable_Af : Measurable Af := by
  unfold Af
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact (measurableSet_lt measurable_const measurable_id).inter (measurableSet_lt measurable_id measurable_const)

theorem Af_eq : Af = (Set.Ioo (1 : ℝ) 2).indicator (fun a => ENNReal.ofReal (a ^ 3 / 2)) := by
  funext a
  unfold Af
  by_cases h : 1 < a ∧ a < 2
  · rw [if_pos h, Set.indicator_of_mem (show a ∈ Set.Ioo (1 : ℝ) 2 from h)]
  · rw [if_neg h, Set.indicator_of_notMem (show a ∉ Set.Ioo (1 : ℝ) 2 from h)]

theorem Af_lint : ∫⁻ a, Af a = ∫⁻ a in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (a ^ 3 / 2) := by
  rw [Af_eq, lintegral_indicator measurableSet_Ioo]

theorem Af_lint_pos : 0 < ∫⁻ a, Af a := by
  rw [Af_lint]
  calc (0 : ENNReal) < ∫⁻ a in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (1 / 2) := by
        rw [setLIntegral_const, Real.volume_Ioo]
        simp
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioo (fun a ha => ?_)
        apply ENNReal.ofReal_le_ofReal
        have : 1 < a := ha.1
        nlinarith [mul_pos (by linarith : (0:ℝ) < a) (by linarith : (0:ℝ) < a)]

theorem Af_lint_fin : ∫⁻ a, Af a < ⊤ := by
  rw [Af_lint]
  calc ∫⁻ a in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (a ^ 3 / 2) ≤ ∫⁻ a in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal 4 := by
        refine setLIntegral_mono' measurableSet_Ioo (fun a ha => ?_)
        apply ENNReal.ofReal_le_ofReal
        have h1 : 1 < a := ha.1
        have h2 : a < 2 := ha.2
        nlinarith [mul_pos (by linarith : (0:ℝ) < a) (by linarith : (0:ℝ) < a)]
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end LieSU2
end Lat3
end UVLean
