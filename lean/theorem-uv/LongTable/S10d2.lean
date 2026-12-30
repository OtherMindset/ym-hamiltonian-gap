/- Reply 22, job A1(2), U(1): `∫ f dh = c_G ∫_{|y|≤1/8} f(exp y) dy` (so `j = 1`). No `sorry`. -/
import LongTable.S10a2
import LongTable.HaarTwoSided

open MeasureTheory MeasureTheory.Measure Set

namespace UVLean
namespace Lat3
namespace LieU1

local notation "T2" => (2 * Real.pi)

instance : Fact (0 < T2) := ⟨by positivity⟩

noncomputable def nuC : Measure Circle :=
  Measure.map (AddCircle.toCircle : AddCircle T2 → Circle) volume

theorem toCircle_surj (z : Circle) : ∃ a : AddCircle T2, AddCircle.toCircle a = z := by
  refine ⟨((Complex.arg (z : ℂ) : ℝ) : AddCircle T2), ?_⟩
  rw [AddCircle.toCircle_apply_mk]
  have : (2 * Real.pi / T2 : ℝ) = 1 := by field_simp
  rw [this, one_mul, ← Circle.coe_inj, Circle.coe_exp, ← Circle.coe_exp, Circle.exp_arg]

theorem nuC_leftInv : IsMulLeftInvariant nuC := by
  refine ⟨fun z => ?_⟩
  obtain ⟨a, rfl⟩ := toCircle_surj z
  have hm : Measurable (AddCircle.toCircle : AddCircle T2 → Circle) :=
    AddCircle.continuous_toCircle.measurable
  unfold nuC
  rw [Measure.map_map (measurable_const_mul _) hm]
  have : ((fun x : Circle => AddCircle.toCircle a * x) ∘ (AddCircle.toCircle : AddCircle T2 → Circle))
      = (AddCircle.toCircle : AddCircle T2 → Circle) ∘ (fun x => a + x) := by
    funext x; simp [AddCircle.toCircle_add]
  rw [this, ← Measure.map_map hm (measurable_const_add a)]
  rw [(measurePreserving_add_left volume a).map_eq]

theorem nuC_univ : nuC Set.univ = ENNReal.ofReal T2 := by
  have hm : Measurable (AddCircle.toCircle : AddCircle T2 → Circle) :=
    AddCircle.continuous_toCircle.measurable
  unfold nuC
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, AddCircle.measure_univ]

theorem haarP_eq_nuC : haarP Circle = (ENNReal.ofReal T2)⁻¹ • nuC := by
  haveI := nuC_leftInv
  have h1 : ((ENNReal.ofReal T2)⁻¹ • nuC) Set.univ = 1 := by
    rw [Measure.smul_apply, nuC_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top
  haveI : IsProbabilityMeasure ((ENNReal.ofReal T2)⁻¹ • nuC) := ⟨h1⟩
  exact (eq_haarP_of_leftInv Circle _).symm

theorem lintegral_haarC (f : Circle → ENNReal) (hf : Measurable f) :
    ∫⁻ h, f h ∂(haarP Circle) = (ENNReal.ofReal T2)⁻¹ * ∫⁻ θ in Ioc (-Real.pi) Real.pi, f (Circle.exp θ) := by
  have hm : Measurable (AddCircle.toCircle : AddCircle T2 → Circle) :=
    AddCircle.continuous_toCircle.measurable
  rw [haarP_eq_nuC, lintegral_smul_measure, smul_eq_mul]
  congr 1
  unfold nuC
  rw [lintegral_map hf hm]
  have hp := AddCircle.measurePreserving_mk T2 (-Real.pi)
  have e : -Real.pi + T2 = Real.pi := by ring
  rw [e] at hp
  have hc := hp.lintegral_comp (hf.comp hm)
  simp only [Function.comp] at hc
  rw [← hc]
  refine lintegral_congr fun θ => ?_
  show f (AddCircle.toCircle (θ : AddCircle T2)) = f (Circle.exp θ)
  rw [AddCircle.toCircle_apply_mk]
  have : (2 * Real.pi / T2 : ℝ) = 1 := by field_simp
  rw [this, one_mul]

end LieU1

theorem haar_exp_U1 : ∃ cG : ℝ, 0 < cG ∧ ∀ f : Circle → ENNReal, Measurable f →
    (∀ h, f h ≠ 0 → lieU1.dist1 h < 1 / 4 ∧ ‖lieU1.Log h‖ ≤ 1 / 8) →
    ∫⁻ h, f h ∂(haarP Circle) =
      ENNReal.ofReal cG * ∫⁻ y in {y : lieU1.𝔤 | ‖y‖ ≤ 1 / 8}, f (lieU1.expo y) * ENNReal.ofReal 1 := by
  refine ⟨1 / (2 * Real.pi), by positivity, fun f hf hs => ?_⟩
  rw [LieU1.lintegral_haarC f hf]
  have hB : MeasurableSet {y : ℝ | ‖y‖ ≤ 1 / 8} := measurableSet_le measurable_norm measurable_const
  have hI : MeasurableSet (Set.Ioc (-Real.pi) Real.pi) := measurableSet_Ioc
  have hsub : {y : ℝ | ‖y‖ ≤ 1 / 8} ⊆ Set.Ioc (-Real.pi) Real.pi := by
    intro y hy
    have := abs_le.1 (show |y| ≤ 1 / 8 by simpa using hy)
    constructor <;> linarith [Real.pi_gt_three]
  have hg : Measurable fun y : ℝ => f (Circle.exp y) :=
    hf.comp (Circle.exp.continuous.measurable)
  have step : ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, f (Circle.exp θ)
      = ∫⁻ y in {y : ℝ | ‖y‖ ≤ 1 / 8}, f (Circle.exp y) := by
    have e1 : ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, f (Circle.exp θ)
        = ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, {y : ℝ | ‖y‖ ≤ 1 / 8}.indicator (fun y => f (Circle.exp y)) θ := by
      refine setLIntegral_congr_fun hI fun θ hθ => ?_
      by_cases hb : θ ∈ {y : ℝ | ‖y‖ ≤ 1 / 8}
      · rw [Set.indicator_of_mem hb]
      · rw [Set.indicator_of_notMem hb]
        by_contra hne
        have := (hs _ hne).2
        have ha : Complex.arg ((Circle.exp θ : Circle) : ℂ) = θ := by
          rw [Circle.coe_exp, Complex.exp_mul_I]
          exact Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2⟩
        apply hb
        show ‖θ‖ ≤ 1 / 8
        have h2 : ‖lieU1.Log (Circle.exp θ)‖ = ‖θ‖ := by
          show ‖Complex.arg ((Circle.exp θ : Circle) : ℂ)‖ = ‖θ‖
          rw [ha]
        rw [← h2]; exact this
    rw [e1, lintegral_indicator hB, Measure.restrict_restrict hB, Set.inter_eq_left.2 hsub]
  rw [step]
  have : (ENNReal.ofReal (2 * Real.pi))⁻¹ = ENNReal.ofReal (1 / (2 * Real.pi)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div]
  rw [this]
  simp only [ENNReal.ofReal_one, mul_one]
  rfl

end Lat3
end UVLean
