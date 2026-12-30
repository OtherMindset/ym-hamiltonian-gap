/- Reply 22, A5, part 3: Haar measure in the coordinates `h = expo(g x)`. No `sorry`. -/
import LongTable.S10i2
import LongTable.S10d3

open MeasureTheory
open scoped ENNReal

namespace UVLean
namespace Lat3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (Lg : LieData G)

theorem lintegral_smul_scale (g : ℝ) (hg : 0 < g) (φ : Lg.𝔤 → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ (g • x) = ENNReal.ofReal ((g ^ Module.finrank ℝ Lg.𝔤)⁻¹) * ∫⁻ y, φ y := by
  have h := Measure.map_addHaar_smul (volume : Measure Lg.𝔤) hg.ne'
  have h1 : ∫⁻ y, φ y ∂(Measure.map (fun x : Lg.𝔤 => g • x) volume) = ∫⁻ x, φ (g • x) :=
    lintegral_map hφ (measurable_const_smul g)
  rw [← h1, h, lintegral_smul_measure, smul_eq_mul, abs_of_pos (by positivity)]

/-- the chart domain -/
def Sexp : Set G := {h | Lg.dist1 h < 1 / 4 ∧ ‖Lg.Log h‖ ≤ 1 / 8}

theorem measurableSet_Sexp : MeasurableSet (Sexp Lg) :=
  (measurableSet_lt (Lg.dist1_cont.measurable) measurable_const).inter
    (measurableSet_le (Lg.Log_meas.norm) measurable_const)

theorem haar_scaled (E3 : LieEst3 Lg) (cG : ℝ) (j : Lg.𝔤 → ℝ) (hcG : 0 < cG) (hjm : Measurable j)
    (hint : ∀ f : G → ENNReal, Measurable f →
      (∀ h, f h ≠ 0 → Lg.dist1 h < 1 / 4 ∧ ‖Lg.Log h‖ ≤ 1 / 8) →
      ∫⁻ h, f h ∂(haarP G) =
        ENNReal.ofReal cG * ∫⁻ y in {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}, f (Lg.expo y) * ENNReal.ofReal (j y))
    (g : ℝ) (hg : 0 < g) :
    (haarP G).restrict (Sexp Lg) =
      (((volume : Measure Lg.𝔤).restrict {x : Lg.𝔤 | ‖g • x‖ ≤ 1 / 8}).withDensity
        (fun x => ENNReal.ofReal (cG * g ^ Module.finrank ℝ Lg.𝔤 * j (g • x)))).map
        (fun x : Lg.𝔤 => Lg.expo (g • x)) := by
  have hmexp : Measurable (fun x : Lg.𝔤 => Lg.expo (g • x)) :=
    Lg.expo_cont.measurable.comp (measurable_const_smul g)
  refine Measure.ext fun A hA => ?_
  rw [Measure.restrict_apply hA, Measure.map_apply hmexp hA]
  have hB : MeasurableSet {x : Lg.𝔤 | ‖g • x‖ ≤ 1 / 8} :=
    measurableSet_le ((measurable_const_smul g).norm) measurable_const
  rw [withDensity_apply _ (hmexp hA), Measure.restrict_restrict (hmexp hA)]
  -- left side
  have hL : (haarP G) (A ∩ Sexp Lg) = ENNReal.ofReal cG *
      ∫⁻ y in {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}, A.indicator (fun _ => (1 : ℝ≥0∞)) (Lg.expo y) * ENNReal.ofReal (j y) := by
    rw [← lintegral_indicator_one (hA.inter (measurableSet_Sexp Lg))]
    have := hint ((A ∩ Sexp Lg).indicator (1 : G → ℝ≥0∞))
      (measurable_one.indicator (hA.inter (measurableSet_Sexp Lg))) (by
        intro h hh
        by_contra hc
        apply hh
        rw [Set.indicator_of_notMem]
        intro hmem
        exact hc hmem.2)
    rw [this]
    congr 1
    refine setLIntegral_congr_fun (measurableSet_le measurable_norm measurable_const) (fun y hy => ?_)
    have hy' : ‖y‖ ≤ 1 / 8 := hy
    have hmem : Lg.expo y ∈ Sexp Lg := ⟨E3.dist_expo_lt y hy', by rw [E3.Log_expo y hy']; exact hy'⟩
    by_cases hA' : Lg.expo y ∈ A
    · simp [Set.indicator, hA', hmem]
    · simp [Set.indicator, hA']
  rw [hL]
  -- right side
  set φ : Lg.𝔤 → ℝ≥0∞ := fun y => ({y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}).indicator
    (fun y => A.indicator (fun _ => (1 : ℝ≥0∞)) (Lg.expo y) * ENNReal.ofReal (j y)) y with hφ
  have hφm : Measurable φ := by
    refine Measurable.indicator ?_ (measurableSet_le measurable_norm measurable_const)
    exact (measurable_const.indicator hA |>.comp Lg.expo_cont.measurable).mul
      (ENNReal.measurable_ofReal.comp hjm)
  have e1 : ∫⁻ y in {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}, A.indicator (fun _ => (1 : ℝ≥0∞)) (Lg.expo y) * ENNReal.ofReal (j y)
      = ∫⁻ y, φ y := by
    rw [← lintegral_indicator (measurableSet_le measurable_norm measurable_const)]
  have hDpos : 0 < cG * g ^ Module.finrank ℝ Lg.𝔤 := by positivity
  have hmeas2 : MeasurableSet ((fun x : Lg.𝔤 => Lg.expo (g • x)) ⁻¹' A ∩ {x : Lg.𝔤 | ‖g • x‖ ≤ 1 / 8}) :=
    (hmexp hA).inter hB
  have e2 : ∫⁻ x in (fun x : Lg.𝔤 => Lg.expo (g • x)) ⁻¹' A ∩ {x : Lg.𝔤 | ‖g • x‖ ≤ 1 / 8},
      ENNReal.ofReal (cG * g ^ Module.finrank ℝ Lg.𝔤 * j (g • x)) =
      ∫⁻ x, ENNReal.ofReal (cG * g ^ Module.finrank ℝ Lg.𝔤) * φ (g • x) := by
    rw [← lintegral_indicator hmeas2]
    refine lintegral_congr fun x => ?_
    by_cases h1 : Lg.expo (g • x) ∈ A
    · by_cases h2 : ‖g • x‖ ≤ 1 / 8
      · have hm : x ∈ (fun x : Lg.𝔤 => Lg.expo (g • x)) ⁻¹' A ∩ {x : Lg.𝔤 | ‖g • x‖ ≤ 1 / 8} := ⟨h1, h2⟩
        rw [Set.indicator_of_mem hm]
        simp only [hφ, Set.indicator, Set.mem_setOf_eq, h2, h1, if_true, one_mul]
        rw [ENNReal.ofReal_mul hDpos.le]
      · have hm : x ∉ (fun x : Lg.𝔤 => Lg.expo (g • x)) ⁻¹' A ∩ {x : Lg.𝔤 | ‖g • x‖ ≤ 1 / 8} :=
          fun hh => h2 hh.2
        rw [Set.indicator_of_notMem hm]
        have h2' : ¬ ‖g • x‖ ≤ 8⁻¹ := by rwa [one_div] at h2
        simp [hφ, Set.indicator, h2']
    · have hm : x ∉ (fun x : Lg.𝔤 => Lg.expo (g • x)) ⁻¹' A ∩ {x : Lg.𝔤 | ‖g • x‖ ≤ 1 / 8} :=
        fun hh => h1 hh.1
      rw [Set.indicator_of_notMem hm]
      simp [hφ, Set.indicator, h1]
  have hφg : Measurable (fun x : Lg.𝔤 => φ (g • x)) := hφm.comp (measurable_const_smul g)
  rw [e1, e2, lintegral_const_mul _ hφg,
    lintegral_smul_scale Lg g hg φ hφm, ← mul_assoc, ← ENNReal.ofReal_mul hDpos.le]
  congr 2
  field_simp

end Lat3
end UVLean
