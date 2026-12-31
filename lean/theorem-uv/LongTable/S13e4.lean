/- Reply 33, job K3: lemma P, the product form of `LieJac`. No `sorry`. -/
import LongTable.S10d1
import LongTable.S13e3

open MeasureTheory MeasureTheory.Measure

namespace UVLean
namespace Lat3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] (Lg : LieData G)

/-- the one-link statement `LieJac`, with its constants `cG`, `j`, as a measure identity -/
theorem haar_restrict_chart {cG : ℝ} {j : Lg.𝔤 → ℝ} (hcG : 0 < cG) (hj : Measurable j)
    (hf : ∀ f : G → ENNReal, Measurable f →
      (∀ h, f h ≠ 0 → Lg.dist1 h < 1 / 4 ∧ ‖Lg.Log h‖ ≤ 1 / 8) →
      ∫⁻ h, f h ∂(haarP G) =
        ENNReal.ofReal cG * ∫⁻ y in {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}, f (Lg.expo y) * ENNReal.ofReal (j y)) :
    (haarP G).restrict {h | Lg.dist1 h < 1 / 4 ∧ ‖Lg.Log h‖ ≤ 1 / 8} =
      ((ENNReal.ofReal cG • ((volume.restrict {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}).withDensity
        (fun y => ENNReal.ofReal (j y)))).map Lg.expo).restrict {h | Lg.dist1 h < 1 / 4 ∧ ‖Lg.Log h‖ ≤ 1 / 8} := by
  set Ch : Set G := {h | Lg.dist1 h < 1 / 4 ∧ ‖Lg.Log h‖ ≤ 1 / 8} with hCh
  set B : Set Lg.𝔤 := {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8} with hB
  have mCh : MeasurableSet Ch :=
    (measurableSet_lt Lg.dist1_cont.measurable measurable_const).inter
      (measurableSet_le Lg.Log_meas.norm measurable_const)
  have mB : MeasurableSet B := measurableSet_le measurable_norm measurable_const
  have mρ : Measurable (fun y => ENNReal.ofReal (j y)) := ENNReal.measurable_ofReal.comp hj
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    Measure.map_apply Lg.expo_cont.measurable (hs.inter mCh)]
  have h1 := hf ((s ∩ Ch).indicator 1) (measurable_one.indicator (hs.inter mCh))
    (fun h hh => by
      by_contra hc
      exact hh (Set.indicator_of_notMem (fun hm => hc hm.2) _))
  rw [lintegral_indicator (hs.inter mCh)] at h1
  simp only [Pi.one_apply, setLIntegral_one] at h1
  rw [Measure.smul_apply, withDensity_apply _ (Lg.expo_cont.measurable (hs.inter mCh)), smul_eq_mul]
  rw [h1]
  congr 1
  rw [← lintegral_indicator (Lg.expo_cont.measurable (hs.inter mCh))]
  refine lintegral_congr (fun y => ?_)
  by_cases hy : y ∈ Lg.expo ⁻¹' (s ∩ Ch)
  · rw [Set.indicator_of_mem (show Lg.expo y ∈ s ∩ Ch from hy)]
    rw [Set.indicator_of_mem hy]
    simp
  · rw [Set.indicator_of_notMem (show Lg.expo y ∉ s ∩ Ch from hy)]
    simp
    exact (Set.indicator_of_notMem (show y ∉ Lg.expo ⁻¹' s ∩ Lg.expo ⁻¹' Ch from hy) _).symm

end Lat3
end UVLean
