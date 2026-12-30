/- Reply 23, B2 (part 9): the form `(f·η').map dec = w·η`. No `sorry`. -/
import LongTable.S8m8

open MeasureTheory
open scoped ENNReal

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

/-- **B2, measure form.** For measurable gauge-invariant `f ≥ 0`:
`(f·η').map dec = w·η` with `w(V) = ∫ f(U(h,V)) dη'(h)`. -/
theorem B2_map (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (f : Conf n' G → ℝ≥0∞) (hf : Measurable f)
    (hg : ∀ (g : Site n' → G) (U : Conf n' G), f (gact g U) = f U) :
    Measure.map (dec N h) ((eta n' G).withDensity f) =
      (eta n G).withDensity (fun V => ∫⁻ hh, f (Ucfg N hh V) ∂(eta n' G)) := by
  haveI : IsProbabilityMeasure (eta n' G) := by unfold eta; infer_instance
  have hm : Measurable (dec (G := G) N h) := (dec_continuous N h).measurable
  refine Measure.ext (fun A hA => ?_)
  rw [Measure.map_apply hm hA, withDensity_apply _ (hm hA), withDensity_apply _ hA,
    ← lintegral_indicator (hm hA), ← lintegral_indicator hA]
  have hB := B2 (n := n) N hN h hn (A.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hA)
    f hf hg
  have e1 : ∀ U : Conf n' G, (dec N h ⁻¹' A).indicator f U =
      A.indicator (fun _ => (1 : ℝ≥0∞)) (dec N h U) * f U := by
    intro U
    by_cases hU : dec N h U ∈ A <;> simp [Set.indicator, hU]
  have e2 : ∀ V : Conf n G, A.indicator (fun V => ∫⁻ hh, f (Ucfg N hh V) ∂(eta n' G)) V =
      ∫⁻ hh, A.indicator (fun _ => (1 : ℝ≥0∞)) V * f (Ucfg N hh V) ∂(eta n' G) := by
    intro V
    by_cases hV : V ∈ A
    · simp [Set.indicator, hV]
    · simp [Set.indicator, hV]
  simp only [e1, e2]
  exact hB

end Blk
end Lat3
end UVLean

#print axioms UVLean.Lat3.Blk.B2_map
