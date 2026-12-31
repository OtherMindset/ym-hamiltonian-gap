/- Reply 33, job K3: real-valued comparison of the two truncated Gaussian integrals. No `sorry`. -/
import LongTable.S13g2

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

/-- splitting an integral against a probability density over a set and its complement -/
theorem split_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X} {p f : X → ℝ}
    (hp : Integrable p μ) (hint : ∫ y, p y ∂μ = 1) {s : Set X} (hs : MeasurableSet s)
    (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ p y) :
    0 ≤ ∫ y, f y ∂μ - ∫ y in s, f y ∂μ ∧
      ∫ y, f y ∂μ - ∫ y in s, f y ∂μ ≤ 1 - ∫ y in s, p y ∂μ := by
  have hfi : Integrable f μ :=
    hp.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_of_nonneg (h0 y)]; exact h1 y))
  have e1 := integral_add_compl hs hfi
  have e2 := integral_add_compl hs hp
  have a1 : 0 ≤ ∫ y in sᶜ, f y ∂μ := setIntegral_nonneg hs.compl (fun y _ => h0 y)
  have a2 : ∫ y in sᶜ, f y ∂μ ≤ ∫ y in sᶜ, p y ∂μ :=
    setIntegral_mono hfi.integrableOn hp.integrableOn h1
  constructor <;> linarith

end K3
end Lat3
end UVLean
