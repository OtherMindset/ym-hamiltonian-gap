/- Reply 33, job K3: translation invariance of the product Haar measure. No `sorry`. -/
import LongTable.S10d1

open MeasureTheory MeasureTheory.Measure

namespace UVLean
namespace Lat3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G]

theorem pi_translate_mp (E : Type) [Fintype E] (p q : E → G) :
    MeasurePreserving (fun (k : E → G) (e : E) => p e * k e * q e)
      (Measure.pi (fun _ : E => haarP G)) (Measure.pi (fun _ : E => haarP G)) := by
  refine measurePreserving_pi (fun _ : E => haarP G) (fun _ : E => haarP G)
    (f := fun e (x : G) => p e * x * q e) (fun e => ?_)
  have h1 : MeasurePreserving (fun x : G => p e * x) (haarP G) (haarP G) := measurePreserving_mul_left _ _
  have h2 : MeasurePreserving (fun x : G => x * q e) (haarP G) (haarP G) := measurePreserving_mul_right _ _
  exact h2.comp h1

theorem lintegral_pi_translate (E : Type) [Fintype E] (p q : E → G) (f : (E → G) → ENNReal)
    (hf : Measurable f) :
    ∫⁻ h, f h ∂(Measure.pi (fun _ : E => haarP G)) =
      ∫⁻ k, f (fun e => p e * k e * q e) ∂(Measure.pi (fun _ : E => haarP G)) := by
  have := (pi_translate_mp (G := G) E p q).lintegral_comp hf
  exact this.symm

end Lat3
end UVLean
