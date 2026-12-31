/- Reply 29, T5/T6: `Z_c` of two tori (the case `A = {c}`).  No `sorry`. -/
import LongTable.S12k5
import LongTable.S12j2

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Gauss

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure]

theorem Z_single (own : α → ι) (a : ∀ c, ({x // own x = c} → V) → ℝ) (c : ι) :
    Zg (Measure.pi fun _ : {x // own x = c} => μ) (a c) =
      ∫ z, Real.exp (-((1 / 2) * wAo own a {c} z)) ∂(Measure.pi fun _ : {e // inAo own {c} e = true} => μ) := by
  let e0 : {e // inAo own {c} e = true} ≃ {f // own f = c} :=
    Equiv.subtypeEquivRight (fun e => by simp [inAo])
  have := integral_transport μ e0 (fun ξ => Real.exp (-((1 / 2) * a c ξ)))
  unfold Zg gw
  rw [← this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  congr 3
  unfold wAo
  rw [Finset.sum_singleton]
  congr 1
  funext e
  have : inAo own {c} e.1 = true := by simp [inAo, e.2]
  simp [extAo, this, e0]
  rfl

end Gauss
end UVLean
