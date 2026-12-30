/- Reply 25, C4: `Z(Σ_c a_c) = Π_c Z_c` and the product structure of `γ`. No `sorry`. -/
import LongTable.S11u5
import LongTable.S11u1

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι] (own : α → ι)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- the sum of the block forms `a_c` of the fibre restrictions -/
def sumFib (a : ∀ c, ({x // own x = c} → V) → ℝ) (x : α → V) : ℝ :=
  ∑ c, a c (fun f => x f.1)

theorem Zg_sumFib (a : ∀ c, ({x // own x = c} → V) → ℝ) :
    Zg (Measure.pi fun _ : α => μ) (sumFib own a) =
      ∏ c, Zg (Measure.pi fun _ : {x // own x = c} => μ) (a c) := by
  unfold Zg
  have h : ∀ x : α → V, gw (sumFib own a) x = ∏ c, gw (a c) (fun f : {x // own x = c} => x f.1) := by
    intro x
    simp only [gw, sumFib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Real.exp_sum]
  simp_rw [h]
  exact integral_fibre_prod own μ (fun c y => gw (a c) y)

end Gauss
end UVLean
