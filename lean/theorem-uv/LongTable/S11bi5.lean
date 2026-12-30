/- Reply 29, B3 complete: the hypotheses `hxK`, `hAK`, `hP`, `hSx` of `B3_final` are derived from the `ℓ²` bound
`x_l2`, `nx1_asharp_le`, positivity and the parallelogram inequality. What remains as hypotheses is the packaged fact (1):
`hpsd` (positivity of `qb`), `hCoerU` (coercivity of `Hb` for `Ucfg N 1 V`) and `hUp` (upper bound of `Hb`). No `sorry`. -/
import LongTable.S11bi4
import LongTable.S11bh4

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem sq_sub_le (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)] (a b : Link n' → Lg.𝔤) (A B : ℝ)
    (ha : ∑ l, ‖a l‖ ^ 2 ≤ A) (hb : ∑ l, ‖b l‖ ^ 2 ≤ B) :
    ∑ l, ‖(a - b) l‖ ^ 2 ≤ 2 * A + 2 * B := by
  have : ∀ l, ‖(a - b) l‖ ^ 2 ≤ 2 * ‖a l‖ ^ 2 + 2 * ‖b l‖ ^ 2 := fun l => by
    have := norm_sub_le (a l) (b l)
    simp only [Pi.sub_apply]
    nlinarith [norm_nonneg (a l), norm_nonneg (b l), sq_nonneg (‖a l‖ - ‖b l‖), norm_nonneg (a l - b l)]
  calc ∑ l, ‖(a - b) l‖ ^ 2 ≤ ∑ l, (2 * ‖a l‖ ^ 2 + 2 * ‖b l‖ ^ 2) := Finset.sum_le_sum fun l _ => this l
    _ = 2 * ∑ l, ‖a l‖ ^ 2 + 2 * ∑ l, ‖b l‖ ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by linarith

end Blk
end Lat3
end UVLean
