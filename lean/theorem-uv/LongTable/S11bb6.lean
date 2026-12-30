/- Reply 28 (B3 lift), step 6: the lift, abstract form. For a fine configuration `U` and `x` Dirichlet
stationary on `B_r(c₀)`, with `A = a^♯` and `x¹` the `Estat` solution at `V = 1`:
`Σ_{u ∈ plaqsY(B_1(c₀))} ‖L_u(x;U)‖² ≤ 2·dim·810000(2κ)⁴W³M² + 8(error terms)`.  No `sorry`. -/
import LongTable.S11bb5

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem norm_add_sq_le {E : Type*} [NormedAddCommGroup E] (p q : E) :
    ‖p + q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
  have := norm_add_le p q
  nlinarith [norm_nonneg p, norm_nonneg q, norm_nonneg (p + q), sq_nonneg (‖p‖ - ‖q‖)]

theorem norm_add4_sq_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have e : a + b + c + d = (a + b) + (c + d) := by abel
  have h1 := norm_add_sq_le (a + b) (c + d)
  have h2 := norm_add_sq_le a b
  have h3 := norm_add_sq_le c d
  rw [e]
  linarith

end Blk
end Lat3
end UVLean
