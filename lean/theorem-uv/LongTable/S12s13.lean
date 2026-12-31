/- Reply 33, `inst`, final assembly (part 1): `SmallFamK` and Theorem F (full integral) for `Ucfg N 1 V_c`.  No `sorry`. -/
import LongTable.S12p6
import LongTable.S12s12
import LongTable.S12o1

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)
variable {E : LieEst Lg} {E3 : LieEst3 Lg} {hρ : 1 ≤ Lg.ρ}

/-- `SmallFamK` from the numerical condition on the cube torus -/
theorem SmallFamK_Ucfg (N ϱ R : ℕ) [NeZero N] (m : Fin 3 → Fin 3 → ZP → ℝ) (g s0 : ℝ) (hs0 : 0 ≤ s0) (r : ℕ)
    (Ns0 : NumS Lg E E3 hρ R m N (4 * s0)) (hnW0 : ∀ i, Ns0.W + R + 1 ≤ tor0 N ϱ i) :
    SmallFamK Lg R m g N r (tor0 N ϱ) s0 := by
  intro Vc hV
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hh : ∀ i, tor0 N ϱ i = N * cn (tor0 N ϱ) N i := fun i => by
    show N * (2 * ϱ + 6) = N * (tor0 N ϱ i / N)
    rw [tor0_div]
  have hn : ∀ i, 0 < cn (tor0 N ϱ) N i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  have hn2 : ∀ i, 2 ≤ cn (tor0 N ϱ) N i := fun i => by
    show 2 ≤ tor0 N ϱ i / N
    rw [tor0_div]; omega
  exact Pkg_Ucfg Lg N R m (4 * s0) Ns0 g r hN hh hn hn2 hnW0 Vc
    (fun z I => plaq_of_links Lg Ns0.E Vc s0 hV z I)

end Blk
end Lat3
end UVLean
