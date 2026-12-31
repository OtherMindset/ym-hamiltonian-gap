/- Reply 33, `inst`, good layer (part 2): `Hpt` for `Ucfg N 1 V_c` from `B3_complete`.  No `sorry`. -/
import LongTable.S12s6
import LongTable.S12s7
import LongTable.S11bi6
import LongTable.S11x16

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

section hp
variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
  (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s)

theorem card_plaqsY_le (hN : 0 < N) (c0 : Cube.CS n' N) :
    ((Cube.plaqsY N (Ball N 1 c0)).card : ℝ) ≤ 81 * ((N : ℝ) + 1) ^ 3 := by
  have h1 : (Cube.plaqsY N (Ball N 1 c0)).card ≤ (Ball N 1 c0).card * (3 * (N + 1) ^ 3) := by
    unfold Cube.plaqsY
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ a ∈ Ball N 1 c0, (Cube.plaqsOf N a).card ≤ ∑ a ∈ Ball N 1 c0, 3 * (N + 1) ^ 3 :=
          Finset.sum_le_sum fun a _ => plaqsOf_card N a
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : ((Ball N 1 c0).card : ℝ) ≤ 27 := by
    have := cdc_ball_card (N := N) c0 1
    have e : (Ball N 1 c0).card = (Finset.univ.filter fun c' : Cube.CS n' N => Cube.cdc c0 c' ≤ 1).card := by
      unfold Ball
      congr 1
      ext c'
      simp [Cube.cdc_symm c0]
    rw [e]; norm_num at this ⊢; linarith
  calc ((Cube.plaqsY N (Ball N 1 c0)).card : ℝ) ≤ ((Ball N 1 c0).card * (3 * (N + 1) ^ 3) : ℕ) := by exact_mod_cast h1
    _ = ((Ball N 1 c0).card : ℝ) * (3 * ((N : ℝ) + 1) ^ 3) := by push_cast; ring
    _ ≤ 27 * (3 * ((N : ℝ) + 1) ^ 3) := by gcongr
    _ = _ := by ring

end hp

end Blk
end Lat3
end UVLean
