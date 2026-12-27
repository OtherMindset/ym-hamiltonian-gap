/- Section 7, job B (part 7): `‖dδ_e‖² ≤ 4`.  No `sorry`. -/
import LongTable.S7b6

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

noncomputable section
attribute [local instance] Classical.propDecidable

/-- the plaquettes with base in `{0..W}³` -/
def BP (W : ℕ) : Finset (Pos × Fin 3) :=
  (range (W + 1) ×ˢ range (W + 1) ×ˢ range (W + 1)) ×ˢ (Finset.univ : Finset (Fin 3))

/-- `‖dA‖²` over the plaquettes with base in `{0..W}³` -/
def nrm2 (W : ℕ) (A : RF) : ℝ := ∑ u ∈ BP W, (dR A u.1.1 u.1.2.1 u.1.2.2 u.2) ^ 2

/-- the (at most four) plaquettes that contain the link `e` -/
def TP (e : Pos × Fin 3) : Finset (Pos × Fin 3) :=
  match e.2 with
  | 0 => {((e.1.1, e.1.2.1, e.1.2.2), 0), ((e.1.1, e.1.2.1 - 1, e.1.2.2), 0),
          ((e.1.1, e.1.2.1, e.1.2.2), 1), ((e.1.1, e.1.2.1, e.1.2.2 - 1), 1)}
  | 1 => {((e.1.1, e.1.2.1, e.1.2.2), 0), ((e.1.1 - 1, e.1.2.1, e.1.2.2), 0),
          ((e.1.1, e.1.2.1, e.1.2.2), 2), ((e.1.1, e.1.2.1, e.1.2.2 - 1), 2)}
  | 2 => {((e.1.1, e.1.2.1, e.1.2.2), 1), ((e.1.1 - 1, e.1.2.1, e.1.2.2), 1),
          ((e.1.1, e.1.2.1, e.1.2.2), 2), ((e.1.1, e.1.2.1 - 1, e.1.2.2), 2)}

theorem card_TP (e : Pos × Fin 3) : (TP e).card ≤ 4 := by
  obtain ⟨⟨x, y, z⟩, μ⟩ := e
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp
  rcases hμ with rfl | rfl | rfl <;> simp only [TP] <;> exact Finset.card_le_four

theorem dR_dl_sq (e : Pos × Fin 3) (a b c : ℕ) (I : Fin 3) :
    (dR (dl e) a b c I) ^ 2 ≤ if ((a, b, c), I) ∈ TP e then 1 else 0 := by
  obtain ⟨⟨x, y, z⟩, μ⟩ := e
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp
  have hI : I = 0 ∨ I = 1 ∨ I = 2 := by fin_cases I <;> simp
  rcases hμ with rfl | rfl | rfl <;> rcases hI with rfl | rfl | rfl <;>
    simp only [dR, dl, TP, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;>
    simp only [Fin.reduceEq, and_false, and_true, or_false, false_or, ite_false, ite_true] <;>
    (try split_ifs) <;> first | (norm_num; done) | (exfalso; omega)

end
end Cube7
end Lat3
end UVLean
