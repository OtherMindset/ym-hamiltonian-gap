/- Section 7, job B (part 2): the quadratic form of a gauge-invariant `q`.  No `sorry`. -/
import LongTable.S7b1

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

noncomputable section
attribute [local instance] Classical.propDecidable

/-- links of the cube `{0..W}³` -/
def CL (W : ℕ) : Finset (Pos × Fin 3) :=
  ((range (W + 1) ×ˢ range (W + 1) ×ˢ range (W + 1)) ×ˢ (Finset.univ : Finset (Fin 3))).filter
    (fun e => okLink W e.1 e.2)

/-- the end of the plaquette `(w, I)` opposite to `w`: `w + e_μ + e_ν` -/
def pend (I : Fin 3) (w : Pos) : Pos :=
  match I with
  | 0 => (w.1 + 1, w.2.1 + 1, w.2.2)
  | 1 => (w.1 + 1, w.2.1, w.2.2 + 1)
  | 2 => (w.1, w.2.1 + 1, w.2.2 + 1)

/-- plaquettes of the cube -/
def CP (W : ℕ) : Finset (Pos × Fin 3) :=
  ((range (W + 1) ×ˢ range (W + 1) ×ˢ range (W + 1)) ×ˢ (Finset.univ : Finset (Fin 3))).filter
    (fun u => (pend u.2 u.1).1 ≤ W ∧ (pend u.2 u.1).2.1 ≤ W ∧ (pend u.2 u.1).2.2 ≤ W)

/-- evaluate a link field on a link -/
def ev (A : RF) (e : Pos × Fin 3) : ℝ := A e.1.1 e.1.2.1 e.1.2.2 e.2

/-- the bilinear form with matrix `Q` on the links of the cube -/
def Qbil (W : ℕ) (Q : Pos × Fin 3 → Pos × Fin 3 → ℝ) (A B : RF) : ℝ :=
  ∑ e ∈ CL W, ∑ e' ∈ CL W, ev A e * Q e e' * ev B e'

theorem Qbil_congr (W : ℕ) (Q : Pos × Fin 3 → Pos × Fin 3 → ℝ) {A A' B B' : RF}
    (h : ∀ e ∈ CL W, ev A e = ev A' e) (h' : ∀ e ∈ CL W, ev B e = ev B' e) :
    Qbil W Q A B = Qbil W Q A' B' := by
  unfold Qbil
  refine Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl (fun e' he' => ?_))
  rw [h e he, h' e' he']

/-- B2: a gauge-invariant form only sees `Rad (dA)` -/
theorem form_Rad (W : ℕ) (Q : Pos × Fin 3 → Pos × Fin 3 → ℝ)
    (hinv : ∀ (A : RF) (ψ : ℕ → ℕ → ℕ → ℝ),
      Qbil W Q (fun a b c μ => A a b c μ + dpsi ψ a b c μ) (fun a b c μ => A a b c μ + dpsi ψ a b c μ) =
        Qbil W Q A A) (A : RF) :
    Qbil W Q A A = Qbil W Q (Rad (fun a b c I => dR A a b c I)) (Rad (fun a b c I => dR A a b c I)) := by
  have hA : ∀ e ∈ CL W, ev A e = ev (fun a b c μ => Rad (fun a b c I => dR A a b c I) a b c μ +
      dpsi (psiR A) a b c μ) e := by
    intro e _
    unfold ev
    simp only [Rad_dR]; ring
  rw [Qbil_congr W Q hA hA]
  exact hinv _ _

end
end Cube7
end Lat3
end UVLean
