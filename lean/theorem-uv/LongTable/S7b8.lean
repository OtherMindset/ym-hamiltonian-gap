/- Section 7, job B (part 8): polarisation, `|Q(e,e')| ≤ 4K`.  No `sorry`. -/
import LongTable.S7b7

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

noncomputable section
attribute [local instance] Classical.propDecidable

theorem nrm2_dl (W : ℕ) (e : Pos × Fin 3) : nrm2 W (dl e) ≤ 4 := by
  unfold nrm2
  have h1 : ∑ u ∈ BP W, (dR (dl e) u.1.1 u.1.2.1 u.1.2.2 u.2) ^ 2
      ≤ ∑ u ∈ BP W, (if u ∈ TP e then (1:ℝ) else 0) :=
    Finset.sum_le_sum (fun u _ => dR_dl_sq e u.1.1 u.1.2.1 u.1.2.2 u.2)
  have h2 : ∑ u ∈ BP W, (if u ∈ TP e then (1:ℝ) else 0) ≤ 4 := by
    rw [Finset.sum_boole]
    have : ((BP W).filter (fun u => u ∈ TP e)).card ≤ (TP e).card :=
      Finset.card_le_card (fun u hu => (Finset.mem_filter.mp hu).2)
    have h4 := card_TP e
    have : ((BP W).filter (fun u => u ∈ TP e)).card ≤ 4 := le_trans this h4
    exact_mod_cast this
  exact h1.trans h2

/-- the combination `s A + t B` of two link fields -/
def cmb (s t : ℝ) (A B : RF) : RF := fun a b c μ => s * A a b c μ + t * B a b c μ

theorem dR_cmb (s t : ℝ) (A B : RF) (a b c : ℕ) (I : Fin 3) :
    dR (cmb s t A B) a b c I = s * dR A a b c I + t * dR B a b c I := by
  have hI : I = 0 ∨ I = 1 ∨ I = 2 := by fin_cases I <;> simp
  rcases hI with rfl | rfl | rfl <;> simp only [dR, cmb] <;> ring

theorem nrm2_par (W : ℕ) (A B : RF) :
    nrm2 W (cmb 1 1 A B) + nrm2 W (cmb 1 (-1) A B) = 2 * nrm2 W A + 2 * nrm2 W B := by
  unfold nrm2
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [dR_cmb, dR_cmb]
  ring

theorem Qbil_cmb (W : ℕ) (Q : Pos × Fin 3 → Pos × Fin 3 → ℝ) (s t : ℝ) (A B : RF) :
    Qbil W Q (cmb s t A B) (cmb s t A B)
      = s ^ 2 * Qbil W Q A A + s * t * (Qbil W Q A B + Qbil W Q B A) + t ^ 2 * Qbil W Q B B := by
  unfold Qbil
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun e' _ => ?_))
  simp only [ev, cmb]
  ring

theorem ev_dl (e x : Pos × Fin 3) : ev (dl e) x = if x = e then 1 else 0 := rfl

theorem Qbil_dl (W : ℕ) (Q : Pos × Fin 3 → Pos × Fin 3 → ℝ) (e e' : Pos × Fin 3)
    (he : e ∈ CL W) (he' : e' ∈ CL W) : Qbil W Q (dl e) (dl e') = Q e e' := by
  unfold Qbil
  simp only [ev_dl, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul]
  rw [Finset.sum_eq_single e]
  · simp [he']
  · intro x _ hx; simp [hx]
  · intro h; exact absurd he h

/-- B5: the entries of a symmetric matrix of a form `0 ≤ q(A) ≤ K‖dA‖²` are at most `4K` -/
theorem entry_le (W : ℕ) (Q : Pos × Fin 3 → Pos × Fin 3 → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hsym : ∀ e e', Q e e' = Q e' e)
    (hq : ∀ A : RF, (∀ x, x ∉ CL W → ev A x = 0) →
      0 ≤ Qbil W Q A A ∧ Qbil W Q A A ≤ K * nrm2 W A)
    (e e' : Pos × Fin 3) (he : e ∈ CL W) (he' : e' ∈ CL W) : |Q e e'| ≤ 4 * K := by
  have hsupp : ∀ s t : ℝ, ∀ x, x ∉ CL W → ev (cmb s t (dl e) (dl e')) x = 0 := by
    intro s t x hx
    have h1 : x ≠ e := fun h => hx (h ▸ he)
    have h2 : x ≠ e' := fun h => hx (h ▸ he')
    show s * ev (dl e) x + t * ev (dl e') x = 0
    rw [ev_dl, ev_dl, if_neg h1, if_neg h2]; ring
  obtain ⟨p0, p1⟩ := hq _ (hsupp 1 1)
  obtain ⟨m0, m1⟩ := hq _ (hsupp 1 (-1))
  rw [Qbil_cmb, Qbil_dl W Q e e he he, Qbil_dl W Q e e' he he', Qbil_dl W Q e' e he' he,
    Qbil_dl W Q e' e' he' he'] at p0 p1
  rw [Qbil_cmb, Qbil_dl W Q e e he he, Qbil_dl W Q e e' he he', Qbil_dl W Q e' e he' he,
    Qbil_dl W Q e' e' he' he'] at m0 m1
  have par := nrm2_par W (dl e) (dl e')
  have ne := nrm2_dl W e
  have ne' := nrm2_dl W e'
  have hs := hsym e e'
  have hn : K * (nrm2 W (cmb 1 1 (dl e) (dl e')) + nrm2 W (cmb 1 (-1) (dl e) (dl e'))) ≤ K * 16 :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  rw [mul_add] at hn
  rw [abs_le]
  constructor <;> nlinarith [hs]

end
end Cube7
end Lat3
end UVLean
