/- Reply 22, job E (part 3): size bounds for the weights of connected sets.  No `sorry`. -/
import LongTable.S9e2

open Finset Relation Classical

namespace UVLean
namespace Cluster
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {Λ : Type*} [Fintype Λ] {adj : Λ → Λ → Prop} {w : Finset Λ → ℝ} {θ : ℝ}

theorem sum_w_size (hP : PolyW adj w θ) (hθ : 0 ≤ θ) (hsym : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a b, adj a b → a ≠ b) (Δ : ℕ) (hΔ1 : 1 ≤ Δ) (hΔ : ∀ s, (Nb adj s).card ≤ Δ)
    (c : Λ) {i : ℕ} (hi : 1 ≤ i) :
    ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C.card = i), w C
      ≤ (θ * (Δ : ℝ) ^ 2) ^ i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hcard := card_conn_le hsym hirr Δ hΔ c j
  calc ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C.card = j + 1), w C
      ≤ ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C.card = j + 1), θ ^ (j + 1) := by
        refine sum_le_sum (fun C hC => ?_)
        simp only [mem_filter, mem_univ, true_and] at hC
        rw [← hC.2]; exact hP.bound C
    _ = ((Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C.card = j + 1)).card : ℝ) * θ ^ (j + 1) := by
        simp
    _ ≤ ((Δ : ℝ) ^ (2 * j)) * θ ^ (j + 1) := by
        gcongr
        exact_mod_cast hcard
    _ ≤ ((Δ : ℝ) ^ (2 * (j + 1))) * θ ^ (j + 1) := by
        gcongr
        · exact_mod_cast hΔ1
        · omega
    _ = (θ * (Δ : ℝ) ^ 2) ^ (j + 1) := by rw [mul_pow, ← pow_mul]; ring

theorem sum_w_tail (hP : PolyW adj w θ) (hθ : 0 ≤ θ) (hsym : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a b, adj a b → a ≠ b) (Δ : ℕ) (hΔ1 : 1 ≤ Δ) (hΔ : ∀ s, (Nb adj s).card ≤ Δ)
    (hb : θ * (Δ : ℝ) ^ 2 ≤ 1 / 4) (c : Λ) {m : ℕ} (hm : 1 ≤ m) (Q : Finset Λ → Prop) :
    ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ m ≤ C.card ∧ Q C), w C
      ≤ 4 / 3 * (θ * (Δ : ℝ) ^ 2) ^ m := by
  set b := θ * (Δ : ℝ) ^ 2 with hbdef
  have hb0 : 0 ≤ b := by positivity
  have hsub : (Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ m ≤ C.card ∧ Q C)) ⊆
      Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ m ≤ C.card) := by
    intro C hC; simp only [mem_filter, mem_univ, true_and] at hC ⊢; exact ⟨hC.1, hC.2.1⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun C _ _ => hP.nonneg C)) ?_
  have hmaps : ∀ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ m ≤ C.card),
      C.card ∈ Finset.Ico m (Fintype.card Λ + 1) := by
    intro C hC
    simp only [mem_filter, mem_univ, true_and] at hC
    simp only [mem_Ico]
    exact ⟨hC.2, Nat.lt_succ_of_le (Finset.card_le_univ C)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ j ∈ Finset.Ico m (Fintype.card Λ + 1),
        ∑ C ∈ (Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ m ≤ C.card)).filter
          (fun C => C.card = j), w C
      ≤ ∑ j ∈ Finset.Ico m (Fintype.card Λ + 1), b ^ j := by
        refine sum_le_sum (fun j hj => ?_)
        have hj1 : 1 ≤ j := le_trans hm (mem_Ico.1 hj).1
        refine le_trans (le_of_eq ?_) (sum_w_size hP hθ hsym hirr Δ hΔ1 hΔ c hj1)
        refine sum_congr ?_ (fun _ _ => rfl)
        ext C
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact (mem_Ico.1 hj).1⟩, h3⟩
    _ ≤ b ^ m / (1 - b) := geom_sum_Ico_le_of_lt_one hb0 (by linarith)
    _ ≤ 4 / 3 * b ^ m := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ b ^ m := by positivity
        nlinarith

end

end Cluster
end UVLean
