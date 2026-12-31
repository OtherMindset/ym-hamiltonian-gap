/- Reply 28, Lemma P (final form): the average over all bijections `cells ≃ Fin n` of a function of the order on `B` is the average over the `|B|!` linear orders of `B`.
No `sorry`. -/
import LongTable.S12a2

open scoped Classical
open Finset

namespace UVLean
namespace PermAvg

set_option linter.unusedSectionVars false
variable {C : Type} [Fintype C] [DecidableEq C] (B : Finset C)

theorem Pat_card : (Pat B).card = B.card.factorial := by
  have hcoe : Function.Injective (fun e : B ≃ Fin B.card => (e : B → Fin B.card)) :=
    fun a b h => Equiv.ext (fun x => congrFun h x)
  have : Pat B = Finset.image (fun e : B ≃ Fin B.card => (e : B → Fin B.card)) Finset.univ := by
    ext p
    simp only [Pat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp; exact ⟨Equiv.ofBijective p hp, rfl⟩
    · rintro ⟨e, rfl⟩; exact e.bijective
  rw [this, Finset.card_image_of_injective _ hcoe, Finset.card_univ,
    Fintype.card_equiv (Fintype.equivFinOfCardEq (Fintype.card_coe B))]
  simp

theorem sum_fib_const : ∃ k : ℕ, ∀ p ∈ Pat B, (fib B p).card = k := by
  by_cases h : (Pat B).Nonempty
  · obtain ⟨p0, hp0⟩ := h
    refine ⟨(fib B p0).card, fun p hp => ?_⟩
    exact fib_card_eq B p p0 (by simpa [Pat] using hp) (by simpa [Pat] using hp0)
  · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ h⟩

/-- **Lemma P.** If `f σ = F (pat σ)`, the average of `f` over all bijections equals the average of `F` over
the `|B|!` linear orders of `B`. -/
theorem lemmaP (F : (B → Fin B.card) → ℝ) (f : (C ≃ Fin (Fintype.card C)) → ℝ)
    (hf : ∀ σ, f σ = F (pat B σ)) :
    (∑ σ, f σ) / (Fintype.card C).factorial = (∑ p ∈ Pat B, F p) / B.card.factorial := by
  obtain ⟨k, hk⟩ := sum_fib_const B
  have hsum : ∑ σ, f σ = ∑ p ∈ Pat B, (k : ℝ) * F p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pat B) (s := Finset.univ) (t := Pat B)
      (fun σ _ => pat_mem B σ)]
    apply Finset.sum_congr rfl
    intro p hp
    have : ∀ σ ∈ Finset.univ.filter (fun σ => pat B σ = p), f σ = F p := by
      intro σ hσ
      rw [hf, (Finset.mem_filter.1 hσ).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter (fun σ => pat B σ = p)).card = k := hk p hp
    rw [this]
  have hnN : (Fintype.card C).factorial = k * B.card.factorial := by
    have h1 : Fintype.card (C ≃ Fin (Fintype.card C)) = (Fintype.card C).factorial := by
      rw [Fintype.card_equiv (Fintype.equivFin C)]
    rw [← h1, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := pat B) (t := Pat B) (fun σ _ => pat_mem B σ)]
    have : ∀ p ∈ Pat B, (Finset.univ.filter (fun σ => pat B σ = p)).card = k := fun p hp => hk p hp
    rw [Finset.sum_congr rfl this, Finset.sum_const, Pat_card, smul_eq_mul, mul_comm]
  have hkpos : (0 : ℝ) < k := by
    have : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hnN; simp at hnN; exact absurd hnN (Nat.factorial_ne_zero _)
      · exact h
    exact_mod_cast this
  have hnR : ((Fintype.card C).factorial : ℝ) = (k : ℝ) * (B.card.factorial : ℝ) := by
    exact_mod_cast hnN
  rw [hsum, hnR, ← Finset.mul_sum, mul_div_mul_left _ _ hkpos.ne']

end PermAvg
end UVLean
