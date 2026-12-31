/- Reply 28, Lemma P (part 1): the pattern of a labelling on a set `B` of cells, and its invariance under permutations of `B`.
No `sorry`. -/
import Mathlib

open scoped Classical
open Finset

namespace UVLean
namespace PermAvg

set_option linter.unusedSectionVars false
variable {C : Type} [Fintype C] [DecidableEq C] (B : Finset C)

/-- the rank of `c` among the labels of `B` -/
noncomputable def rk (σ : C ≃ Fin (Fintype.card C)) (c : C) : ℕ := (B.filter fun c' => σ c' < σ c).card

theorem rk_lt (σ : C ≃ Fin (Fintype.card C)) (c : C) (hc : c ∈ B) : rk B σ c < B.card := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h hc
  simp at this

/-- the pattern -/
noncomputable def pat (σ : C ≃ Fin (Fintype.card C)) : B → Fin B.card := fun c => ⟨rk B σ c.1, rk_lt B σ c.1 c.2⟩

theorem rk_strict (σ : C ≃ Fin (Fintype.card C)) {c c' : C} (hc : c ∈ B) (h : σ c < σ c') : rk B σ c < rk B σ c' := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hh => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩
  · have := hh (Finset.mem_filter.2 ⟨hc, h⟩)
    simp at this

theorem rk_lt_iff (σ : C ≃ Fin (Fintype.card C)) {c c' : C} (hc : c ∈ B) (hc' : c' ∈ B) :
    rk B σ c < rk B σ c' ↔ σ c < σ c' := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    rcases hn.lt_or_eq with h1 | h1
    · have := rk_strict B σ hc' h1
      omega
    · have : c' = c := σ.injective h1
      subst this; omega
  · exact rk_strict B σ hc

theorem pat_injective (σ : C ≃ Fin (Fintype.card C)) : Function.Injective (pat B σ) := by
  intro c c' h
  have h1 : rk B σ c.1 = rk B σ c'.1 := congrArg Fin.val h
  by_contra hne
  have hne' : c.1 ≠ c'.1 := fun e => hne (Subtype.ext e)
  rcases lt_trichotomy (σ c.1) (σ c'.1) with h2 | h2 | h2
  · have := rk_strict B σ c.2 h2; omega
  · exact hne' (σ.injective h2)
  · have := rk_strict B σ c'.2 h2; omega

theorem pat_bijective (σ : C ≃ Fin (Fintype.card C)) : Function.Bijective (pat B σ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨pat_injective B σ, by simp⟩

/-- the set of patterns -/
noncomputable def Pat : Finset (B → Fin B.card) := Finset.univ.filter Function.Bijective

theorem pat_mem (σ : C ≃ Fin (Fintype.card C)) : pat B σ ∈ Pat B := by
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, pat_bijective B σ⟩

/-- two labellings with the same pattern induce the same order on `B` -/
theorem pat_eq_iff (σ σ' : C ≃ Fin (Fintype.card C)) :
    pat B σ = pat B σ' ↔ ∀ c ∈ B, ∀ c' ∈ B, (σ c < σ c' ↔ σ' c < σ' c') := by
  constructor
  · intro h c hc c' hc'
    have e : ∀ x y : B, rk B σ x.1 = rk B σ' x.1 := fun x _ => congrArg Fin.val (congrFun h x)
    rw [← rk_lt_iff B σ hc hc', ← rk_lt_iff B σ' hc hc', e ⟨c, hc⟩ ⟨c, hc⟩, e ⟨c', hc'⟩ ⟨c', hc'⟩]
  · intro h
    funext c
    apply Fin.ext
    show rk B σ c.1 = rk B σ' c.1
    unfold rk
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hlt⟩; exact ⟨hx, (h x hx c.1 c.2).1 hlt⟩
    · rintro ⟨hx, hlt⟩; exact ⟨hx, (h x hx c.1 c.2).2 hlt⟩

end PermAvg
end UVLean
