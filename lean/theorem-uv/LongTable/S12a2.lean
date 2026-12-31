/- Reply 28, Lemma P (part 2): all pattern fibres have the same size; the average over permutations of a function of the pattern is the average over patterns.
No `sorry`. -/
import LongTable.S12a1

open scoped Classical
open Finset

namespace UVLean
namespace PermAvg

set_option linter.unusedSectionVars false
variable {C : Type} [Fintype C] [DecidableEq C] (B : Finset C)

/-- extend a permutation of `B` by the identity -/
noncomputable def extPerm (π : Equiv.Perm B) : Equiv.Perm C :=
  Equiv.Perm.subtypeCongr (p := fun x => x ∈ B) π (Equiv.refl _)

theorem extPerm_mem (π : Equiv.Perm B) (c : C) (hc : c ∈ B) : extPerm B π c = (π ⟨c, hc⟩).1 := by
  unfold extPerm
  simp [Equiv.Perm.subtypeCongr, hc]

theorem extPerm_mem' (π : Equiv.Perm B) (c : C) : extPerm B π c ∈ B ↔ c ∈ B := by
  by_cases hc : c ∈ B
  · simp only [hc, iff_true]; rw [extPerm_mem B π c hc]; exact (π ⟨c, hc⟩).2
  · have : extPerm B π c = c := by
      unfold extPerm
      simp [Equiv.Perm.subtypeCongr, hc]
    rw [this]

theorem rk_comp (π : Equiv.Perm B) (σ : C ≃ Fin (Fintype.card C)) (c : C) (hc : c ∈ B) :
    rk B ((extPerm B π).trans σ) c = rk B σ (extPerm B π c) := by
  unfold rk
  apply Finset.card_bij (fun c' _ => extPerm B π c')
  · intro c' hc'
    have h1 := Finset.mem_filter.1 hc'
    refine Finset.mem_filter.2 ⟨(extPerm_mem' B π c').2 h1.1, ?_⟩
    simpa using h1.2
  · intro a _ b _ h
    exact (extPerm B π).injective h
  · intro d hd
    have h1 := Finset.mem_filter.1 hd
    have hd' : (extPerm B π).symm d ∈ B := by
      rw [← extPerm_mem' B π, Equiv.apply_symm_apply]; exact h1.1
    refine ⟨(extPerm B π).symm d, Finset.mem_filter.2 ⟨hd', ?_⟩, by simp⟩
    simpa using h1.2

theorem pat_comp (π : Equiv.Perm B) (σ : C ≃ Fin (Fintype.card C)) :
    pat B ((extPerm B π).trans σ) = fun c => pat B σ (π c) := by
  funext c
  apply Fin.ext
  show rk B ((extPerm B π).trans σ) c.1 = rk B σ (π c).1
  rw [rk_comp B π σ c.1 c.2, extPerm_mem B π c.1 c.2]

/-- the fibre of a pattern -/
noncomputable def fib (p : B → Fin B.card) : Finset (C ≃ Fin (Fintype.card C)) :=
  Finset.univ.filter fun σ => pat B σ = p

theorem fib_card_le (p q : B → Fin B.card) (hp : Function.Bijective p) :
    (fib B q).card ≤ (fib B p).card := by
  -- π = p⁻¹ ∘ q, and σ ↦ σ ∘ π⁻¹ maps the fibre of q into the fibre of p
  set pe : B ≃ Fin B.card := Equiv.ofBijective p hp with hpe
  -- we need σ with pat σ = q to go to σ' with pat σ' = p: pat σ' = q ∘ π' where π' = q⁻¹ ∘ p needs q bijective
  by_cases hq : Function.Bijective q
  · set qe : B ≃ Fin B.card := Equiv.ofBijective q hq with hqe
    let π : Equiv.Perm B := pe.trans qe.symm
    apply Finset.card_le_card_of_injOn (fun σ => (extPerm B π).trans σ)
    · intro σ hσ
      have hσ' : pat B σ = q := by simpa [fib] using hσ
      show (extPerm B π).trans σ ∈ fib B p
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [pat_comp, hσ']
      funext c
      have : qe (π c) = pe c := by simp [π]
      simpa [hqe, hpe] using this
    · intro a _ b _ h
      have := congrArg (fun τ => (extPerm B π).symm.trans τ) h
      rw [← Equiv.trans_assoc, ← Equiv.trans_assoc] at this
      simpa using this
  · -- the fibre of a non-bijective q is empty
    have : fib B q = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro σ hσ
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact hq (hσ ▸ pat_bijective B σ)
    rw [this]; simp

theorem fib_card_eq (p q : B → Fin B.card) (hp : Function.Bijective p) (hq : Function.Bijective q) :
    (fib B p).card = (fib B q).card :=
  le_antisymm (fib_card_le B q p hq) (fib_card_le B p q hp)

end PermAvg
end UVLean
