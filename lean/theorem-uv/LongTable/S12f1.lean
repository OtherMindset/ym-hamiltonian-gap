/- Reply 29, item 1: Lemma P for two cell sets.  If `f₁ σ₁ = f₂ σ₂` whenever the orders on `B₁`, `B₂` correspond under `ι`,
the averages of `f₁` over bijections of `C₁` and of `f₂` over bijections of `C₂` agree.  No `sorry`. -/
import LongTable.S12a3

open scoped Classical
open Finset

namespace UVLean
namespace PermAvg

set_option linter.unusedSectionVars false

section
variable {C₁ C₂ : Type} [Fintype C₁] [Fintype C₂] [DecidableEq C₁] [DecidableEq C₂]
  (B₁ : Finset C₁) (B₂ : Finset C₂) (ι : B₁ ≃ B₂)

/-- the orders of `σ₁` on `B₁` and `σ₂` on `B₂` correspond under `ι` -/
def Match (σ₁ : C₁ ≃ Fin (Fintype.card C₁)) (σ₂ : C₂ ≃ Fin (Fintype.card C₂)) : Prop :=
  ∀ c c' : B₁, σ₁ c.1 < σ₁ c'.1 ↔ σ₂ (ι c).1 < σ₂ (ι c').1

theorem card_fib_mul (B : Finset C₁) : ∃ k : ℕ, (∀ p ∈ Pat B, (fib B p).card = k) ∧
    (Fintype.card C₁).factorial = k * B.card.factorial := by
  obtain ⟨k, hk⟩ := sum_fib_const B
  refine ⟨k, hk, ?_⟩
  have h1 : Fintype.card (C₁ ≃ Fin (Fintype.card C₁)) = (Fintype.card C₁).factorial := by
    rw [Fintype.card_equiv (Fintype.equivFin C₁)]
  rw [← h1, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := pat B) (t := Pat B) (fun σ _ => pat_mem B σ)]
  have : ∀ p ∈ Pat B, (Finset.univ.filter (fun σ => pat B σ = p)).card = k := fun p hp => hk p hp
  rw [Finset.sum_congr rfl this, Finset.sum_const, Pat_card, smul_eq_mul, mul_comm]

theorem rk_match (σ₁ : C₁ ≃ Fin (Fintype.card C₁)) (σ₂ : C₂ ≃ Fin (Fintype.card C₂)) (h : Match B₁ B₂ ι σ₁ σ₂)
    (c : B₁) : rk B₂ σ₂ (ι c).1 = rk B₁ σ₁ c.1 := by
  unfold rk
  symm
  apply Finset.card_bij (fun c' hc' => (ι ⟨c', (Finset.mem_filter.1 hc').1⟩).1)
  · intro c' hc'
    have h1 := Finset.mem_filter.1 hc'
    refine Finset.mem_filter.2 ⟨(ι ⟨c', h1.1⟩).2, ?_⟩
    exact (h ⟨c', h1.1⟩ c).1 h1.2
  · intro a ha b hb hab
    have := ι.injective (Subtype.ext hab)
    simpa using congrArg Subtype.val this
  · intro d hd
    have h1 := Finset.mem_filter.1 hd
    refine ⟨(ι.symm ⟨d, h1.1⟩).1, ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨(ι.symm ⟨d, h1.1⟩).2, ?_⟩
      have := (h (ι.symm ⟨d, h1.1⟩) c).2
      simp only [Equiv.apply_symm_apply] at this
      exact this h1.2
    · simp

theorem match_iff_pat (σ₁ : C₁ ≃ Fin (Fintype.card C₁)) (σ₂ : C₂ ≃ Fin (Fintype.card C₂)) (hc : B₁.card = B₂.card) :
    Match B₁ B₂ ι σ₁ σ₂ ↔ pat B₂ σ₂ = fun b => Fin.cast hc (pat B₁ σ₁ (ι.symm b)) := by
  constructor
  · intro h
    funext b
    apply Fin.ext
    have := rk_match B₁ B₂ ι σ₁ σ₂ h (ι.symm b)
    simpa [pat] using this
  · intro h c c'
    have e : ∀ x : B₁, rk B₂ σ₂ (ι x).1 = rk B₁ σ₁ x.1 := fun x => by
      have := congrArg (fun p => (p (ι x)).1) h
      simpa [pat] using this
    rw [← rk_lt_iff B₁ σ₁ c.2 c'.2, ← rk_lt_iff B₂ σ₂ (ι c).2 (ι c').2, e c, e c']

theorem count_match (hc : B₁.card = B₂.card) (σ₁ : C₁ ≃ Fin (Fintype.card C₁)) :
    ∃ k₂ : ℕ, (Fintype.card C₂).factorial = k₂ * B₂.card.factorial ∧
      (Finset.univ.filter fun σ₂ : C₂ ≃ Fin (Fintype.card C₂) => Match B₁ B₂ ι σ₁ σ₂).card = k₂ := by
  obtain ⟨k, hk, hn⟩ := card_fib_mul B₂
  refine ⟨k, hn, ?_⟩
  have hbij : Function.Bijective (fun b : B₂ => Fin.cast hc (pat B₁ σ₁ (ι.symm b))) := by
    have h1 := pat_bijective B₁ σ₁
    exact (Fin.castOrderIso hc).bijective.comp (h1.comp ι.symm.bijective)
  have hmem : (fun b : B₂ => Fin.cast hc (pat B₁ σ₁ (ι.symm b))) ∈ Pat B₂ := by
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hbij⟩
  have : (Finset.univ.filter fun σ₂ : C₂ ≃ Fin (Fintype.card C₂) => Match B₁ B₂ ι σ₁ σ₂) =
      fib B₂ (fun b : B₂ => Fin.cast hc (pat B₁ σ₁ (ι.symm b))) := by
    ext σ₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fib]
    exact match_iff_pat B₁ B₂ ι σ₁ σ₂ hc
  rw [this]
  exact hk _ hmem

/-- **Lemma P for two cell sets.** -/
theorem lemmaP_two (f₁ : (C₁ ≃ Fin (Fintype.card C₁)) → ℝ) (f₂ : (C₂ ≃ Fin (Fintype.card C₂)) → ℝ)
    (h : ∀ σ₁ σ₂, Match B₁ B₂ ι σ₁ σ₂ → f₁ σ₁ = f₂ σ₂) :
    (∑ σ, f₁ σ) / (Fintype.card C₁).factorial = (∑ σ, f₂ σ) / (Fintype.card C₂).factorial := by
  have hc : B₁.card = B₂.card := by
    simpa using Fintype.card_congr ι
  have hMsym : ∀ σ₁ σ₂, Match B₁ B₂ ι σ₁ σ₂ ↔ Match B₂ B₁ ι.symm σ₂ σ₁ := by
    intro σ₁ σ₂
    constructor
    · intro hm c c'
      have := hm (ι.symm c) (ι.symm c')
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
    · intro hm c c'
      have := hm (ι c) (ι c')
      simp only [Equiv.symm_apply_apply] at this
      exact this.symm
  have hc' : B₂.card = B₁.card := hc.symm
  have key : ∀ (σ₁ : C₁ ≃ Fin (Fintype.card C₁)), ∃ k₂ : ℕ, (Fintype.card C₂).factorial = k₂ * B₂.card.factorial ∧
      (Finset.univ.filter fun σ₂ : C₂ ≃ Fin (Fintype.card C₂) => Match B₁ B₂ ι σ₁ σ₂).card = k₂ :=
    fun σ₁ => count_match B₁ B₂ ι hc σ₁
  obtain ⟨k₂, hk₂, -⟩ := key (Fintype.equivFin C₁)
  obtain ⟨k₁, hk₁, -⟩ := count_match B₂ B₁ ι.symm hc' (Fintype.equivFin C₂)
  have c2 : ∀ σ₁, (Finset.univ.filter fun σ₂ : C₂ ≃ Fin (Fintype.card C₂) => Match B₁ B₂ ι σ₁ σ₂).card = k₂ := by
    intro σ₁
    obtain ⟨k, hk, hcard⟩ := key σ₁
    have : k * B₂.card.factorial = k₂ * B₂.card.factorial := hk.symm.trans hk₂
    have hf : 0 < B₂.card.factorial := Nat.factorial_pos _
    rw [hcard]; exact Nat.eq_of_mul_eq_mul_right hf this
  have c1 : ∀ σ₂, (Finset.univ.filter fun σ₁ : C₁ ≃ Fin (Fintype.card C₁) => Match B₁ B₂ ι σ₁ σ₂).card = k₁ := by
    intro σ₂
    obtain ⟨k, hk, hcard⟩ := count_match B₂ B₁ ι.symm hc' σ₂
    have : k * B₁.card.factorial = k₁ * B₁.card.factorial := hk.symm.trans hk₁
    have hf : 0 < B₁.card.factorial := Nat.factorial_pos _
    have e : (Finset.univ.filter fun σ₁ : C₁ ≃ Fin (Fintype.card C₁) => Match B₁ B₂ ι σ₁ σ₂) =
        (Finset.univ.filter fun σ₁ : C₁ ≃ Fin (Fintype.card C₁) => Match B₂ B₁ ι.symm σ₂ σ₁) := by
      ext σ₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hMsym σ₁ σ₂
    rw [e, hcard]; exact Nat.eq_of_mul_eq_mul_right hf this
  -- double counting
  have lhs : ∑ σ₁, ∑ σ₂, (if Match B₁ B₂ ι σ₁ σ₂ then f₁ σ₁ else 0) = (k₂ : ℝ) * ∑ σ₁, f₁ σ₁ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, c2, nsmul_eq_mul]
  have rhs : ∑ σ₂, ∑ σ₁, (if Match B₁ B₂ ι σ₁ σ₂ then f₂ σ₂ else 0) = (k₁ : ℝ) * ∑ σ₂, f₂ σ₂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, c1, nsmul_eq_mul]
  have eq : ∑ σ₁, ∑ σ₂, (if Match B₁ B₂ ι σ₁ σ₂ then f₁ σ₁ else 0) =
      ∑ σ₂, ∑ σ₁, (if Match B₁ B₂ ι σ₁ σ₂ then f₂ σ₂ else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun σ₁ _ => ?_
    by_cases hm : Match B₁ B₂ ι σ₁ σ₂
    · simp [hm, h σ₁ σ₂ hm]
    · simp [hm]
  have hmain : (k₂ : ℝ) * ∑ σ₁, f₁ σ₁ = (k₁ : ℝ) * ∑ σ₂, f₂ σ₂ := by rw [← lhs, ← rhs, eq]
  have hn1 : ((Fintype.card C₁).factorial : ℝ) = k₁ * B₁.card.factorial := by exact_mod_cast hk₁
  have hn2 : ((Fintype.card C₂).factorial : ℝ) = k₂ * B₁.card.factorial := by
    have : ((Fintype.card C₂).factorial : ℝ) = k₂ * B₂.card.factorial := by exact_mod_cast hk₂
    rw [this, hc']
  have hpos1 : (0 : ℝ) < (Fintype.card C₁).factorial := by exact_mod_cast Nat.factorial_pos _
  have hpos2 : (0 : ℝ) < (Fintype.card C₂).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_eq_div_iff hpos1.ne' hpos2.ne', hn1, hn2]
  calc (∑ σ, f₁ σ) * (k₂ * B₁.card.factorial) = ((k₂ : ℝ) * ∑ σ, f₁ σ) * B₁.card.factorial := by ring
    _ = ((k₁ : ℝ) * ∑ σ, f₂ σ) * B₁.card.factorial := by rw [hmain]
    _ = _ := by ring

end

end PermAvg
end UVLean
