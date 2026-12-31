/- Reply 28, F3 and F4 (abstract part).  For a finite family `t_c` with the first-order independence structure and an
ordering `σ` of the index set: `log ZP univ = Σ_c λ_c(P_c)` with `P_c` the set of predecessors of `c`, and replacing `P_c`
by `P_c ∩ ball c` changes the sum by at most `|Λ| · β^{k+1}`.  No `sorry`. -/
import LongTable.S9e11

open Finset Relation Classical MeasureTheory ProbabilityTheory

namespace UVLean
namespace Cluster
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {Λ : Type*} [Fintype Λ] {adj : Λ → Λ → Prop}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {δ : ℝ} {t : Λ → Ω → ℝ}

theorem ZP_empty (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Λ → Ω → ℝ) : ZP μ t ∅ = 1 := by
  simp [ZP]

/-- the set of predecessors of `c` in the ordering `σ` -/
noncomputable def pred (σ : Λ ≃ Fin (Fintype.card Λ)) (c : Λ) : Finset Λ := Finset.univ.filter fun c' => σ c' < σ c

/-- **F3.** `log Z(univ) = Σ_c λ_c(P_c)`. -/
theorem logZP_telescope (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Λ → Ω → ℝ) (σ : Λ ≃ Fin (Fintype.card Λ)) :
    Real.log (ZP μ t Finset.univ) = ∑ c, lam μ t c (pred σ c) := by
  let S : ℕ → Finset Λ := fun k => Finset.univ.filter fun c => ((σ c : Fin (Fintype.card Λ)) : ℕ) < k
  let L : ℕ → ℝ := fun k => Real.log (ZP μ t (S k))
  have hS0 : S 0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem; intro c hc
    simp [S] at hc
  have hSn : S (Fintype.card Λ) = Finset.univ := by
    apply Finset.eq_univ_of_forall; intro c
    simp [S]
  have hL0 : L 0 = 0 := by simp [L, hS0, ZP_empty]
  have key : ∑ k ∈ Finset.range (Fintype.card Λ), (L (k + 1) - L k) = L (Fintype.card Λ) - L 0 := Finset.sum_range_sub L (Fintype.card Λ)
  have hLn : L (Fintype.card Λ) = Real.log (ZP μ t Finset.univ) := by simp [L, hSn]
  have hterm : ∀ j : Fin (Fintype.card Λ), lam μ t (σ.symm j) (pred σ (σ.symm j)) = L ((j : ℕ) + 1) - L j := by
    intro j
    have h1 : pred σ (σ.symm j) = S j := by
      ext c
      simp only [pred, S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact Iff.rfl
    have h2 : insert (σ.symm j) (pred σ (σ.symm j)) = S ((j : ℕ) + 1) := by
      ext c
      simp only [Finset.mem_insert, pred, Finset.mem_filter, Finset.mem_univ, true_and, S, Equiv.apply_symm_apply]
      constructor
      · rintro (h | h)
        · subst h; simp
        · have := Fin.lt_def.1 h; simp at this; omega
      · intro h
        by_cases hc : c = σ.symm j
        · exact Or.inl hc
        · right
          have : (σ c : ℕ) ≠ j := fun e => hc (by rw [← σ.symm_apply_apply c]; congr 1; exact Fin.ext e)
          rw [Fin.lt_def]; simp; omega
    unfold lam
    rw [h2, h1]
  calc Real.log (ZP μ t Finset.univ) = L (Fintype.card Λ) - L 0 := by rw [hLn, hL0, sub_zero]
    _ = ∑ k ∈ Finset.range (Fintype.card Λ), (L (k + 1) - L k) := key.symm
    _ = ∑ j : Fin (Fintype.card Λ), (L ((j : ℕ) + 1) - L j) := (Fin.sum_univ_eq_sum_range (fun k => L (k + 1) - L k) (Fintype.card Λ)).symm
    _ = ∑ j : Fin (Fintype.card Λ), lam μ t (σ.symm j) (pred σ (σ.symm j)) := Finset.sum_congr rfl fun j _ => (hterm j).symm
    _ = ∑ c, lam μ t c (pred σ c) := by
        rw [← Equiv.sum_comp σ.symm (fun c => lam μ t c (pred σ c))]

/-- **F4 and F5 (abstract).**  Replacing the predecessor set by its intersection with a ball that contains all points
at graph distance `≤ k` costs `|Λ| (8(Δ+1)·3δΔ²)^(k+1)`. -/
theorem logZP_ball (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) (hm : ∀ c, Measurable (t c))
    (hbd : ∀ c ω, Real.exp (-δ) ≤ t c ω ∧ t c ω ≤ Real.exp δ) (hI : IndepAdj adj μ t)
    (hsym : ∀ a b, adj a b → adj b a) (hirr : ∀ a b, adj a b → a ≠ b) (Δ : ℕ) (hΔ1 : 1 ≤ Δ)
    (hΔ : ∀ s, (Nb adj s).card ≤ Δ) (hb : 3 * δ * (Δ : ℝ) ^ 2 ≤ 1 / 4)
    (k : ℕ) (σ : Λ ≃ Fin (Fintype.card Λ)) (bl : Λ → Finset Λ) (hbl : ∀ c d, Reach adj k c d → d ∈ bl c) :
    |Real.log (ZP μ t Finset.univ) - ∑ c, lam μ t c (pred σ c ∩ bl c)| ≤
      (Fintype.card Λ : ℝ) * (8 * ((Δ : ℝ) + 1) * (3 * δ * (Δ : ℝ) ^ 2)) ^ (k + 1) := by
  rw [logZP_telescope μ t σ, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c, |lam μ t c (pred σ c) - lam μ t c (pred σ c ∩ bl c)|
      ≤ ∑ _c : Λ, (8 * ((Δ : ℝ) + 1) * (3 * δ * (Δ : ℝ) ^ 2)) ^ (k + 1) := by
        refine Finset.sum_le_sum fun c _ => ?_
        refine decay_lam h0 h1 hm hbd hI hsym hirr Δ hΔ1 hΔ hb k c _ _ ?_
        intro d hd
        have := hbl c d hd
        simp [this]
    _ = _ := by simp

end
end Cluster
end UVLean

namespace UVLean
namespace Cluster
section
variable {Λ : Type*} [Fintype Λ] {adj : Λ → Λ → Prop}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {δ : ℝ} {t : Λ → Ω → ℝ}

theorem ZP_pos' (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) (hm : ∀ c, Measurable (t c))
    (hbd : ∀ c ω, Real.exp (-δ) ≤ t c ω ∧ t c ω ≤ Real.exp δ) (hI : IndepAdj adj μ t) (S : Finset Λ) :
    0 < ZP μ t S := by
  rw [ZP_eq h0 h1 hm hbd]
  exact mul_pos (Real.exp_pos _) (Zh_pos (polyW_of_indep h0 h1 hm hbd hI) S)

end
end Cluster
end UVLean
