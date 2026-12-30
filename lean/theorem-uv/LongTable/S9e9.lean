/- Reply 22, job E (part 9): decay of the increments `λ_c(S)` of `log E ∏ t_c`.  No `sorry`. -/
import LongTable.S9e8

open Finset Relation Classical MeasureTheory ProbabilityTheory

namespace UVLean
namespace Cluster
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {Λ : Type*} [Fintype Λ] {adj : Λ → Λ → Prop}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {δ : ℝ} {t : Λ → Ω → ℝ}

/-- `λ_c(S) = log Z(S ∪ c) - log Z(S)` -/
noncomputable def lam (μ : Measure Ω) (t : Λ → Ω → ℝ) (c : Λ) (S : Finset Λ) : ℝ :=
  Real.log (ZP μ t (insert c S)) - Real.log (ZP μ t S)

theorem lam_eq (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) (hm : ∀ c, Measurable (t c))
    (hbd : ∀ c ω, Real.exp (-δ) ≤ t c ω ∧ t c ω ≤ Real.exp δ) (hI : IndepAdj adj μ t)
    {c : Λ} {S : Finset Λ} (hc : c ∉ S) :
    lam μ t c S = -δ + lamh (wP μ δ t) c S := by
  have hP := polyW_of_indep h0 h1 hm hbd hI
  unfold lam lamh
  rw [ZP_eq h0 h1 hm hbd, ZP_eq h0 h1 hm hbd,
    Real.log_mul (Real.exp_pos _).ne' (Zh_pos hP _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Zh_pos hP _).ne', Real.log_exp, Real.log_exp,
    Finset.card_insert_of_notMem hc]
  push_cast
  ring

/-- **Decay of `λ_c`** (Job E): if `S`, `S'` agree within graph distance `k` of `c`, then
`|λ_c(S) - λ_c(S')| ≤ (8 (Δ+1) · 3δΔ²)^(k+1)`. -/
theorem decay_lam (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) (hm : ∀ c, Measurable (t c))
    (hbd : ∀ c ω, Real.exp (-δ) ≤ t c ω ∧ t c ω ≤ Real.exp δ) (hI : IndepAdj adj μ t)
    (hsym : ∀ a b, adj a b → adj b a) (hirr : ∀ a b, adj a b → a ≠ b) (Δ : ℕ) (hΔ1 : 1 ≤ Δ)
    (hΔ : ∀ s, (Nb adj s).card ≤ Δ) (hb : 3 * δ * (Δ : ℝ) ^ 2 ≤ 1 / 4)
    (k : ℕ) (c : Λ) (S S' : Finset Λ) (hAg : Agree adj k c S S') :
    |lam μ t c S - lam μ t c S'| ≤ (8 * ((Δ : ℝ) + 1) * (3 * δ * (Δ : ℝ) ^ 2)) ^ (k + 1) := by
  have hP := polyW_of_indep h0 h1 hm hbd hI
  have hθ : (0 : ℝ) ≤ 3 * δ := by linarith
  by_cases hcS : c ∈ S
  · have hcS' : c ∈ S' := (hAg c (Reach_mono adj (Nat.zero_le k) rfl)).1 hcS
    have a1 : lam μ t c S = 0 := by unfold lam; rw [Finset.insert_eq_of_mem hcS]; ring
    have a2 : lam μ t c S' = 0 := by unfold lam; rw [Finset.insert_eq_of_mem hcS']; ring
    rw [a1, a2]; simp only [sub_self, abs_zero]
    have : 0 ≤ 3 * δ * (Δ : ℝ) ^ 2 := by positivity
    positivity
  · have hcS' : c ∉ S' := fun h => hcS ((hAg c (Reach_mono adj (Nat.zero_le k) rfl)).2 h)
    rw [lam_eq h0 h1 hm hbd hI hcS, lam_eq h0 h1 hm hbd hI hcS']
    have := decay hP hθ hsym hirr Δ hΔ1 hΔ hb k c S S' hAg
    have e : (-δ + lamh (wP μ δ t) c S) - (-δ + lamh (wP μ δ t) c S') =
        lamh (wP μ δ t) c S - lamh (wP μ δ t) c S' := by ring
    rw [e]
    exact this

end
end Cluster
end UVLean
