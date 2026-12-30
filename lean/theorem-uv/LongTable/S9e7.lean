/- Reply 22, job E (part 7): the decay theorem for the cluster expansion.  No `sorry`. -/
import LongTable.S9e6

open Finset Relation Classical

namespace UVLean
namespace Cluster
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {Λ : Type*} [Fintype Λ] {adj : Λ → Λ → Prop} {w : Finset Λ → ℝ} {θ : ℝ}

/-- **Decay of the increments** (Job E).  If `S` and `S'` agree within graph distance `k` of `c`, then
`|λ̂_c(S) - λ̂_c(S')| ≤ β^(k+1)`, with `β = 8 (Δ+1) b`, `b = θ Δ²`. -/
theorem decay (hP : PolyW adj w θ) (hθ : 0 ≤ θ) (hsym : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a b, adj a b → a ≠ b) (Δ : ℕ) (hΔ1 : 1 ≤ Δ) (hΔ : ∀ s, (Nb adj s).card ≤ Δ)
    (hb : θ * (Δ : ℝ) ^ 2 ≤ 1 / 4) :
    ∀ (k : ℕ) (c : Λ) (S S' : Finset Λ), Agree adj k c S S' →
      |lamh w c S - lamh w c S'| ≤ (8 * ((Δ : ℝ) + 1) * (θ * (Δ : ℝ) ^ 2)) ^ (k + 1) := by
  set b : ℝ := θ * (Δ : ℝ) ^ 2 with hbdef
  have hb0 : 0 ≤ b := by positivity
  set β : ℝ := 8 * ((Δ : ℝ) + 1) * b with hβdef
  have hβ0 : 0 ≤ β := by positivity
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro c S S' hAg
  by_cases hcS : c ∈ S
  · have hcS' : c ∈ S' := (hAg c (Reach_mono adj (Nat.zero_le k) rfl)).1 hcS
    rw [lamh_mem c hcS, lamh_mem c hcS']
    simp only [sub_self, abs_zero]
    positivity
  have hcS' : c ∉ S' := fun h => hcS ((hAg c (Reach_mono adj (Nat.zero_le k) rfl)).2 h)
  -- the functions G
  let G : Finset Λ → Finset Λ → ℝ := fun T C =>
    if Conn adj c C ∧ C ⊆ insert c T then w C * rho w adj C T else 0
  have hGs : ∀ T : Finset Λ, ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C ⊆ insert c T),
      w C * rho w adj C T = ∑ C ∈ Finset.univ, G T C := by
    intro T; rw [Finset.sum_filter]
  have hE1 := exp_lamh hP hcS
  have hE2 := exp_lamh hP hcS'
  have hlog : |lamh w c S - lamh w c S'| ≤ |Real.exp (lamh w c S) - Real.exp (lamh w c S')| := by
    have a1 := abs_log_sub_le (Real.one_le_exp (lamh_nonneg hP c S)) (Real.one_le_exp (lamh_nonneg hP c S'))
    rwa [Real.log_exp, Real.log_exp] at a1
  rw [hE1, hE2, hGs S, hGs S'] at hlog
  have hdiff : |(1 + ∑ C ∈ Finset.univ, G S C) - (1 + ∑ C ∈ Finset.univ, G S' C)| ≤
      ∑ C ∈ Finset.univ, |G S C - G S' C| := by
    have : (1 + ∑ C ∈ Finset.univ, G S C) - (1 + ∑ C ∈ Finset.univ, G S' C) =
        ∑ C ∈ Finset.univ, (G S C - G S' C) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [this]
    exact Finset.abs_sum_le_sum_abs _ _
  -- pointwise bound
  let A : Finset Λ → ℝ := fun C => w C * ((C.card * (Δ + 1) : ℕ) * β ^ (k - C.card + 1))
  let H : Finset Λ → ℝ := fun C =>
    (if Conn adj c C ∧ C.card ≤ k then A C else 0) + (if Conn adj c C ∧ k + 1 ≤ C.card then w C else 0)
  have hGrange : ∀ (T C : Finset Λ), 0 ≤ G T C ∧ G T C ≤ w C := by
    intro T C
    by_cases h : Conn adj c C ∧ C ⊆ insert c T
    · simp only [G, if_pos h]
      exact ⟨mul_nonneg (hP.nonneg C) (rho_pos hP C T).le,
        mul_le_of_le_one_right (hP.nonneg C) (rho_le_one hP C T)⟩
    · simp only [G, if_neg h]; exact ⟨le_rfl, hP.nonneg C⟩
  have hAnn : ∀ C, 0 ≤ A C := fun C => by
    simp only [A]; exact mul_nonneg (hP.nonneg C) (by positivity)
  have hpw : ∀ C : Finset Λ, |G S C - G S' C| ≤ H C := by
    intro C
    have hH0 : 0 ≤ H C := by
      simp only [H]
      refine add_nonneg ?_ ?_
      · split_ifs
        · exact hAnn C
        · exact le_rfl
      · split_ifs
        · exact hP.nonneg C
        · exact le_rfl
    by_cases hC : Conn adj c C
    · by_cases hs : C.card ≤ k
      · have hpos : 0 < C.card := Finset.card_pos.2 ⟨c, hC.1⟩
        obtain ⟨j, hj⟩ : ∃ j, C.card = j + 1 := ⟨C.card - 1, by omega⟩
        have hr := (conn_walk hsym hirr j c C hC hj).2
        have hiff : C ⊆ insert c S ↔ C ⊆ insert c S' := by
          constructor
          · intro h x hx
            have := h hx
            rw [mem_insert] at this ⊢
            rcases this with h1 | h1
            · exact Or.inl h1
            · exact Or.inr ((hAg x (Reach_mono adj (by omega) (hr x hx))).1 h1)
          · intro h x hx
            have := h hx
            rw [mem_insert] at this ⊢
            rcases this with h1 | h1
            · exact Or.inl h1
            · exact Or.inr ((hAg x (Reach_mono adj (by omega) (hr x hx))).2 h1)
        have hrd := rho_diff hP hsym hirr Δ hΔ β hβ0 k c S S' hAg hC hj (by omega) IH
        by_cases hsub : C ⊆ insert c S
        · have hsub' : C ⊆ insert c S' := hiff.1 hsub
          have e1 : G S C = w C * rho w adj C S := by simp only [G, if_pos (And.intro hC hsub)]
          have e2 : G S' C = w C * rho w adj C S' := by simp only [G, if_pos (And.intro hC hsub')]
          rw [e1, e2, ← mul_sub, abs_mul, abs_of_nonneg (hP.nonneg C)]
          have : H C = A C := by
            simp only [H]
            rw [if_pos ⟨hC, hs⟩, if_neg (by rintro ⟨_, h⟩; omega), add_zero]
          rw [this]
          simp only [A]
          rw [hj]
          exact mul_le_mul_of_nonneg_left hrd (hP.nonneg C)
        · have hsub' : ¬ C ⊆ insert c S' := fun h => hsub (hiff.2 h)
          have n1 : ¬ (Conn adj c C ∧ C ⊆ insert c S) := fun h => hsub h.2
          have n2 : ¬ (Conn adj c C ∧ C ⊆ insert c S') := fun h => hsub' h.2
          have e1 : G S C = 0 := by simp only [G]; rw [if_neg n1]
          have e2 : G S' C = 0 := by simp only [G]; rw [if_neg n2]
          rw [e1, e2]; simpa using hH0
      · have hl : k + 1 ≤ C.card := by omega
        have h1 := hGrange S C
        have h2 := hGrange S' C
        have : H C = w C := by
          simp only [H]
          rw [if_neg (by rintro ⟨_, h⟩; omega), if_pos ⟨hC, hl⟩, zero_add]
        rw [this, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · have n1 : ¬ (Conn adj c C ∧ C ⊆ insert c S) := fun h => hC h.1
      have n2 : ¬ (Conn adj c C ∧ C ⊆ insert c S') := fun h => hC h.1
      have e1 : G S C = 0 := by simp only [G]; rw [if_neg n1]
      have e2 : G S' C = 0 := by simp only [G]; rw [if_neg n2]
      rw [e1, e2]; simpa using hH0
  -- sum of H
  have hsumH : ∑ C ∈ Finset.univ, H C =
      ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C.card ≤ k), A C +
      ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ k + 1 ≤ C.card), w C := by
    simp only [H]
    rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  -- small part
  have hsmall : ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C.card ≤ k), A C ≤
      β ^ (k + 1) * (1 / 3) := by
    have hmaps : ∀ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C.card ≤ k),
        C.card ∈ Finset.Icc 1 k := by
      intro C hC
      simp only [mem_filter, mem_univ, true_and] at hC
      have : 0 < C.card := Finset.card_pos.2 ⟨c, hC.1.1⟩
      simp only [mem_Icc]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ i ∈ Finset.Icc 1 k, ∑ C ∈ (Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C.card ≤ k)).filter
            (fun C => C.card = i), A C
        ≤ ∑ i ∈ Finset.Icc 1 k, β ^ (k + 1) * (1 / 4) ^ i := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          rw [mem_Icc] at hi
          have hfib : ∑ C ∈ (Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C.card ≤ k)).filter
              (fun C => C.card = i), A C =
              ((i * (Δ + 1) : ℕ) * β ^ (k - i + 1)) * ∑ C ∈ (Finset.univ.filter
                (fun C : Finset Λ => Conn adj c C ∧ C.card ≤ k)).filter (fun C => C.card = i), w C := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun C hC => ?_)
            simp only [mem_filter] at hC
            simp only [A]
            rw [hC.2, mul_comm]
          rw [hfib]
          have hw : ∑ C ∈ (Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C.card ≤ k)).filter
              (fun C => C.card = i), w C ≤ b ^ i := by
            refine le_trans ?_ (sum_w_size hP hθ hsym hirr Δ hΔ1 hΔ c hi.1)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun C _ _ => hP.nonneg C)
            intro C hC
            simp only [mem_filter, mem_univ, true_and] at hC ⊢
            exact ⟨hC.1.1, hC.2⟩
          have hcoef : 0 ≤ ((i * (Δ + 1) : ℕ) : ℝ) * β ^ (k - i + 1) := by positivity
          calc ((i * (Δ + 1) : ℕ) * β ^ (k - i + 1) : ℝ) * _ ≤ ((i * (Δ + 1) : ℕ) * β ^ (k - i + 1)) * b ^ i :=
                mul_le_mul_of_nonneg_left hw hcoef
            _ = (i * (Δ + 1) : ℝ) * β ^ (k - i + 1) * b ^ i := by push_cast; ring
            _ ≤ _ := term_bound Δ b β hb0 hβdef hi.1 hi.2
      _ = β ^ (k + 1) * ∑ i ∈ Finset.Icc 1 k, (1 / 4 : ℝ) ^ i := by rw [Finset.mul_sum]
      _ ≤ β ^ (k + 1) * (1 / 3) :=
          mul_le_mul_of_nonneg_left (geom_quarter k) (by positivity)
  -- large part
  have hlarge : ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ k + 1 ≤ C.card), w C ≤
      β ^ (k + 1) * (1 / 12) := by
    have h1 : ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ k + 1 ≤ C.card ∧ True), w C ≤
        4 / 3 * b ^ (k + 1) :=
      by rw [hbdef]; convert sum_w_tail hP hθ hsym hirr Δ hΔ1 hΔ hb c (m := k + 1) (by omega) (fun _ => True)
    have h2 : ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ k + 1 ≤ C.card), w C ≤
        ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ k + 1 ≤ C.card ∧ True), w C := by
      refine le_of_eq (Finset.sum_congr ?_ (fun _ _ => rfl))
      ext C; simp
    refine le_trans h2 (le_trans h1 ?_)
    have hbase : (16 : ℝ) ≤ 8 * ((Δ : ℝ) + 1) := by
      have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
      linarith
    have hpow : (8 * ((Δ : ℝ) + 1)) ^ 1 ≤ (8 * ((Δ : ℝ) + 1)) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hbe : β ^ (k + 1) = (8 * ((Δ : ℝ) + 1)) ^ (k + 1) * b ^ (k + 1) := by
      rw [hβdef, mul_pow]
    rw [hbe]
    have : 0 ≤ b ^ (k + 1) := by positivity
    nlinarith
  have hfinal : ∑ C ∈ Finset.univ, |G S C - G S' C| ≤ β ^ (k + 1) := by
    refine le_trans (Finset.sum_le_sum (fun C _ => hpw C)) ?_
    rw [hsumH]
    have : 0 ≤ β ^ (k + 1) := by positivity
    nlinarith
  exact le_trans hlog (le_trans hdiff hfinal)

end

end Cluster
end UVLean
