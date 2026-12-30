/- Reply 22, job E (part 5): one step of the decay induction.  No `sorry`. -/
import LongTable.S9e3
import LongTable.S9e4

open Finset Relation Classical

namespace UVLean
namespace Cluster
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {Λ : Type*} [Fintype Λ] {adj : Λ → Λ → Prop} {w : Finset Λ → ℝ} {θ : ℝ}

/-- `S` and `S'` agree within graph distance `k` of `c` -/
def Agree (adj : Λ → Λ → Prop) (k : ℕ) (c : Λ) (S S' : Finset Λ) : Prop :=
  ∀ d, Reach adj k c d → (d ∈ S ↔ d ∈ S')

/-- `ρ_C(S) = Ẑ(S \ N[C]) / Ẑ(S)` -/
noncomputable def rho (w : Finset Λ → ℝ) (adj : Λ → Λ → Prop) (C S : Finset Λ) : ℝ :=
  Zh w (S \ Ncl adj C) / Zh w S

theorem rho_pos (hP : PolyW adj w θ) (C S : Finset Λ) : 0 < rho w adj C S :=
  div_pos (Zh_pos hP _) (Zh_pos hP _)

theorem rho_le_one (hP : PolyW adj w θ) (C S : Finset Λ) : rho w adj C S ≤ 1 := by
  unfold rho
  rw [div_le_one (Zh_pos hP _)]
  exact Zh_mono hP Finset.sdiff_subset

theorem exp_lamh (hP : PolyW adj w θ) {c : Λ} {S : Finset Λ} (hc : c ∉ S) :
    Real.exp (lamh w c S) = 1 + ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C ⊆ insert c S),
        w C * rho w adj C S := by
  have hd := decomp hP hc
  have hpos := Zh_pos hP S
  unfold lamh
  rw [← Real.log_div (Zh_pos hP _).ne' hpos.ne', Real.exp_log (div_pos (Zh_pos hP _) hpos), hd]
  unfold rho
  rw [add_div, div_self hpos.ne', Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun C _ => ?_)
  ring

theorem Ncl_reach (hsym : ∀ a b, adj a b → adj b a) (hirr : ∀ a b, adj a b → a ≠ b) {c : Λ}
    {C : Finset Λ} (hC : Conn adj c C) {j : ℕ} (hj : C.card = j + 1) {x : Λ} (hx : x ∈ Ncl adj C) :
    Reach adj (j + 1) c x := by
  have hr := (conn_walk hsym hirr j c C hC hj).2
  rcases mem_Ncl.1 hx with h | ⟨y, hy, hyx⟩
  · exact Reach_mono adj (by omega) (hr x h)
  · exact Or.inr ⟨y, hr y hy, hyx⟩

theorem Ncl_card (Δ : ℕ) (hΔ : ∀ s, (Nb adj s).card ≤ Δ) (C : Finset Λ) :
    (Ncl adj C).card ≤ C.card * (Δ + 1) := by
  unfold Ncl
  refine le_trans (Finset.card_union_le _ _) ?_
  have : (C.biUnion (Nb adj)).card ≤ C.card * Δ := by
    refine le_trans Finset.card_biUnion_le ?_
    calc ∑ a ∈ C, (Nb adj a).card ≤ ∑ a ∈ C, Δ := Finset.sum_le_sum (fun a _ => hΔ a)
      _ = C.card * Δ := by simp
  nlinarith

theorem rho_diff (hP : PolyW adj w θ) (hsym : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a b, adj a b → a ≠ b) (Δ : ℕ) (hΔ : ∀ s, (Nb adj s).card ≤ Δ) (β : ℝ) (hβ : 0 ≤ β)
    (k : ℕ) (c : Λ) (S S' : Finset Λ) (hAg : Agree adj k c S S') {C : Finset Λ} (hC : Conn adj c C)
    {j : ℕ} (hj : C.card = j + 1) (hjk : j + 1 ≤ k)
    (IH : ∀ k' < k, ∀ (d : Λ) (T T' : Finset Λ), Agree adj k' d T T' →
      |lamh w d T - lamh w d T'| ≤ β ^ (k' + 1)) :
    |rho w adj C S - rho w adj C S'| ≤ ((j + 1) * (Δ + 1) : ℕ) * β ^ (k - (j + 1) + 1) := by
  have hN : ∀ x ∈ Ncl adj C, Reach adj (j + 1) c x := fun x hx => Ncl_reach hsym hirr hC hj hx
  have hag1 : ∀ x ∈ Ncl adj C, (x ∈ S ↔ x ∈ S') :=
    fun x hx => hAg x (Reach_mono adj hjk (hN x hx))
  set D : Finset Λ := S ∩ Ncl adj C with hD
  have hD' : D = S' ∩ Ncl adj C := by
    ext x
    simp only [hD, mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hag1 x h2).1 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hag1 x h2).2 h1, h2⟩
  have e1 : S \ Ncl adj C = S \ D := by
    ext x; simp only [hD, mem_sdiff, mem_inter]; tauto
  have e2 : S' \ Ncl adj C = S' \ D := by
    rw [hD']; ext x; simp only [mem_sdiff, mem_inter]; tauto
  have hDS : D ⊆ S := Finset.inter_subset_left
  have hDS' : D ⊆ S' := by rw [hD']; exact Finset.inter_subset_left
  have hDN : D ⊆ Ncl adj C := Finset.inter_subset_right
  have hcard : D.card ≤ (j + 1) * (Δ + 1) := by
    have := Ncl_card Δ hΔ C
    rw [hj] at this
    exact le_trans (Finset.card_le_card hDN) this
  have hx0 : ∀ T : Finset Λ, 0 ≤ Real.log (Zh w T) - Real.log (Zh w (T \ D)) := by
    intro T
    have := Real.log_le_log (Zh_pos hP (T \ D)) (Zh_mono hP (Finset.sdiff_subset (s := T) (t := D)))
    linarith
  have hrho : ∀ T : Finset Λ, T \ Ncl adj C = T \ D →
      rho w adj C T = Real.exp (-(Real.log (Zh w T) - Real.log (Zh w (T \ D)))) := by
    intro T hT
    have h1 : rho w adj C T = Zh w (T \ D) / Zh w T := by unfold rho; rw [hT]
    rw [h1, neg_sub, ← Real.log_div (Zh_pos hP _).ne' (Zh_pos hP _).ne',
      Real.exp_log (div_pos (Zh_pos hP _) (Zh_pos hP _))]
  have hexp := abs_exp_neg_sub_le (hx0 S) (hx0 S')
  rw [← hrho S e1, ← hrho S' e2] at hexp
  have htel := telescope hP (β ^ (k - (j + 1) + 1)) S S' D hDS hDS' (by
    intro X hXD d hd
    have hdN : d ∈ Ncl adj C := hDN (hXD hd)
    have hag : Agree adj (k - (j + 1)) d (S \ X) (S' \ X) := by
      intro x hx
      have hxr := Reach_trans adj (hN d hdN) (k - (j + 1)) hx
      have hk : j + 1 + (k - (j + 1)) = k := by omega
      rw [hk] at hxr
      have := hAg x hxr
      simp only [mem_sdiff, this]
    exact IH (k - (j + 1)) (by omega) d _ _ hag)
  have hpow : 0 ≤ β ^ (k - (j + 1) + 1) := pow_nonneg hβ _
  calc |rho w adj C S - rho w adj C S'| ≤ _ := hexp
    _ ≤ D.card * β ^ (k - (j + 1) + 1) := htel
    _ ≤ ((j + 1) * (Δ + 1) : ℕ) * β ^ (k - (j + 1) + 1) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hpow

end

end Cluster
end UVLean
