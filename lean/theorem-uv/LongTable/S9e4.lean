/- Reply 22, job E (part 4): the telescoping estimate and elementary inequalities.  No `sorry`. -/
import LongTable.S9e3

open Finset Relation Classical

namespace UVLean
namespace Cluster
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
    intro x y hx hxy
    have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h2 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by linarith [Real.add_one_le_exp (-(y - x))]
    have h3 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have h5 : 0 ≤ y - x := by linarith
    nlinarith [Real.exp_pos (-x), Real.exp_pos (-(y - x))]
  rcases le_total x y with h | h
  · exact key x y hx h
  · rw [abs_sub_comm (Real.exp (-x)), abs_sub_comm x]; exact key y x hy h

theorem abs_log_sub_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : |Real.log x - Real.log y| ≤ |x - y| := by
  have key : ∀ x y : ℝ, 1 ≤ x → x ≤ y → |Real.log x - Real.log y| ≤ |x - y| := by
    intro x y hx hxy
    have h1 : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    have : Real.log y - Real.log x = Real.log (y / x) := by
      rw [Real.log_div (by linarith) (by linarith)]
    have h2 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have h3 : y / x - 1 = (y - x) / x := by field_simp
    have h4 : (y - x) / x ≤ y - x := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  rcases le_total x y with h | h
  · exact key x y hx h
  · rw [abs_sub_comm (Real.log x), abs_sub_comm x]; exact key y x hy h

section
variable {Λ : Type*} [Fintype Λ] {adj : Λ → Λ → Prop} {w : Finset Λ → ℝ} {θ : ℝ}

/-- `λ̂_c(S) = log Ẑ(S ∪ c) - log Ẑ(S)` -/
noncomputable def lamh (w : Finset Λ → ℝ) (c : Λ) (S : Finset Λ) : ℝ :=
  Real.log (Zh w (insert c S)) - Real.log (Zh w S)

theorem Zh_pos (hP : PolyW adj w θ) (S : Finset Λ) : 0 < Zh w S :=
  lt_of_lt_of_le one_pos (Zh_ge_one hP S)

theorem lamh_nonneg (hP : PolyW adj w θ) (c : Λ) (S : Finset Λ) : 0 ≤ lamh w c S := by
  unfold lamh
  have := Real.log_le_log (Zh_pos hP S) (Zh_mono hP (Finset.subset_insert c S))
  linarith

theorem lamh_mem (c : Λ) {S : Finset Λ} (h : c ∈ S) : lamh w c S = 0 := by
  unfold lamh; rw [Finset.insert_eq_of_mem h]; ring

/-- telescoping: removing the points of `D` one at a time -/
theorem telescope (hP : PolyW adj w θ) (e : ℝ) (S S' : Finset Λ) :
    ∀ D : Finset Λ, D ⊆ S → D ⊆ S' →
      (∀ X ⊆ D, ∀ d ∈ X, |lamh w d (S \ X) - lamh w d (S' \ X)| ≤ e) →
      |(Real.log (Zh w S) - Real.log (Zh w (S \ D))) -
        (Real.log (Zh w S') - Real.log (Zh w (S' \ D)))| ≤ D.card * e := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ _ _
    simp
  | @insert d D₀ hd ih =>
    intro hS hS' hX
    have hS0 : D₀ ⊆ S := (Finset.subset_insert _ _).trans hS
    have hS0' : D₀ ⊆ S' := (Finset.subset_insert _ _).trans hS'
    have ih' := ih hS0 hS0' (fun X hX' d' hd' => hX X (hX'.trans (Finset.subset_insert _ _)) d' hd')
    have hdS : d ∈ S := hS (mem_insert_self _ _)
    have hdS' : d ∈ S' := hS' (mem_insert_self _ _)
    have e1 : ∀ R : Finset Λ, d ∈ R → insert d (R \ insert d D₀) = R \ D₀ := by
      intro R hdR
      ext x
      simp only [mem_insert, mem_sdiff]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hdR, hd⟩
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x = d
        · exact Or.inl hx
        · exact Or.inr ⟨h1, by rintro (h | h); exact hx h; exact h2 h⟩
    have e2 : ∀ R : Finset Λ, d ∈ R → Real.log (Zh w R) - Real.log (Zh w (R \ insert d D₀)) =
        (Real.log (Zh w R) - Real.log (Zh w (R \ D₀))) + lamh w d (R \ insert d D₀) := by
      intro R hdR
      unfold lamh
      rw [e1 R hdR]; ring
    rw [e2 S hdS, e2 S' hdS', Finset.card_insert_of_notMem hd]
    have hnew := hX (insert d D₀) (Finset.Subset.refl _) d (mem_insert_self _ _)
    have : ∀ a b a' b' : ℝ, |(a + b) - (a' + b')| ≤ |a - a'| + |b - b'| := by
      intro a b a' b'
      calc |(a + b) - (a' + b')| = |(a - a') + (b - b')| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    refine le_trans (this _ _ _ _) ?_
    push_cast
    linarith

end

end Cluster
end UVLean
