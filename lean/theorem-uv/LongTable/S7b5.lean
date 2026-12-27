/- Section 7, job B (part 5): entry bound `|m u v| ≤ (W+1)^4 M`.  No `sorry`. -/
import LongTable.S7b4

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

noncomputable section
attribute [local instance] Classical.propDecidable

/-- links on which `Rad δ_u` can be nonzero -/
def SupP (u : Pos × Fin 3) (e : Pos × Fin 3) : Prop :=
  match u.2 with
  | 0 => e.2 = 0 ∧ e.1.1 = u.1.1
  | 1 => e.2 = 0 ∧ e.1.1 = u.1.1 ∧ e.1.2.1 = u.1.2.1
  | 2 => e.2 = 1 ∧ e.1.1 = u.1.1 ∧ e.1.2.1 = u.1.2.1

theorem sum_ind_le_one (c : ℕ) (P : ℕ → Prop) (h : ∀ j j', P j → P j' → j = j') :
    ∑ j ∈ range c, (if P j then (1:ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have : ((range c).filter P).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact h a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  exact_mod_cast this

theorem sum_ind_nonneg (c : ℕ) (P : ℕ → Prop) : 0 ≤ ∑ j ∈ range c, (if P j then (1:ℝ) else 0) :=
  Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)

theorem Rad_dl_abs (u : Pos × Fin 3) (a b c : ℕ) (μ : Fin 3) :
    |Rad (dl u) a b c μ| ≤ if SupP u ((a, b, c), μ) then 1 else 0 := by
  obtain ⟨⟨u1, u2, u3⟩, I⟩ := u
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp
  have hI : I = 0 ∨ I = 1 ∨ I = 2 := by fin_cases I <;> simp
  rcases hμ with rfl | rfl | rfl <;> rcases hI with rfl | rfl | rfl <;>
    simp only [SupP, Rad, dl]
  all_goals first
    | (simp; done)
    | skip
  · -- μ = 0, I = 0
    have h0 : ∑ j ∈ range c, (if ((a, b, j), (1 : Fin 3)) = ((u1, u2, u3), (0 : Fin 3)) then (1:ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun j _ => by simp [Prod.ext_iff])
    rw [h0]
    by_cases ha : a = u1
    · subst ha
      have h1 := sum_ind_le_one b (fun j => ((a, j, 0), (0 : Fin 3)) = ((a, u2, u3), (0 : Fin 3)))
        (by intro j j' h h'; simp [Prod.ext_iff] at h h'; omega)
      have h2 := sum_ind_nonneg b (fun j => ((a, j, 0), (0 : Fin 3)) = ((a, u2, u3), (0 : Fin 3)))
      simp only [true_and, ite_true, neg_zero, zero_sub, abs_neg]
      exact le_trans (le_of_eq (abs_of_nonneg (by convert h2))) (by convert h1)
    · have : ∑ j ∈ range b, (if ((a, j, 0), (0 : Fin 3)) = ((u1, u2, u3), (0 : Fin 3)) then (1:ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [Prod.ext_iff, ha])
      rw [this]; simp [ha]
  · -- μ = 0, I = 1
    have h0 : ∑ j ∈ range b, (if ((a, j, 0), (0 : Fin 3)) = ((u1, u2, u3), (1 : Fin 3)) then (1:ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun j _ => by simp [Prod.ext_iff])
    rw [h0]
    by_cases ha : a = u1 ∧ b = u2
    · obtain ⟨rfl, rfl⟩ := ha
      have h1 := sum_ind_le_one c (fun j => ((a, b, j), (1 : Fin 3)) = ((a, b, u3), (1 : Fin 3)))
        (by intro j j' h h'; simp [Prod.ext_iff] at h h'; omega)
      have h2 := sum_ind_nonneg c (fun j => ((a, b, j), (1 : Fin 3)) = ((a, b, u3), (1 : Fin 3)))
      simp only [true_and, ite_true, sub_zero, abs_neg]
      exact le_trans (le_of_eq (abs_of_nonneg (by convert h2))) (by convert h1)
    · have : ∑ j ∈ range c, (if ((a, b, j), (1 : Fin 3)) = ((u1, u2, u3), (1 : Fin 3)) then (1:ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by
          have : ¬ (a = u1 ∧ b = u2) := ha
          simp only [Prod.ext_iff]
          rw [if_neg]; intro hh; exact this ⟨hh.1.1, hh.1.2.1⟩)
      rw [this]; simp [ha]
  · -- μ = 1, I = 2
    by_cases ha : a = u1 ∧ b = u2
    · obtain ⟨rfl, rfl⟩ := ha
      have h1 := sum_ind_le_one c (fun j => ((a, b, j), (2 : Fin 3)) = ((a, b, u3), (2 : Fin 3)))
        (by intro j j' h h'; simp [Prod.ext_iff] at h h'; omega)
      have h2 := sum_ind_nonneg c (fun j => ((a, b, j), (2 : Fin 3)) = ((a, b, u3), (2 : Fin 3)))
      simp only [true_and, ite_true, abs_neg]
      exact le_trans (le_of_eq (abs_of_nonneg (by convert h2))) (by convert h1)
    · have : ∑ j ∈ range c, (if ((a, b, j), (2 : Fin 3)) = ((u1, u2, u3), (2 : Fin 3)) then (1:ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by
          have : ¬ (a = u1 ∧ b = u2) := ha
          simp only [Prod.ext_iff]
          rw [if_neg]; intro hh; exact this ⟨hh.1.1, hh.1.2.1⟩)
      rw [this]; simp [ha]

end
end Cube7
end Lat3
end UVLean
