/- Section 7, job B (part 6): entry bound `|m u v| ≤ (W+1)^4 M`.  No `sorry`. -/
import LongTable.S7b5

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

noncomputable section
attribute [local instance] Classical.propDecidable

theorem coords_CL {W : ℕ} {e : Pos × Fin 3} (he : e ∈ CL W) :
    e.1.2.1 < W + 1 ∧ e.1.2.2 < W + 1 := by
  simp only [CL, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at he
  exact ⟨he.1.2.1, he.1.2.2⟩

theorem card_sup (W : ℕ) (u : Pos × Fin 3) : ((CL W).filter (SupP u)).card ≤ (W + 1) ^ 2 := by
  have h : ((CL W).filter (SupP u)).card ≤ (range (W + 1) ×ˢ range (W + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun e => (e.1.2.1, e.1.2.2)) ?_ ?_
    · intro e he
      have := coords_CL (Finset.mem_filter.mp (by simpa using he)).1
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      exact this
    · rintro ⟨⟨a, b, c⟩, μ⟩ he ⟨⟨a', b', c'⟩, μ'⟩ he' hh
      have h1 := (Finset.mem_filter.mp (by simpa using he)).2
      have h2 := (Finset.mem_filter.mp (by simpa using he')).2
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      obtain ⟨⟨u1, u2, u3⟩, I⟩ := u
      have hI : I = 0 ∨ I = 1 ∨ I = 2 := by fin_cases I <;> simp
      rcases hI with rfl | rfl | rfl <;> simp only [SupP] at h1 h2 <;>
        simp only [Prod.mk.injEq] <;> grind
  simpa [sq] using h

theorem sum_ind_card (W : ℕ) (u : Pos × Fin 3) :
    ∑ e ∈ CL W, (if SupP u e then (1:ℝ) else 0) ≤ ((W + 1) ^ 2 : ℕ) := by
  rw [Finset.sum_boole]
  exact_mod_cast card_sup W u

theorem ev_Rad_dl_abs (u e : Pos × Fin 3) :
    |ev (Rad (dl u)) e| ≤ if SupP u e then (1:ℝ) else 0 := by
  obtain ⟨⟨a, b, c⟩, μ⟩ := e
  exact Rad_dl_abs u a b c μ

theorem prod_ind_le (W : ℕ) (u v : Pos × Fin 3)
    (n2 : 0 ≤ ∑ e ∈ CL W, (if SupP v e then (1:ℝ) else 0))
    (s1 : ∑ e ∈ CL W, (if SupP u e then (1:ℝ) else 0) ≤ ((W + 1) ^ 2 : ℕ))
    (s2 : ∑ e ∈ CL W, (if SupP v e then (1:ℝ) else 0) ≤ ((W + 1) ^ 2 : ℕ)) :
    (∑ e ∈ CL W, (if SupP u e then (1:ℝ) else 0)) * (∑ e' ∈ CL W, (if SupP v e' then (1:ℝ) else 0))
      ≤ ((W : ℝ) + 1) ^ 4 := by
  have e1 : (((W + 1) ^ 2 : ℕ) : ℝ) = ((W : ℝ) + 1) ^ 2 := by push_cast; ring
  rw [e1] at s1 s2
  exact le_trans (mul_le_mul s1 s2 n2 (by positivity)) (le_of_eq (by ring))

theorem term_bound (W : ℕ) (Q : Pos × Fin 3 → Pos × Fin 3 → ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ e ∈ CL W, ∀ e' ∈ CL W, |Q e e'| ≤ M) (u v e e' : Pos × Fin 3)
    (he : e ∈ CL W) (he' : e' ∈ CL W) :
    |ev (Rad (dl u)) e * Q e e' * ev (Rad (dl v)) e'|
      ≤ (if SupP u e then (1:ℝ) else 0) * M * (if SupP v e' then (1:ℝ) else 0) := by
  rw [abs_mul, abs_mul]
  have a1 := ev_Rad_dl_abs u e
  have a2 := ev_Rad_dl_abs v e'
  have a3 := hM e he e' he'
  have n1 := abs_nonneg (ev (Rad (dl u)) e)
  have n2 := abs_nonneg (ev (Rad (dl v)) e')
  have n3 := abs_nonneg (Q e e')
  exact mul_le_mul (mul_le_mul a1 a3 n3 (le_trans n1 a1)) a2 n2
    (mul_nonneg (le_trans n1 a1) hM0)

theorem split_sum (W : ℕ) (M : ℝ) (u v : Pos × Fin 3) :
    ∑ e ∈ CL W, ∑ e' ∈ CL W, ((if SupP u e then (1:ℝ) else 0) * M * (if SupP v e' then (1:ℝ) else 0))
      = M * ((∑ e ∈ CL W, (if SupP u e then (1:ℝ) else 0)) *
          (∑ e' ∈ CL W, (if SupP v e' then (1:ℝ) else 0))) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e' _ => ?_)
  ring

/-- B4: entries of `m = Radᵀ Q Rad` -/
theorem mQ_bound (W : ℕ) (Q : Pos × Fin 3 → Pos × Fin 3 → ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ e ∈ CL W, ∀ e' ∈ CL W, |Q e e'| ≤ M) (u v : Pos × Fin 3) :
    |mQ W Q u v| ≤ ((W : ℝ) + 1) ^ 4 * M := by
  unfold mQ Qbil
  have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun e (he : e ∈ CL W) =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun e' (he' : e' ∈ CL W) =>
      term_bound W Q M hM0 hM u v e e' he he'))))
  have n2 : 0 ≤ ∑ e ∈ CL W, (if SupP v e then (1:ℝ) else 0) :=
    Finset.sum_nonneg (fun e _ => by split_ifs <;> norm_num)
  have s3 := prod_ind_le W u v n2 (sum_ind_card W u) (sum_ind_card W v)
  refine (h1.trans (le_of_eq (split_sum W M u v))).trans ?_
  rw [mul_comm (((W : ℝ) + 1) ^ 4) M]
  exact mul_le_mul_of_nonneg_left s3 hM0

end
end Cube7
end Lat3
end UVLean
