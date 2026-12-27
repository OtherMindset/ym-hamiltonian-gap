/- Reply 18, Lemma 6.6 (iii), part 1: the loop around a face of a cell, from `stepB`. -/
import LongTable.Cut5

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- the sum of `X_μ` over the `N` links of the edge in direction `μ` through the corner `s` -/
def esumB (N : ℕ) (X : Fld) (μ : Fin 3) (s : Site) : ℝ :=
  ∑ k ∈ range N, X μ (Function.update s μ (k : ℤ))

/-- index of an edge in `edgeSum` -/
def eidx (N : ℕ) (μ : Fin 3) (s : Site) : Fin 3 × Bool × Bool :=
  (μ, decide (s (μ + 1) = 0), decide (s (μ + 2) = 0))

theorem esumB_addG (N : ℕ) (X : Fld) (ψ : Site → ℝ) (μ : Fin 3) (s : Site) :
    esumB N (addG N X ψ) μ s =
      esumB N X μ s + (ψ (Function.update s μ (N : ℤ)) - ψ (Function.update s μ 0)) := by
  unfold esumB addG
  rw [Finset.sum_add_distrib]
  congr 1
  have : ∀ k ∈ range N, Dw N μ ψ (Function.update s μ (k : ℤ)) =
      ψ (Function.update s μ ((k + 1 : ℕ) : ℤ)) - ψ (Function.update s μ (k : ℤ)) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    unfold Dw
    rw [if_pos (by simp; exact_mod_cast hk')]
    have : Function.update s μ (k : ℤ) + e μ = Function.update s μ ((k + 1 : ℕ) : ℤ) := by
      funext j
      by_cases hj : j = μ
      · subst hj; simp [e]
      · simp [e, Function.update_of_ne hj, hj]
    rw [this]
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun k => ψ (Function.update s μ (k : ℤ)))]
  simp

theorem sq_esum_le (N : ℕ) (X : Fld) (μ : Fin 3) (s : Site) :
    esumB N X μ s ^ 2 ≤ N * ∑ k ∈ range N, X μ (Function.update s μ (k : ℤ)) ^ 2 := by
  unfold esumB
  have := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun k => X μ (Function.update s μ (k : ℤ)))
  simpa using this

theorem f3_cases : ∀ μ j : Fin 3, j = μ ∨ j = μ + 1 ∨ j = μ + 2 := by decide

theorem edge_term {N : ℕ} {s : Site} {μ : Fin 3} (hs : ∀ j, j ≠ μ → s j = 0 ∨ s j = N) (X : Fld) :
    ∑ k ∈ range N, X μ (Function.update s μ (k : ℤ)) ^ 2 =
      ∑ k ∈ range N, X μ (pt N μ (μ + 1) (μ + 2) (decide (s (μ + 1) = 0)) (decide (s (μ + 2) = 0)) k 0 0) ^ 2 := by
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 2
  have n1 : μ + 1 ≠ μ := (fin3_ne1 μ).symm
  have n2 : μ + 2 ≠ μ := (fin3_ne2 μ).symm
  have n12 : μ + 1 ≠ μ + 2 := fin3_ne12 μ
  have n21 : μ + 2 ≠ μ + 1 := (fin3_ne12 μ).symm
  have h1 := hs (μ + 1) n1
  have h2 := hs (μ + 2) n2
  funext j
  rcases f3_cases μ j with rfl | rfl | rfl
  · simp [pt, e, Pi.single_apply, n1, n2, fin3_ne1, fin3_ne2]
  · simp only [pt, e, Pi.add_apply, Pi.smul_apply, Pi.single_apply, Function.update_of_ne n1]
    simp [n1, n12, cc, fin3_ne1, fin3_ne12]
    rcases h1 with h | h <;> simp [h] <;> omega
  · simp only [pt, e, Pi.add_apply, Pi.smul_apply, Pi.single_apply, Function.update_of_ne n2]
    simp [n2, n21, cc, fin3_ne2, fin3_ne12]
    rcases h2 with h | h <;> simp [h] <;> omega

end
end Cube
end UVLean
