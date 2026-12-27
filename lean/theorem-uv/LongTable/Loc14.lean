/- Lemma 6.8 (ii): the per-cell inclusion–exclusion identity.  No `sorry`. -/
import LongTable.Loc13

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem ident {n : Lat3.Tor} {N : ℕ} [∀ j, NeZero (n j / N)] (c : CS n N) (M : ℕ) (hM : ∀ j, M ≤ n j / N)
    (E : Finset (CS n N) → ℝ) :
    ∑ s₁ ∈ range 2, ∑ s₂ ∈ range 2, ∑ s₃ ∈ range 2, (-1 : ℝ) ^ s₁ * ((-1 : ℝ) ^ s₂ * ((-1 : ℝ) ^ s₃ *
        ∑ y : CS n N, (if c ∈ Bs y M s₁ s₂ s₃ then E (Bs y M s₁ s₂ s₃) else 0))) =
      inc3g M M M (fun a₁ b₁ a₂ b₂ a₃ b₃ =>
        E (Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1)))) := by
  rw [inc3g_signed]
  have h1 : ∀ s₁ s₂ s₃ : ℕ, ∑ y : CS n N, (if c ∈ Bs y M s₁ s₂ s₃ then E (Bs y M s₁ s₂ s₃) else 0) =
      ∑ i₁ ∈ Ico s₁ M, ∑ i₂ ∈ Ico s₂ M, ∑ i₃ ∈ Ico s₃ M,
        E (Bx c (i₁ - s₁) (M - 1 - i₁) (i₂ - s₂) (M - 1 - i₂) (i₃ - s₃) (M - 1 - i₃)) := by
    intro s₁ s₂ s₃
    rw [sum_y_box c M s₁ s₂ s₃ hM (fun y => E (Bs y M s₁ s₂ s₃))]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun i₁ h₁ => ?_)
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun i₂ h₂ => ?_)
    refine Finset.sum_congr rfl (fun i₃ h₃ => ?_)
    rw [Finset.mem_Ico] at h₁ h₂ h₃
    rw [Bs_eq_Bx c h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2]
  have h2 : ∀ s₁ s₂ s₃ : ℕ, ∀ i₁ ∈ Ico s₁ M, ∀ i₂ ∈ Ico s₂ M, ∀ i₃ ∈ Ico s₃ M,
      Bx c (i₁ - s₁) (M - 1 - i₁) (i₂ - s₂) (M - 1 - i₂) (i₃ - s₃) (M - 1 - i₃) =
      Bx c (min (i₁ - s₁) (M - 1)) (min (M - 1 - i₁) (M - 1)) (min (i₂ - s₂) (M - 1)) (min (M - 1 - i₂) (M - 1))
        (min (i₃ - s₃) (M - 1)) (min (M - 1 - i₃) (M - 1)) := by
    intro s₁ s₂ s₃ i₁ h₁ i₂ h₂ i₃ h₃
    rw [Finset.mem_Ico] at h₁ h₂ h₃
    rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega),
      min_eq_left (by omega), min_eq_left (by omega)]
  simp only [h1]
  rw [← reorder6 M (fun s₁ s₂ s₃ i₁ i₂ i₃ => (-1 : ℝ) ^ s₁ * ((-1 : ℝ) ^ s₂ * ((-1 : ℝ) ^ s₃ *
      E (Bx c (min (i₁ - s₁) (M - 1)) (min (M - 1 - i₁) (M - 1)) (min (i₂ - s₂) (M - 1)) (min (M - 1 - i₂) (M - 1))
        (min (i₃ - s₃) (M - 1)) (min (M - 1 - i₃) (M - 1)))))) ]
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => Finset.sum_congr rfl (fun s₃ _ => ?_)))
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i₁ h₁ => Finset.sum_congr rfl (fun i₂ h₂ => Finset.sum_congr rfl (fun i₃ h₃ => ?_)))
  rw [h2 s₁ s₂ s₃ i₁ h₁ i₂ h₂ i₃ h₃]

end
end Cube
end UVLean
