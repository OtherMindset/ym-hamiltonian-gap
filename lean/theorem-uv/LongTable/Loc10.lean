/- Lemma 6.8 (ii): signed sums and the sum of the local energies.  No `sorry`. -/
import LongTable.InclusionExclusion
import LongTable.Loc9

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem inc1_signed (M : ℕ) (F : ℕ → ℕ → ℝ) :
    inc1 M F = ∑ s ∈ range 2, (-1 : ℝ) ^ s * ∑ i ∈ Ico s M, F (i - s) (M - 1 - i) := by
  have h0 : ∑ i ∈ Ico 0 M, F (i - 0) (M - 1 - i) = ∑ i ∈ range M, F i (M - 1 - i) := by
    rw [Finset.range_eq_Ico]; simp
  have h1 : ∑ i ∈ Ico 1 M, F (i - 1) (M - 1 - i) = ∑ i ∈ range (M - 1), F i (M - 2 - i) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have e1 : 1 + k - 1 = k := by omega
    have e2 : M - 1 - (1 + k) = M - 2 - k := by omega
    rw [e1, e2]
  unfold inc1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1]
  simp only [pow_zero, pow_one]
  ring

theorem inc3g_signed (M : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    inc3g M M M G =
      ∑ s₁ ∈ range 2, ∑ i₁ ∈ Ico s₁ M, ∑ s₂ ∈ range 2, ∑ i₂ ∈ Ico s₂ M, ∑ s₃ ∈ range 2, ∑ i₃ ∈ Ico s₃ M,
        (-1 : ℝ) ^ s₁ * ((-1 : ℝ) ^ s₂ * ((-1 : ℝ) ^ s₃ *
          G (i₁ - s₁) (M - 1 - i₁) (i₂ - s₂) (M - 1 - i₂) (i₃ - s₃) (M - 1 - i₃))) := by
  unfold inc3g
  simp only [inc1_signed, Finset.mul_sum]

end
end Cube
end UVLean
