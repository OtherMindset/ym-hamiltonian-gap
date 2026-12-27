/- Lemma 6.8 (ii): the localised quadratic form agrees with the global one.  No `sorry`. -/
import LongTable.Loc15

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- the signed sum over boxes of the quadratic forms of the box minimisers -/
def qloc {n : Lat3.Tor} (N : ℕ) [∀ j, NeZero (n j / N)] (Y : Finset (CS n N)) (M : ℕ)
    (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ) (Abf : Finset (CS n N) → Lat3.Link n → ℝ) : ℝ :=
  ∑ s₁ ∈ range 2, ∑ s₂ ∈ range 2, ∑ s₃ ∈ range 2, (-1 : ℝ) ^ (s₁ + s₂ + s₃) *
    ∑ y : CS n N, qf N (Y ∩ Bs y M s₁ s₂ s₃) m (Abf (Y ∩ Bs y M s₁ s₂ s₃))

theorem qloc_eq {n : Lat3.Tor} {N : ℕ} [∀ j, NeZero (n j / N)] (Y : Finset (CS n N)) (M : ℕ)
    (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ) (Abf : Finset (CS n N) → Lat3.Link n → ℝ)
    (hM : ∀ j, M ≤ n j / N) :
    qloc N Y M m Abf = ∑ c ∈ Y, inc3g M M M (fun a₁ b₁ a₂ b₂ a₃ b₃ =>
      ecell N (Y ∩ Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1))) m
        (Abf (Y ∩ Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1)))) c) := by
  have key : ∀ c ∈ Y, inc3g M M M (fun a₁ b₁ a₂ b₂ a₃ b₃ =>
      ecell N (Y ∩ Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1))) m
        (Abf (Y ∩ Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1)))) c) =
      ∑ s₁ ∈ range 2, ∑ s₂ ∈ range 2, ∑ s₃ ∈ range 2, (-1 : ℝ) ^ s₁ * ((-1 : ℝ) ^ s₂ * ((-1 : ℝ) ^ s₃ *
        ∑ y : CS n N, (if c ∈ Bs y M s₁ s₂ s₃ then ecell N (Y ∩ Bs y M s₁ s₂ s₃) m (Abf (Y ∩ Bs y M s₁ s₂ s₃)) c else 0))) := by
    intro c _
    rw [← ident c M hM (fun Z => ecell N (Y ∩ Z) m (Abf (Y ∩ Z)) c)]
  rw [Finset.sum_congr rfl key]
  unfold qloc
  symm
  refine Finset.sum_comm.trans (Finset.sum_congr rfl (fun s₁ _ => ?_))
  refine Finset.sum_comm.trans (Finset.sum_congr rfl (fun s₂ _ => ?_))
  refine Finset.sum_comm.trans (Finset.sum_congr rfl (fun s₃ _ => ?_))
  calc ∑ c ∈ Y, (-1 : ℝ) ^ s₁ * ((-1 : ℝ) ^ s₂ * ((-1 : ℝ) ^ s₃ *
          ∑ y : CS n N, (if c ∈ Bs y M s₁ s₂ s₃ then ecell N (Y ∩ Bs y M s₁ s₂ s₃) m (Abf (Y ∩ Bs y M s₁ s₂ s₃)) c else 0)))
      = ∑ c ∈ Y, (-1 : ℝ) ^ (s₁ + s₂ + s₃) *
          ∑ y : CS n N, (if c ∈ Bs y M s₁ s₂ s₃ then ecell N (Y ∩ Bs y M s₁ s₂ s₃) m (Abf (Y ∩ Bs y M s₁ s₂ s₃)) c else 0) := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [pow_add, pow_add]; ring
    _ = (-1 : ℝ) ^ (s₁ + s₂ + s₃) *
          ∑ y : CS n N, ∑ c ∈ Y, (if c ∈ Bs y M s₁ s₂ s₃ then ecell N (Y ∩ Bs y M s₁ s₂ s₃) m (Abf (Y ∩ Bs y M s₁ s₂ s₃)) c else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, sum_ecell]

end
end Cube
end UVLean
