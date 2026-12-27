/- Lemma 6.8 (ii): the signed sum of the local energies of the minimisers of the boxes.  No `sorry`. -/
import LongTable.Loc12

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem sum_ecell {n : Lat3.Tor} {N : ℕ} (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ)
    (Y₂ : Finset (CS n N)) (Ab : Lat3.Link n → ℝ) :
    ∑ c ∈ Y₂, ecell N Y₂ m Ab c = qf N Y₂ m Ab := by
  unfold ecell qf dotP
  refine (Finset.sum_comm' (t' := plaqsY N Y₂) (s' := fun u => Y₂.filter (fun c => u ∈ plaqsOf N c)) ?_).trans ?_
  · intro c u
    simp only [Finset.mem_filter, mem_plaqsY]
    constructor
    · rintro ⟨hc, hu⟩; exact ⟨⟨hc, hu⟩, c, hc, hu⟩
    · rintro ⟨⟨hc, hu⟩, _⟩; exact ⟨hc, hu⟩
  · refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [← Finset.sum_mul]
    obtain ⟨c, hc, hu'⟩ := mem_plaqsY.mp hu
    have hpos : 0 < mult N Y₂ u := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hu'⟩⟩
    have hne : (mult N Y₂ u : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    unfold mult at hne ⊢
    rw [mul_one_div_cancel hne, one_mul]

theorem reorder6 (M : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ s₁ ∈ range 2, ∑ s₂ ∈ range 2, ∑ s₃ ∈ range 2, ∑ i₁ ∈ Ico s₁ M, ∑ i₂ ∈ Ico s₂ M, ∑ i₃ ∈ Ico s₃ M,
      f s₁ s₂ s₃ i₁ i₂ i₃ =
    ∑ s₁ ∈ range 2, ∑ i₁ ∈ Ico s₁ M, ∑ s₂ ∈ range 2, ∑ i₂ ∈ Ico s₂ M, ∑ s₃ ∈ range 2, ∑ i₃ ∈ Ico s₃ M,
      f s₁ s₂ s₃ i₁ i₂ i₃ := by
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  calc ∑ s₂ ∈ range 2, ∑ s₃ ∈ range 2, ∑ i₁ ∈ Ico s₁ M, ∑ i₂ ∈ Ico s₂ M, ∑ i₃ ∈ Ico s₃ M, f s₁ s₂ s₃ i₁ i₂ i₃
      = ∑ s₂ ∈ range 2, ∑ i₁ ∈ Ico s₁ M, ∑ s₃ ∈ range 2, ∑ i₂ ∈ Ico s₂ M, ∑ i₃ ∈ Ico s₃ M, f s₁ s₂ s₃ i₁ i₂ i₃ :=
        Finset.sum_congr rfl (fun s₂ _ => Finset.sum_comm)
    _ = ∑ i₁ ∈ Ico s₁ M, ∑ s₂ ∈ range 2, ∑ s₃ ∈ range 2, ∑ i₂ ∈ Ico s₂ M, ∑ i₃ ∈ Ico s₃ M, f s₁ s₂ s₃ i₁ i₂ i₃ :=
        Finset.sum_comm
    _ = ∑ i₁ ∈ Ico s₁ M, ∑ s₂ ∈ range 2, ∑ i₂ ∈ Ico s₂ M, ∑ s₃ ∈ range 2, ∑ i₃ ∈ Ico s₃ M, f s₁ s₂ s₃ i₁ i₂ i₃ :=
        Finset.sum_congr rfl (fun i₁ _ => Finset.sum_congr rfl (fun s₂ _ => Finset.sum_comm))
    _ = ∑ i₁ ∈ Ico s₁ M, ∑ s₂ ∈ range 2, ∑ i₂ ∈ Ico s₂ M, ∑ s₃ ∈ range 2, ∑ i₃ ∈ Ico s₃ M, f s₁ s₂ s₃ i₁ i₂ i₃ := rfl

end
end Cube
end UVLean
