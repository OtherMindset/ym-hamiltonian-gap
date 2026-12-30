/- Reply 24, job B1 step 3 (part 4): the two double-counting estimates. No `sorry`. -/
import Mathlib

namespace UVLean
namespace Lat3
namespace Blk

variable {Lk Pq : Type*} [Fintype Lk] [Fintype Pq] [DecidableEq Pq]

theorem swap_sum2 (A : Lk → Finset Pq) (h : Lk → ℝ) :
    ∑ u, ∑ l ∈ Finset.univ.filter (fun l => u ∈ A l), h l = ∑ l, ((A l).card : ℝ) * h l := by
  have : ∀ u, ∑ l ∈ Finset.univ.filter (fun l => u ∈ A l), h l = ∑ l, if u ∈ A l then h l else 0 := fun u => by
    rw [Finset.sum_filter]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_filter]
  simp [mul_comm]

/-- source side: `Σ_u ω_u² (Σ_l j_l σ_l(u))² ≤ 4 c₁ c₂ K² Σ_l ν_l² j_l²` -/
theorem count_src (A : Lk → Finset Pq) (σ : Lk → Pq → ℝ) (j : Lk → ℝ) (ω : Pq → ℝ) (ν : Lk → ℝ)
    (K c1 c2 : ℝ) (hc20 : 0 ≤ c2)
    (hsupp : ∀ l u, σ l u ≠ 0 → u ∈ A l) (hσ : ∀ l u, σ l u ^ 2 ≤ K ^ 2)
    (hω : ∀ l, ∀ u ∈ A l, ω u ≤ 2 * ν l) (hω0 : ∀ u, 0 ≤ ω u)
    (hc1 : ∀ l, ((A l).card : ℝ) ≤ c1) (hc2 : ∀ u, ((Finset.univ.filter (fun l => u ∈ A l)).card : ℝ) ≤ c2) :
    ∑ u, ω u ^ 2 * (∑ l, j l * σ l u) ^ 2 ≤ 4 * c1 * c2 * K ^ 2 * ∑ l, ν l ^ 2 * j l ^ 2 := by
  set B : Pq → Finset Lk := fun u => Finset.univ.filter (fun l => u ∈ A l) with hB
  have hsum : ∀ u, ∑ l, j l * σ l u = ∑ l ∈ B u, j l * σ l u := fun u => by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => ?_)
    have : σ l u = 0 := by
      by_contra h; exact hl (by simpa [hB] using hsupp l u h)
    simp [this]
  have step : ∀ u, ω u ^ 2 * (∑ l, j l * σ l u) ^ 2 ≤ 4 * c2 * K ^ 2 * ∑ l ∈ B u, ν l ^ 2 * j l ^ 2 := by
    intro u
    rw [hsum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B u) (fun l => σ l u) (fun l => j l)
    have e1 : ∑ l ∈ B u, σ l u ^ 2 ≤ c2 * K ^ 2 := by
      calc ∑ l ∈ B u, σ l u ^ 2 ≤ ∑ l ∈ B u, K ^ 2 := Finset.sum_le_sum fun l _ => hσ l u
        _ = ((B u).card : ℝ) * K ^ 2 := by simp
        _ ≤ c2 * K ^ 2 := mul_le_mul_of_nonneg_right (hc2 u) (sq_nonneg _)
    have h1 : (∑ l ∈ B u, j l * σ l u) ^ 2 ≤ (c2 * K ^ 2) * ∑ l ∈ B u, j l ^ 2 := by
      have hcs' : (∑ l ∈ B u, σ l u * j l) ^ 2 ≤ (∑ l ∈ B u, σ l u ^ 2) * ∑ l ∈ B u, j l ^ 2 := hcs
      have : ∑ l ∈ B u, j l * σ l u = ∑ l ∈ B u, σ l u * j l := Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [this]
      exact hcs'.trans (mul_le_mul_of_nonneg_right e1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h2 : ω u ^ 2 * ∑ l ∈ B u, j l ^ 2 ≤ 4 * ∑ l ∈ B u, ν l ^ 2 * j l ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      have hl' : u ∈ A l := by simpa [hB] using hl
      have := hω l u hl'
      have h3 : ω u ^ 2 ≤ (2 * ν l) ^ 2 := pow_le_pow_left₀ (hω0 u) this 2
      nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (j l))]
    calc ω u ^ 2 * (∑ l ∈ B u, j l * σ l u) ^ 2 ≤ ω u ^ 2 * ((c2 * K ^ 2) * ∑ l ∈ B u, j l ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (c2 * K ^ 2) * (ω u ^ 2 * ∑ l ∈ B u, j l ^ 2) := by ring
      _ ≤ (c2 * K ^ 2) * (4 * ∑ l ∈ B u, ν l ^ 2 * j l ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * c2 * K ^ 2 * ∑ l ∈ B u, ν l ^ 2 * j l ^ 2 := by ring
  calc ∑ u, ω u ^ 2 * (∑ l, j l * σ l u) ^ 2 ≤ ∑ u, 4 * c2 * K ^ 2 * ∑ l ∈ B u, ν l ^ 2 * j l ^ 2 :=
        Finset.sum_le_sum fun u _ => step u
    _ = 4 * c2 * K ^ 2 * ∑ l, ((A l).card : ℝ) * (ν l ^ 2 * j l ^ 2) := by
        rw [← Finset.mul_sum, swap_sum2]
    _ ≤ 4 * c2 * K ^ 2 * ∑ l, c1 * (ν l ^ 2 * j l ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hc1 l) (by positivity)
    _ = 4 * c1 * c2 * K ^ 2 * ∑ l, ν l ^ 2 * j l ^ 2 := by rw [← Finset.mul_sum]; ring

theorem swap_sum (A : Lk → Finset Pq) (g : Pq → ℝ) :
    ∑ l, ∑ u ∈ A l, g u = ∑ u, ((Finset.univ.filter (fun l => u ∈ A l)).card : ℝ) * g u := by
  have : ∀ l, ∑ u ∈ A l, g u = ∑ u, if u ∈ A l then g u else 0 := fun l => by
    rw [← Finset.sum_filter]; congr 1; ext u; simp
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_filter]
  simp [mul_comm]

/-- solution side: `Σ_l ν_l² (Σ_u σ_l(u) a_u)² ≤ 4 c₂ K² Σ_u ω_u² a_u²` -/
theorem count_sol (A : Lk → Finset Pq) (σ : Lk → Pq → ℝ) (a : Pq → ℝ) (ω : Pq → ℝ) (ν : Lk → ℝ)
    (K c2 : ℝ) (hK : 0 ≤ K)
    (hsupp : ∀ l u, σ l u ≠ 0 → u ∈ A l) (hσ : ∀ l, ∑ u, σ l u ^ 2 ≤ K ^ 2)
    (hν : ∀ l, ∀ u ∈ A l, ν l ≤ 2 * ω u) (hν0 : ∀ l, 0 ≤ ν l)
    (hc2 : ∀ u, ((Finset.univ.filter (fun l => u ∈ A l)).card : ℝ) ≤ c2) :
    ∑ l, ν l ^ 2 * (∑ u, σ l u * a u) ^ 2 ≤ 4 * c2 * K ^ 2 * ∑ u, ω u ^ 2 * a u ^ 2 := by
  have hsum : ∀ l, ∑ u, σ l u * a u = ∑ u ∈ A l, σ l u * a u := fun l => by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => ?_)
    have : σ l u = 0 := by by_contra h; exact hu (hsupp l u h)
    simp [this]
  have hsq : ∀ l, ∑ u ∈ A l, σ l u ^ 2 ≤ K ^ 2 := fun l =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)).trans (hσ l)
  have step : ∀ l, ν l ^ 2 * (∑ u, σ l u * a u) ^ 2 ≤ 4 * K ^ 2 * ∑ u ∈ A l, ω u ^ 2 * a u ^ 2 := by
    intro l
    rw [hsum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (A l) (fun u => σ l u) (fun u => a u)
    have h1 : ν l ^ 2 * (∑ u ∈ A l, σ l u * a u) ^ 2 ≤ ν l ^ 2 * (K ^ 2 * ∑ u ∈ A l, a u ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      calc _ ≤ _ := hcs
        _ ≤ K ^ 2 * ∑ u ∈ A l, a u ^ 2 :=
          mul_le_mul_of_nonneg_right (hsq l) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine h1.trans ?_
    have : ν l ^ 2 * (K ^ 2 * ∑ u ∈ A l, a u ^ 2) = K ^ 2 * ∑ u ∈ A l, ν l ^ 2 * a u ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_; ring
    rw [this]
    have h2 : ∑ u ∈ A l, ν l ^ 2 * a u ^ 2 ≤ ∑ u ∈ A l, 4 * (ω u ^ 2 * a u ^ 2) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have := hν l u hu
      have h0 := hν0 l
      have h3 : ν l ^ 2 ≤ (2 * ω u) ^ 2 := pow_le_pow_left₀ h0 this 2
      nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (a u))]
    calc K ^ 2 * ∑ u ∈ A l, ν l ^ 2 * a u ^ 2 ≤ K ^ 2 * ∑ u ∈ A l, 4 * (ω u ^ 2 * a u ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = 4 * K ^ 2 * ∑ u ∈ A l, ω u ^ 2 * a u ^ 2 := by rw [← Finset.mul_sum]; ring
  calc ∑ l, ν l ^ 2 * (∑ u, σ l u * a u) ^ 2 ≤ ∑ l, 4 * K ^ 2 * ∑ u ∈ A l, ω u ^ 2 * a u ^ 2 :=
        Finset.sum_le_sum fun l _ => step l
    _ = 4 * K ^ 2 * ∑ u, ((Finset.univ.filter (fun l => u ∈ A l)).card : ℝ) * (ω u ^ 2 * a u ^ 2) := by
        rw [← Finset.mul_sum, swap_sum]
    _ ≤ 4 * K ^ 2 * ∑ u, c2 * (ω u ^ 2 * a u ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hc2 u) (by positivity)
    _ = 4 * c2 * K ^ 2 * ∑ u, ω u ^ 2 * a u ^ 2 := by rw [← Finset.mul_sum]; ring

end Blk
end Lat3
end UVLean
