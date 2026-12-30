/- Reply 24, job B1 step 4 (part 1): the weighted norm of `J = m⁻¹ J'`. No `sorry`. -/
import LongTable.Decay5

open Finset

namespace UVLean
namespace Decay

noncomputable section

variable {ι : Type*} [DecidableEq ι] (P : Finset ι)

theorem src_bound (m : ι → ι → ℝ) (κ ε : ℝ) (hκ : 1 ≤ κ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (4 * κ))
    (hlow : ∀ F, κ⁻¹ * dotP P F F ≤ dotP P F (mulP P m F))
    (w : ι → ℝ) (hw : ∀ u ∈ P, 0 < w u)
    (hrow : ∀ u ∈ P, ∑ v ∈ P, |m u v * (w u / w v - 1)| ≤ ε)
    (hcol : ∀ v ∈ P, ∑ u ∈ P, |m u v * (w u / w v - 1)| ≤ ε) (J : ι → ℝ) :
    nrmP P (fun u => w u * J u) ≤ 4 * κ * nrmP P (fun u => w u * mulP P m J u) := by
  have hκ0 : 0 < κ := by linarith
  set a : ι → ℝ := fun u => w u * J u with ha
  set j : ι → ℝ := fun u => w u * mulP P m J u with hj
  set M : ι → ι → ℝ := fun u v => m u v * (w u / w v - 1) with hM
  have hsch := schur P M ε hε0 hrow hcol a a
  have hid : dotP P a j = dotP P a (mulP P m a) + dotP P a (mulP P M a) := by
    unfold dotP
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← mul_add]
    congr 1
    simp only [mulP, hM, ha, hj]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := (hw v hv).ne'
    field_simp
    ring
  have hl := hlow a
  have hx := nrmP_nonneg P a
  have hsq := nrmP_sq P a
  have hcs := dotP_cs P a j
  have h1 : (3 / (4 * κ)) * nrmP P a ^ 2 ≤ dotP P a j := by
    rw [hid]
    have hb := (abs_le.mp hsch).1
    have e : κ⁻¹ - 1 / (4 * κ) = 3 / (4 * κ) := by field_simp; ring
    have e2 : 3 / (4 * κ) * nrmP P a ^ 2 = κ⁻¹ * nrmP P a ^ 2 - 1 / (4 * κ) * nrmP P a ^ 2 := by
      rw [← e]; ring
    have hl' : κ⁻¹ * nrmP P a ^ 2 ≤ dotP P a (mulP P m a) := by rw [hsq]; exact hl
    have : ε * nrmP P a * nrmP P a ≤ 1 / (4 * κ) * nrmP P a ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hε (sq_nonneg (nrmP P a))]
    linarith
  have h2 : dotP P a j ≤ nrmP P a * nrmP P j := (le_abs_self _).trans hcs
  by_cases h0 : nrmP P a = 0
  · rw [h0]; exact mul_nonneg (by positivity) (nrmP_nonneg P j)
  · have hp : 0 < nrmP P a := lt_of_le_of_ne hx (Ne.symm h0)
    have h3 : (3 / (4 * κ)) * nrmP P a ≤ nrmP P j := by
      by_contra hc; push Not at hc
      nlinarith
    have : nrmP P a ≤ 4 * κ / 3 * nrmP P j := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 4 * κ / 3)
      have e : 4 * κ / 3 * (3 / (4 * κ) * nrmP P a) = nrmP P a := by field_simp
      linarith
    have hj0 := nrmP_nonneg P j
    nlinarith

end
end Decay
