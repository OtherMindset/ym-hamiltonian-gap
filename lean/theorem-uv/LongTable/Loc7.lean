/- Lemma 6.8: algebra of the difference of two local energies.  No `sorry`. -/
import LongTable.Loc6

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem prod_le {x y Bx By B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ^ 2 ≤ Bx) (h2 : y ^ 2 ≤ By)
    (hB : 0 ≤ B) (h : Bx * By ≤ B ^ 2) : x * y ≤ B := by
  have h0 : 0 ≤ Bx := le_trans (sq_nonneg _) h1
  have : (x * y) ^ 2 ≤ B ^ 2 := by
    calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
      _ ≤ Bx * By := mul_le_mul h1 h2 (sq_nonneg _) h0
      _ ≤ B ^ 2 := h
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq this hB)

theorem BF_diff {n : Lat3.Tor} {N : ℕ} (Y₁ : Finset (CS n N)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ)
    (κ : ℝ) (hκ : 0 ≤ κ) (hsym : ∀ u v, m u v = m v u)
    (hpsd : ∀ F, 0 ≤ dotP (plaqsY N Y₁) F (mulP (plaqsY N Y₁) m F))
    (hup : ∀ F, dotP (plaqsY N Y₁) F (mulP (plaqsY N Y₁) m F) ≤ κ * dotP (plaqsY N Y₁) F F)
    (c : CS n N) (hc : c ∈ Y₁) (F F' : Lat3.Site n × Fin 3 → ℝ) :
    |BF N Y₁ m c F F - BF N Y₁ m c F' F'| ≤
      κ * nrmP (plaqsY N Y₁) (fun u => F u - F' u) * nrmP (plaqsY N Y₁) F +
      κ * nrmP (plaqsY N Y₁) F' * nrmP (plaqsY N Y₁) (fun u => F u - F' u) := by
  have e : BF N Y₁ m c F F - BF N Y₁ m c F' F' =
      BF N Y₁ m c (fun u => F u - F' u) F + BF N Y₁ m c F' (fun u => F u - F' u) := by
    unfold BF mulP
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp only [mul_sub, Finset.sum_sub_distrib, sub_mul]
    ring
  rw [e]
  have h1 := BF_bound Y₁ m κ hκ hsym hpsd hup c hc (fun u => F u - F' u) F
  have h2 := BF_bound Y₁ m κ hκ hsym hpsd hup c hc F' (fun u => F u - F' u)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end
end Cube
end UVLean
