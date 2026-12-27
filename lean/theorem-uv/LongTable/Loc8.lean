/- Lemma 6.8: helper estimates for the comparison of two local energies.  No `sorry`. -/
import LongTable.Loc7

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem exp_ge_third {x : ℝ} (h : -1 ≤ x) : 1 / 3 ≤ Real.exp x := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (-1) ≤ Real.exp x := Real.exp_le_exp.mpr h
  have h3 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have h4 : 1 / 3 ≤ (Real.exp 1)⁻¹ := by
    rw [one_div]
    apply inv_anti₀ (Real.exp_pos 1)
    linarith
  linarith

theorem cell_low {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) {W : ℝ}
    (hW : 4 ≤ W) (c c₂ : CS n N) (h : cdc c₂ c ≤ 1) :
    1 / 3 ≤ ew N (2 * W) (iota N c 0) (iota N c₂ 0) ^ 2 ∧ 1 / 3 ≤ ew N W (iota N c 0) (iota N c₂ 0) ^ 2 := by
  have hW0 : 0 < W := by linarith
  have h1 := ew_cell_low hN hd hge hW0 c c₂
  have h2 : (cdc c₂ c : ℝ) ≤ 1 := by exact_mod_cast h
  have h3 : -(2 / W) ≤ -((cdc c₂ c : ℝ) + 1) / W := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by linarith) hW0.le
  have h4 : Real.exp (-(2 / W)) ≤ ew N W (iota N c 0) (iota N c₂ 0) :=
    (Real.exp_le_exp.mpr h3).trans h1
  have h5 : (2 : ℝ) / W ≤ 1 / 2 := by rw [div_le_iff₀ hW0]; linarith
  have h6 : 1 / 3 ≤ Real.exp (-(2 / W)) := exp_ge_third (by linarith)
  have h7 : 1 / 3 ≤ Real.exp (-(4 / W)) := exp_ge_third (by
    have : (4 : ℝ) / W ≤ 1 := by rw [div_le_one hW0]; exact hW
    linarith)
  have h8 : Real.exp (-(4 / W)) = Real.exp (-(2 / W)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  constructor
  · rw [ew2 N hW0.ne' hN]
    exact h6.trans h4 |>.trans' (by norm_num)  |>.trans (by nlinarith [Real.exp_pos (-(2 / W)), h4, ew_pos N W (iota N c 0) (iota N c₂ 0)])
  · have : Real.exp (-(2 / W)) ^ 2 ≤ ew N W (iota N c 0) (iota N c₂ 0) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h4 2
    linarith

theorem CPY_mono {n : Lat3.Tor} {N : ℕ} {Y Y' : Finset (CS n N)} (h : Y ⊆ Y') : CPY Y ⊆ CPY Y' := by
  unfold CPY
  exact Finset.image_subset_image (Finset.product_subset_product_left h)

theorem Ener_split {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) (A B : Lat3.Link n → ℝ) :
    Ener N (Xc N c (fun l => A l - B l)) ≤
      2 * ∑ u ∈ plaqsOf N c, dT A u ^ 2 + 2 * ∑ u ∈ plaqsOf N c, dT B u ^ 2 := by
  rw [plaq_norm hN hd hge, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun u _ => ?_)
  have e : dT (fun l => A l - B l) u = dT A u - dT B u := by unfold dT; ring
  rw [e]; nlinarith [sq_nonneg (dT A u + dT B u)]

end
end Cube
end UVLean
