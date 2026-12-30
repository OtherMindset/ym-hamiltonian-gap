/- Reply 22, job E (part 10): the first-order bound for `λ_c(S)` — elementary estimates.  No `sorry`. -/
import LongTable.S9e9

open Finset MeasureTheory ProbabilityTheory

namespace UVLean
namespace Cluster
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem exp_sub_one_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x - 1 ≤ 3 * x := by
  have h2 : Real.exp x ≤ 3 := by
    calc Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.2 h1
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have h3 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h4 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h5 : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos x).le
      _ = 1 := by rw [mul_comm]; exact h4
  nlinarith

theorem abs_log_sub_le_of_ge {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / a := by
  have key : ∀ x y : ℝ, a ≤ x → x ≤ y → |Real.log x - Real.log y| ≤ |x - y| / a := by
    intro x y hx hxy
    have hx0 : 0 < x := lt_of_lt_of_le ha hx
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    have h1 : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    have h2 : Real.log y - Real.log x = Real.log (y / x) := by rw [Real.log_div hy0.ne' hx0.ne']
    have h3 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    have h4 : y / x - 1 = (y - x) / x := by field_simp
    have h5 : (y - x) / x ≤ (y - x) / a := div_le_div_of_nonneg_left (by linarith) ha hx
    rw [neg_sub, neg_sub]
    linarith
  rcases le_total x y with h | h
  · exact key x y hx h
  · rw [abs_sub_comm (Real.log x), abs_sub_comm x]; exact key y x hy h

theorem exp_le_ten_ninths {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) : Real.exp δ ≤ 10 / 9 := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; norm_num
  · have := Real.exp_bound_div_one_sub_of_interval' h (by linarith : δ < 1)
    have h4 : 1 / (1 - δ) ≤ 10 / 9 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith

end Cluster
end UVLean
