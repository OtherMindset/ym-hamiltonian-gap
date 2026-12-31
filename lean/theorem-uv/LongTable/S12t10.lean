/- Reply 29, `Num_sat`, part 7: the lemmas about `exp(-T/8)` with `T = b^6` (fields `hη`, `hη'` and the tails of `hebar`).  No `sorry`. -/
import LongTable.S12t8

open scoped Classical

namespace UVLean
namespace NumSat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

theorem poly_aux {b : ℝ} (hb : 100 ≤ b) : b ^ 5 / 2 + 2 * b ^ 4 + 5 ≤ b ^ 6 / 16 := by
  have hb0 : 0 < b := by linarith
  have h4 : (1:ℝ) ≤ b ^ 4 := one_le_pow₀ (by linarith)
  have e5 : b ^ 5 = b * b ^ 4 := by ring
  have e6 : b ^ 6 = b * b * b ^ 4 := by ring
  rw [e5, e6]
  nlinarith [mul_le_mul_of_nonneg_right hb (by linarith : (0:ℝ) ≤ b ^ 4), mul_le_mul_of_nonneg_right hb (mul_nonneg hb0.le (by positivity) : (0:ℝ) ≤ b * b ^ 4)]

theorem sqrt2_pow_le (A : ℕ) : (Real.sqrt 2) ^ A ≤ Real.exp ((A : ℝ) / 2) := by
  have h1 : Real.sqrt 2 ≤ Real.exp (1 / 2) := by
    have : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : (3:ℝ) / 2 ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    linarith
  calc (Real.sqrt 2) ^ A ≤ (Real.exp (1 / 2)) ^ A := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 A
    _ = Real.exp ((A : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem eta_bound {A : ℕ} {Y c b : ℝ} (hb : 100 ≤ b) (hA : (A : ℝ) ≤ b ^ 5) (hY : Y ≤ b ^ 4) (hc : c ≤ 2) (hc0 : 0 ≤ c) (hY0 : 0 ≤ Y) :
    (Real.sqrt 2) ^ A * Real.exp (2 * (Y + c) + 1 - b ^ 6 / 8) ≤ Real.exp (-(b ^ 6 / 16)) := by
  calc (Real.sqrt 2) ^ A * Real.exp (2 * (Y + c) + 1 - b ^ 6 / 8) ≤ Real.exp ((A : ℝ) / 2) * Real.exp (2 * (Y + c) + 1 - b ^ 6 / 8) :=
        mul_le_mul_of_nonneg_right (sqrt2_pow_le A) (Real.exp_pos _).le
    _ = Real.exp ((A : ℝ) / 2 + (2 * (Y + c) + 1 - b ^ 6 / 8)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(b ^ 6 / 16)) := by
      apply Real.exp_le_exp.mpr
      have := poly_aux hb
      nlinarith

theorem exp_tail (n : ℕ) {b : ℝ} (hb : (16 * n + 100 : ℝ) ≤ b) : Real.exp (-(b ^ 6 / 16)) ≤ 1 / b ^ n := by
  have hb0 : 0 < b := by have : (0:ℝ) ≤ 16 * n := by positivity
                         linarith
  have hx : b ^ n ≤ Real.exp (b ^ 6 / 16) := by
    have h1 : b ^ 6 / 16 ≥ n * Real.log b := by
      have hl : Real.log b ≤ b - 1 := Real.log_le_sub_one_of_pos hb0
      have : (n : ℝ) * Real.log b ≤ n * b := by
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      have hn : (n : ℝ) ≤ b / 16 := by linarith
      have h2 : (n : ℝ) * b ≤ b / 16 * b := mul_le_mul_of_nonneg_right hn hb0.le
      have h3 : b / 16 * b ≤ b ^ 6 / 16 := by
        have : b ≤ b ^ 5 := by
          calc b = b ^ 1 := (pow_one _).symm
            _ ≤ b ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith
      linarith
    calc b ^ n = Real.exp (n * Real.log b) := by rw [Real.exp_nat_mul, Real.exp_log hb0]
      _ ≤ Real.exp (b ^ 6 / 16) := Real.exp_le_exp.mpr h1
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hx

end NumSat
end UVLean
