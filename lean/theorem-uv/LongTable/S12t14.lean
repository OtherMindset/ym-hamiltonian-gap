/- Reply 29, `Num_sat`, part 11: elementary exponential bounds and the bound for `thetaA`.  No `sorry`. -/
import LongTable.S12t13

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

theorem exp_le_one_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.exp_bound_div_one_sub_of_interval h0 (by linarith)
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem theta_le {N r A4 : ℕ} {κ g η₀ e sC b : ℝ} (m : ℕ) (hb : 1 ≤ b) (he0 : 0 ≤ e) (he : e ≤ 1 / 4)
    (hA : (A4 : ℝ) ≤ b ^ 5) (hg0 : 0 ≤ g + η₀)
    (hZ : 3 * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2 ≤ 1 / 4)
    (hQ1 : 1 ≤ (((4 * r + 9) ^ 3 : ℕ) : ℝ))
    (hs : Real.exp (-(sC ^ 2) / (4 * κ)) ≤ 1 / b ^ m) :
    thetaA N r κ g η₀ e sC A4 ≤ 8 * e + 8 * (b ^ 5 / b ^ m) := by
  unfold thetaA
  set Q : ℝ := (((4 * r + 9) ^ 3 : ℕ) : ℝ) with hQ
  set Zb : ℝ := (N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀)) with hZb
  have hZb0 : 0 ≤ Zb := by rw [hZb]; positivity
  have hb0 : 0 < b := by linarith
  have hE1 : Real.exp (2 * e) - 1 ≤ 4 * e := by
    have := exp_le_one_add (x := 2 * e) (by linarith) (by linarith); linarith
  have hE2 : Real.exp (2 * e) ≤ 2 := by
    have := exp_le_one_add (x := 2 * e) (by linarith) (by linarith); linarith
  have hQZ : 2 * (Q * Zb) ≤ 1 / 6 := by
    have h1 : Q * Zb ≤ Q ^ 2 * Zb := by
      have : Q ≤ Q ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hZb0
    nlinarith
  have hEX : Real.exp (2 * (Q * Zb)) ≤ 2 := by
    have := exp_le_one_add (x := 2 * (Q * Zb)) (by positivity) (by linarith); linarith
  have hEs0 : 0 ≤ Real.exp (-(sC ^ 2) / (4 * κ)) := (Real.exp_pos _).le
  have hmid : (A4 : ℝ) * Real.exp (2 * (Q * Zb)) * (2 * Real.exp (-(sC ^ 2) / (4 * κ))) ≤ 4 * (b ^ 5 / b ^ m) := by
    have hA0 : (0:ℝ) ≤ A4 := Nat.cast_nonneg _
    calc (A4 : ℝ) * Real.exp (2 * (Q * Zb)) * (2 * Real.exp (-(sC ^ 2) / (4 * κ)))
        ≤ b ^ 5 * 2 * (2 * (1 / b ^ m)) := by
          apply mul_le_mul (mul_le_mul hA hEX (Real.exp_pos _).le (by positivity)) (by linarith) (by positivity) (by positivity)
      _ = 4 * (b ^ 5 / b ^ m) := by ring
  have hX0 : 0 ≤ (A4 : ℝ) * Real.exp (2 * (Q * Zb)) * (2 * Real.exp (-(sC ^ 2) / (4 * κ))) := by positivity
  calc _ ≤ 4 * e + (4 * (b ^ 5 / b ^ m)) * 2 := by
        apply add_le_add hE1
        exact mul_le_mul hmid hE2 (Real.exp_pos _).le (by positivity)
    _ = 4 * e + 8 * (b ^ 5 / b ^ m) := by ring
    _ ≤ 8 * e + 8 * (b ^ 5 / b ^ m) := by linarith

end NumSat
end UVLean
