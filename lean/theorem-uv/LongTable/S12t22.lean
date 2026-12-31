/- Reply 29, `Num_sat`, part 19 (layer B, 5): arithmetic helpers for `Num_sat_ev`.  No `sorry`. -/
import LongTable.S12t21

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk UVLean.Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

theorem hE_aux {a Wh r : ℝ} {n : ℕ} (ha : 0 < a) (hW : 0 < Wh) (hr : (n : ℝ) * Wh * Real.log (1 / a) + 5 ≤ r) :
    Real.exp (-(r - 3) / Wh) * (1 / a) ^ n ≤ 1 := by
  have h1 : (n : ℝ) * Real.log (1 / a) ≤ (r - 3) / Wh := by
    rw [le_div_iff₀ hW]; nlinarith
  have h2 : Real.exp (-(r - 3) / Wh) ≤ Real.exp (-((n : ℝ) * Real.log (1 / a))) := by
    apply Real.exp_le_exp.mpr
    have : -(r - 3) / Wh = -((r - 3) / Wh) := by ring
    rw [this]; linarith
  have h3 : (1 / a) ^ n = Real.exp ((n : ℝ) * Real.log (1 / a)) := by
    rw [← Real.exp_log (show (0:ℝ) < 1 / a by positivity), ← Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [h3]
  calc Real.exp (-(r - 3) / Wh) * Real.exp ((n : ℝ) * Real.log (1 / a))
      ≤ Real.exp (-((n : ℝ) * Real.log (1 / a))) * Real.exp ((n : ℝ) * Real.log (1 / a)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem gauss_aux {κ D Kc L p sC : ℝ} (hκ : 0 < κ) (hD : 0 < D) (hKc : 0 ≤ Kc) (hL : 0 ≤ L)
    (hp : 8 * Real.sqrt (κ * D * Kc * L) ≤ p) (hsC : sC = p / (4 * Real.sqrt D)) :
    Kc * L ≤ sC ^ 2 / (4 * κ) := by
  have hx : 0 ≤ κ * D * Kc * L := by positivity
  have h1 : 64 * (κ * D * Kc * L) ≤ p ^ 2 := by
    have h8 : 0 ≤ 8 * Real.sqrt (κ * D * Kc * L) := by positivity
    have := pow_le_pow_left₀ h8 hp 2
    have e : (8 * Real.sqrt (κ * D * Kc * L)) ^ 2 = 64 * (κ * D * Kc * L) := by
      rw [mul_pow, Real.sq_sqrt hx]; norm_num
    linarith
  have hsC2 : sC ^ 2 = p ^ 2 / (16 * D) := by
    rw [hsC, div_pow, mul_pow, Real.sq_sqrt hD.le]; norm_num
  rw [hsC2, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

theorem log2N_ge3 {N : ℝ} (hN : (2 : ℝ) ^ 256 ≤ N) : 3 ≤ Real.log (2 * N) := by
  have h1 : Real.log ((2 : ℝ) ^ 256) ≤ Real.log (2 * N) :=
    Real.log_le_log (by positivity) (by nlinarith [show (0:ℝ) < 2 ^ 256 by positivity])
  rw [Real.log_pow] at h1
  have := Real.log_two_gt_d9
  push_cast at h1
  linarith

theorem Whf_ge3 {N κ c : ℝ} (hN : (2 : ℝ) ^ 256 ≤ N) (hκ : 1 ≤ κ) (hc : 1 ≤ c) : 3 ≤ c * (κ ^ 2 * Real.log (2 * N)) := by
  have h3 := log2N_ge3 hN
  have hk2 : 1 ≤ κ ^ 2 := by nlinarith
  have : 3 ≤ κ ^ 2 * Real.log (2 * N) := by nlinarith
  nlinarith

end NumSat
end UVLean
