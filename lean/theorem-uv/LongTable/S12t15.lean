/- Reply 29, `Num_sat`, part 12: the real arithmetic of the final bound `epsFA + 2 thetaA ≤ a^(K0+1)`.  No `sorry`. -/
import LongTable.S12t14

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

theorem one_div_pow_le {b : ℝ} (hb : 1 ≤ b) {n j : ℕ} (hj : n ≤ j) : 1 / b ^ j ≤ 1 / b ^ n := by
  have hb0 : 0 < b := by linarith
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hb hj)

theorem final_arith {b S η0t ηlt kt eps ebar θ : ℝ} {K0 : ℕ} (hb : (2:ℝ) ^ 256 ≤ b)
    (hS0 : 0 ≤ S) (hS : S ≤ 1 / b ^ (K0 + 101))
    (hη0 : 0 ≤ η0t) (hη : η0t ≤ 1 / b ^ (K0 + 101))
    (hηl0 : 0 ≤ ηlt) (hηl : ηlt ≤ 1 / b ^ (K0 + 101))
    (hk0 : 0 ≤ kt) (hk : kt ≤ 1 / b ^ (K0 + 90))
    (heps : eps = S * (1 + b ^ 6) + 2 * η0t + kt) (hebar : ebar = S * (1 + b ^ 6) + 2 * ηlt)
    (hθ : θ ≤ 8 * ebar + 8 * (b ^ 5 / b ^ (K0 + 105))) :
    eps + 2 * θ ≤ 1 / b ^ (K0 + 1) ∧ 0 ≤ ebar ∧ ebar ≤ 1 / 4 ∧ θ ≤ 1 / 2 := by
  have hb1 : (1:ℝ) ≤ b := le_trans (by norm_num) hb
  have hb0 : 0 < b := by linarith
  set u : ℝ := 1 / b ^ (K0 + 90) with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  have f1 : 1 / b ^ (K0 + 101) ≤ u := one_div_pow_le hb1 (by omega)
  have f2 : b ^ 6 * (1 / b ^ (K0 + 101)) ≤ u := by
    have : b ^ 6 * (1 / b ^ (K0 + 101)) = 1 / b ^ (K0 + 95) := by
      rw [show K0 + 101 = (K0 + 95) + 6 by ring, pow_add]; field_simp
    rw [this]; exact one_div_pow_le hb1 (by omega)
  have f3 : b ^ 5 / b ^ (K0 + 105) ≤ u := by
    have : b ^ 5 / b ^ (K0 + 105) = 1 / b ^ (K0 + 100) := by
      rw [show K0 + 105 = (K0 + 100) + 5 by ring, pow_add]; field_simp
    rw [this]; exact one_div_pow_le hb1 (by omega)
  have hSb : S * (1 + b ^ 6) ≤ 2 * u := by
    have : S * b ^ 6 ≤ u := by
      calc S * b ^ 6 ≤ (1 / b ^ (K0 + 101)) * b ^ 6 := mul_le_mul_of_nonneg_right hS (by positivity)
        _ ≤ u := by linarith [f2]
    nlinarith
  have hSb0 : 0 ≤ S * (1 + b ^ 6) := by positivity
  have hE : ebar ≤ 4 * u := by rw [hebar]; linarith
  have hE0 : 0 ≤ ebar := by rw [hebar]; have := hηl0; positivity
  have hEp : eps ≤ 5 * u := by rw [heps]; linarith
  have hTh : θ ≤ 40 * u := by linarith
  have hfin : eps + 2 * θ ≤ 85 * u := by linarith
  have hb89 : (85:ℝ) ≤ b ^ 89 := by
    calc (85:ℝ) ≤ 2 ^ 256 := by norm_num
      _ ≤ b := hb
      _ = b ^ 1 := (pow_one _).symm
      _ ≤ b ^ 89 := pow_le_pow_right₀ hb1 (by norm_num)
  have hrel : 1 / b ^ (K0 + 1) = b ^ 89 * u := by
    have e : b ^ (K0 + 90) = b ^ (K0 + 1) * b ^ 89 := by rw [← pow_add]
    rw [hu, e]; field_simp
  have hu1 : u ≤ 1 / 100 := by
    rw [hu]
    calc 1 / b ^ (K0 + 90) ≤ 1 / b ^ 1 := one_div_pow_le hb1 (by omega)
      _ ≤ 1 / 100 := by
        rw [pow_one, div_le_div_iff₀ hb0 (by norm_num)]; linarith [show (100:ℝ) ≤ 2 ^ 256 by norm_num]
  refine ⟨?_, hE0, by linarith, by linarith⟩
  · rw [hrel]; nlinarith

end NumSat
end UVLean
