/- Reply 29, `Num_sat`, part 13: `k0` term, the Gaussian tail from `sC`, `hxN`, `hsC`.  No `sorry`. -/
import LongTable.S12t15

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

theorem k0_term {a θ' A Bs : ℝ} {k0 K0 : ℕ} (ha0 : 0 < a) (ha1 : a < 1)
    (hk : 2 * ((K0 : ℝ) + 100) ≤ θ' * ((k0 : ℝ) + 1)) (hB0 : 0 ≤ Bs) (hB : Bs ≤ a ^ θ')
    (hA0 : 0 ≤ A) (hA : A ≤ a⁻¹ ^ 5) : A * Bs ^ (k0 + 1) ≤ a ^ (K0 + 90) := by
  have h1 : Bs ^ (k0 + 1) ≤ (a ^ θ') ^ (k0 + 1) := pow_le_pow_left₀ hB0 hB _
  have h2 : (a ^ θ') ^ (k0 + 1) = a ^ (θ' * ((k0 : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; push_cast; ring_nf
  have h3 : a ^ (θ' * ((k0 : ℝ) + 1)) ≤ a ^ (2 * ((K0 : ℝ) + 100)) :=
    Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le hk
  have h4 : a ^ (2 * ((K0 : ℝ) + 100)) = a ^ (2 * K0 + 200) := by
    rw [← Real.rpow_natCast]; push_cast; ring_nf
  have h5 : A * Bs ^ (k0 + 1) ≤ a⁻¹ ^ 5 * a ^ (2 * K0 + 200) := by
    apply mul_le_mul hA (h1.trans (h2.le.trans (h3.trans h4.le))) (by positivity) (by positivity)
  have h6 : a⁻¹ ^ 5 * a ^ (2 * K0 + 200) = a ^ (2 * K0 + 195) := by
    have : a ^ (2 * K0 + 200) = a ^ 5 * a ^ (2 * K0 + 195) := by rw [← pow_add]; ring_nf
    rw [this, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha0.ne', one_pow, one_mul]
  rw [h6] at h5
  exact h5.trans (pow_le_pow_of_le_one ha0.le ha1.le (by omega))

theorem gauss_tail {b κ sC : ℝ} (K0 : ℕ) (hb : 1 < b) (hκ : 0 < κ)
    (h : ((K0 : ℝ) + 105) * Real.log b ≤ sC ^ 2 / (4 * κ)) :
    Real.exp (-(sC ^ 2) / (4 * κ)) ≤ 1 / b ^ (K0 + 105) := by
  have hb0 : 0 < b := by linarith
  have e : -(sC ^ 2) / (4 * κ) = -(sC ^ 2 / (4 * κ)) := by ring
  rw [e]
  calc Real.exp (-(sC ^ 2 / (4 * κ))) ≤ Real.exp (-(((K0 : ℝ) + 105) * Real.log b)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / b ^ (K0 + 105) := by
      have h1 : Real.exp (((K0 : ℝ) + 105) * Real.log b) = b ^ (K0 + 105) := by
        have hc : ((K0 : ℝ) + 105) = ((K0 + 105 : ℕ) : ℝ) := by push_cast; ring
        rw [hc, Real.exp_nat_mul, Real.exp_log hb0]
      rw [Real.exp_neg, h1, one_div]

theorem fld_hxN {N : ℕ} {ρ pp sq p P : ℝ} (hN : (2:ℝ) ^ 256 ≤ N) (hρ : 0 < ρ) (hP : P = pp * sq)
    (hp0 : 0 ≤ p) (hpp : 0 ≤ P)
    (hsmall : ρ * (p / 2 + P) * 60 ≤ (N : ℝ) ^ 2) :
    2 * (8 * Real.pi * ρ * (N : ℝ) ^ 2) * (p / 2 + P) ≤ (N : ℝ) ^ 4 := by
  have hπ : Real.pi ≤ 16 / 5 := by have := Real.pi_lt_d2; linarith
  have hN0 : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have h0 : 0 ≤ ρ * (p / 2 + P) := by positivity
  have e : 2 * (8 * Real.pi * ρ * (N : ℝ) ^ 2) * (p / 2 + P) = 16 * Real.pi * (N : ℝ) ^ 2 * (ρ * (p / 2 + P)) := by ring
  rw [e]
  have h1 : 16 * Real.pi ≤ 16 * (16 / 5) := by linarith
  have h2 : ρ * (p / 2 + P) ≤ (N : ℝ) ^ 2 / 60 := by linarith
  calc 16 * Real.pi * (N : ℝ) ^ 2 * (ρ * (p / 2 + P)) ≤ (16 * (16 / 5)) * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 / 60) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 h0 (by positivity)
    _ ≤ (N : ℝ) ^ 4 := by
        have : (0:ℝ) ≤ (N : ℝ) ^ 4 := by positivity
        nlinarith

theorem fld_hsC {dm : ℕ} {p sC : ℝ} (hsC : sC = p / (4 * Real.sqrt ((dm : ℝ) + 1))) :
    (dm : ℝ) * sC ^ 2 ≤ (p / 4) ^ 2 := by
  have h0 : (0:ℝ) < (dm : ℝ) + 1 := by positivity
  have hs : Real.sqrt ((dm : ℝ) + 1) ^ 2 = (dm : ℝ) + 1 := Real.sq_sqrt h0.le
  have hs0 : 0 < Real.sqrt ((dm : ℝ) + 1) := Real.sqrt_pos.mpr h0
  rw [hsC, div_pow, mul_pow, hs]
  have : (dm : ℝ) * (p ^ 2 / (4 ^ 2 * ((dm : ℝ) + 1))) ≤ p ^ 2 / 4 ^ 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg p, Nat.cast_nonneg (α := ℝ) dm]
  calc _ ≤ p ^ 2 / 4 ^ 2 := this
    _ = (p / 4) ^ 2 := by rw [div_pow]

end NumSat
end UVLean
