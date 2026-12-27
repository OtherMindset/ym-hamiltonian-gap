/- Section 7, job E (part 7): the symbol inequality for `k ∈ [-π,π]³`.  No `sorry`. -/
import LongTable.S7e6

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

theorem re_split (A : Fin 3 → Fin 3 → ℂ) (x y : V3) :
    (bil A x x).re - ‖bil A x y‖ - ‖bil A y x‖ - ‖bil A y y‖ ≤ (bil A (x + y) (x + y)).re := by
  rw [bil_add_self]
  simp only [Complex.add_re]
  have h1 := neg_abs_le (bil A x y).re
  have h2 := neg_abs_le (bil A y x).re
  have h3 := neg_abs_le (bil A y y).re
  have := Complex.abs_re_le_norm (bil A x y)
  have := Complex.abs_re_le_norm (bil A y x)
  have := Complex.abs_re_le_norm (bil A y y)
  linarith

/-- the low-frequency inequality at a point `k'` where `δ·v` is small -/
theorem low_ineq (A : Fin 3 → Fin 3 → ℂ) (K1 K' t : ℝ) (h1 : 1 ≤ K1) (h2 : 1 ≤ K')
    (ht : 12 * K1 * K' * t = 1) (δ : V3) (hδ : (98 / 100) * t ^ 2 ≤ nsq δ)
    (hT : ∀ w, dotv δ w = 0 → nsq w / K1 ≤ (bil A w w).re)
    (hB : ∀ x y, ‖bil A x y‖ ≤ K' * Real.sqrt (nsq x) * Real.sqrt (nsq y)) (v : V3)
    (hdot : ‖dotv δ v‖ ≤ (52 / 100) * t ^ 2 * Real.sqrt (nsq v)) :
    (9 / 10) * (nsq v / K1) ≤ (bil A v v).re := by
  have hK : 0 < K1 := by linarith
  have hK'0 : 0 < K' := by linarith
  have ht0 : 0 < t := by
    by_contra hc
    have : t ≤ 0 := not_lt.1 hc
    nlinarith [mul_pos hK hK'0]
  have htle : t ≤ 1 / 12 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have hs : 0 < nsq δ := lt_of_lt_of_le (by positivity) hδ
  set x := v - vL δ v with hx
  set y := vL δ v with hy
  have hv : v = x + y := by rw [hx]; abel
  have hxy : dotv δ x = 0 := by rw [hx, dotv_sub, dotv_vL δ v hs]; ring
  have hsplit := nsq_split δ v hs
  rw [← hx, ← hy] at hsplit
  set N := nsq v with hN
  have hN0 : 0 ≤ N := nsq_nonneg v
  set a := Real.sqrt (nsq x) with ha
  set b := Real.sqrt (nsq y) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg _)
  have hb2 : b ^ 2 = nsq y := Real.sq_sqrt (nsq_nonneg _)
  have hxx := hT x hxy
  have e1 := hB x y
  have e2 := hB y x
  have e3 := hB y y
  have hre := re_split A x y
  rw [← hv] at hre
  -- b² bound
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0
  have hbN : b ^ 2 * nsq δ = ‖dotv δ v‖ ^ 2 := by
    rw [hb2, hy, nsq_vL δ v hs]; field_simp
  have hd2 : ‖dotv δ v‖ ^ 2 ≤ (52 / 100) ^ 2 * t ^ 4 * N := by
    have := pow_le_pow_left₀ (norm_nonneg _) hdot 2
    calc _ ≤ _ := this
      _ = (52 / 100) ^ 2 * t ^ 4 * Real.sqrt N ^ 2 := by ring
      _ = _ := by rw [hsq]
  have hb2N : b ^ 2 ≤ (2809 / 10000) * t ^ 2 * N := by
    have h3 : b ^ 2 * ((98 / 100) * t ^ 2) ≤ (52 / 100) ^ 2 * t ^ 4 * N := by
      calc _ ≤ b ^ 2 * nsq δ := mul_le_mul_of_nonneg_left hδ (sq_nonneg b)
        _ = _ := hbN
        _ ≤ _ := hd2
    have h4 : (b ^ 2) * ((98 / 100) * t ^ 2) ≤ ((2809 / 10000) * t ^ 2 * N) * ((98 / 100) * t ^ 2) := by
      nlinarith [mul_nonneg (pow_nonneg ht0.le 4) hN0]
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hNab : N = a ^ 2 + b ^ 2 := by rw [hsplit, ha2, hb2]
  have habN : a * b ≤ (53 / 100) * t * N := by
    have ha2N : a ^ 2 ≤ N := by nlinarith [sq_nonneg b]
    have : (a * b) ^ 2 ≤ ((53 / 100) * t * N) ^ 2 := by
      calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
        _ ≤ N * ((2809 / 10000) * t ^ 2 * N) :=
          mul_le_mul ha2N hb2N (sq_nonneg b) hN0
        _ = _ := by ring
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  -- assemble
  have hKt : K' * t = 1 / (12 * K1) := by
    rw [eq_div_iff (by positivity)]; linarith [ht]
  set u := K1⁻¹ with hu
  have hku : K1 * u = 1 := mul_inv_cancel₀ hK.ne'
  have hu0 : 0 < u := inv_pos.2 hK
  have hKt' : K' * t = u / 12 := by rw [hKt, hu]; field_simp
  have e1' : ‖bil A x y‖ ≤ K' * (a * b) := by
    have := hB x y; rw [mul_assoc] at this; exact this
  have e2' : ‖bil A y x‖ ≤ K' * (a * b) := by
    calc _ ≤ K' * b * a := hB y x
      _ = K' * (a * b) := by ring
  have e3' : ‖bil A y y‖ ≤ K' * b ^ 2 := by
    calc _ ≤ K' * b * b := hB y y
      _ = K' * b ^ 2 := by ring
  have hxx' : a ^ 2 * u ≤ (bil A x x).re := by
    rw [ha2]; simpa [div_eq_mul_inv, hu] using hxx
  have hK'ab : K' * (a * b) ≤ (53 / 100) * (u / 12) * N := by
    calc K' * (a * b) ≤ K' * ((53 / 100) * t * N) := mul_le_mul_of_nonneg_left habN hK'0.le
      _ = (53 / 100) * (K' * t) * N := by ring
      _ = _ := by rw [hKt']
  have hK'b : K' * b ^ 2 ≤ (2809 / 10000) * (u / 12) * (1 / 12) * N := by
    calc K' * b ^ 2 ≤ K' * ((2809 / 10000) * t ^ 2 * N) := mul_le_mul_of_nonneg_left hb2N hK'0.le
      _ = (2809 / 10000) * (K' * t) * t * N := by ring
      _ ≤ (2809 / 10000) * (K' * t) * (1 / 12) * N := by
          have : 0 ≤ (2809 / 10000) * (K' * t) := by positivity
          have h5 := mul_le_mul_of_nonneg_left htle (mul_nonneg this hN0)
          linarith
      _ = _ := by rw [hKt']
  have hau : a ^ 2 * u ≥ N * u - (2809 / 10000) * (1 / 144) * N * u := by
    have : b ^ 2 ≤ (2809 / 10000) * (1 / 144) * N := by
      calc b ^ 2 ≤ (2809 / 10000) * t ^ 2 * N := hb2N
        _ ≤ (2809 / 10000) * (1 / 144) * N := by
          have h6 : t ^ 2 ≤ 1 / 144 := by
            have := pow_le_pow_left₀ ht0.le htle 2; linarith
          have h7 := mul_le_mul_of_nonneg_left h6 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2809 / 10000) hN0)
          linarith
    have e : a ^ 2 * u = N * u - b ^ 2 * u := by rw [hNab]; ring
    have h8 := mul_le_mul_of_nonneg_right this hu0.le
    linarith
  clear_value u a b N x y
  have : (9 / 10) * (N * u) ≤ (bil A v v).re := by
    linarith [hre, hxx', e1', e2', e3', hK'ab, hK'b, hau, mul_nonneg hN0 hu0.le]
  simpa [div_eq_mul_inv, hu] using this

end SymE
end Lat3
end UVLean
