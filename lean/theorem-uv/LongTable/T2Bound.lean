/- Theorem 8a: the bound of the error term `C ζ_k cells_k`. -/
import LongTable.FinalNum
import LongTable.Slack8a

open Set Filter Topology

namespace UVLean
namespace Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem T2_bound {a t : ℝ} (ha : 0 < a) (ha1 : a < 1) (ht : 0 < t) (Km : ℕ)
    (htK : t * ((Km : ℝ) + 6) ≤ (nn : ℝ) / 2) {R p Pc P1 ζ1 N1v Cc W c : ℝ} {n : ℕ} (hn : n ≤ Km)
    (hR0 : 0 ≤ R) (hR : R ≤ a ^ (-t)) (hp0 : 0 ≤ p) (hp : p ≤ a ^ (-t)) (hPc : |Pc| ≤ a ^ (-t))
    (hP1 : |P1| ≤ a ^ (-t)) (hN1a : a ^ (-(n1 : ℝ)) ≤ N1v) (hN1b : N1v ≤ 2 * a ^ (-(n1 : ℝ)))
    (hζ0 : 0 ≤ ζ1) (hζ : ζ1 ≤ |P1| / N1v + 4 * N1v ^ 702 * Real.sqrt a)
    (hCc0 : 0 ≤ Cc) (hCc : Cc ≤ W * (2 * c * a ^ (-((eps : ℝ) + nn))) ^ 3) (hW : 0 ≤ W) (hc : 0 < c) :
    ((9 / 2) * (2 * R + 1) ^ 3 * p ^ 2 + 1) * (|Pc| ^ n * ζ1) * Cc ≤
      (123 * (1 + 2 ^ 704) * (W * (2 * c) ^ 3)) * a ^ ((n1 : ℝ) / 2) := by
  have hnn : (0 : ℝ) < nn := by norm_num [nn, eps, n1]
  have hε : (0 : ℝ) < eps := by norm_num [eps, n1]
  have hn1 : (0 : ℝ) < n1 := by norm_num [n1]
  have hK0 : (0 : ℝ) ≤ Km := Nat.cast_nonneg _
  -- basic: 1 ≤ a^(-s) for s ≥ 0
  have one_le : ∀ s : ℝ, 0 ≤ s → 1 ≤ a ^ (-s) := fun s hs => by
    calc (1 : ℝ) = a ^ (0 : ℝ) := (Real.rpow_zero a).symm
      _ ≤ a ^ (-s) := Real.rpow_le_rpow_of_exponent_ge ha ha1.le (by linarith)
  have hat : 1 ≤ a ^ (-t) := one_le t ht.le
  have hpow : ∀ (s : ℝ) (m : ℕ), (a ^ (-s)) ^ m = a ^ (-s * m) := fun s m => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  -- C ≤ 123 a^(-5t)
  have hC : (9 / 2) * (2 * R + 1) ^ 3 * p ^ 2 + 1 ≤ 123 * a ^ (-(5 * t)) := by
    have h5 : a ^ (-(5 * t)) = (a ^ (-t)) ^ 5 := by rw [hpow]; congr 1; push_cast; ring
    have h2R : 2 * R + 1 ≤ 3 * a ^ (-t) := by linarith
    have h3 : (2 * R + 1) ^ 3 ≤ 27 * (a ^ (-t)) ^ 3 := by
      calc (2 * R + 1) ^ 3 ≤ (3 * a ^ (-t)) ^ 3 := pow_le_pow_left₀ (by positivity) h2R 3
        _ = 27 * (a ^ (-t)) ^ 3 := by ring
    have h4 : p ^ 2 ≤ (a ^ (-t)) ^ 2 := pow_le_pow_left₀ hp0 hp 2
    have h6 : (2 * R + 1) ^ 3 * p ^ 2 ≤ 27 * (a ^ (-t)) ^ 3 * (a ^ (-t)) ^ 2 :=
      mul_le_mul h3 h4 (by positivity) (by positivity)
    have h7 : 1 ≤ (a ^ (-t)) ^ 5 := one_le_pow₀ hat
    rw [h5]
    have : (a ^ (-t)) ^ 3 * (a ^ (-t)) ^ 2 = (a ^ (-t)) ^ 5 := by ring
    nlinarith
  -- ζ1 ≤ (1 + 2^704) a^(n1 - t)
  have hζb : ζ1 ≤ (1 + 2 ^ 704) * a ^ ((n1 : ℝ) - t) := by
    have hNpos : 0 < N1v := lt_of_lt_of_le (Real.rpow_pos_of_pos ha _) hN1a
    have e1 : |P1| / N1v ≤ a ^ ((n1 : ℝ) - t) := by
      rw [div_le_iff₀ hNpos]
      calc |P1| ≤ a ^ (-t) := hP1
        _ = a ^ ((n1 : ℝ) - t) * a ^ (-(n1 : ℝ)) := by rw [← Real.rpow_add ha]; congr 1; ring
        _ ≤ a ^ ((n1 : ℝ) - t) * N1v := mul_le_mul_of_nonneg_left hN1a (Real.rpow_nonneg ha.le _)
    have e2 : 4 * N1v ^ 702 * Real.sqrt a ≤ 2 ^ 704 * a ^ ((n1 : ℝ) - t) := by
      have h1 : N1v ^ 702 ≤ (2 * a ^ (-(n1 : ℝ))) ^ 702 := pow_le_pow_left₀ hNpos.le hN1b _
      have h2 : (2 * a ^ (-(n1 : ℝ))) ^ 702 * Real.sqrt a = 2 ^ 702 * a ^ (1 / 2 - 702 * (n1 : ℝ)) := by
        rw [mul_pow, rpow_nat_mul ha, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add ha]
        congr 2; push_cast; ring
      have h3 : a ^ (1 / 2 - 702 * (n1 : ℝ)) ≤ a ^ ((n1 : ℝ) - t) := by
        apply Real.rpow_le_rpow_of_exponent_ge ha ha1.le
        have : (n1 : ℝ) = 1 / 20000 := by norm_num [n1]
        have : t ≤ (nn : ℝ) / 2 := by nlinarith
        have : (nn : ℝ) ≤ 1 / 1000 := by norm_num [nn, eps, n1]
        rw [show (n1 : ℝ) = 1 / 20000 by norm_num [n1]]; nlinarith
      calc 4 * N1v ^ 702 * Real.sqrt a ≤ 4 * (2 * a ^ (-(n1 : ℝ))) ^ 702 * Real.sqrt a := by
            have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 by norm_num)
            exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        _ = 4 * ((2 * a ^ (-(n1 : ℝ))) ^ 702 * Real.sqrt a) := by ring
        _ = 4 * (2 ^ 702 * a ^ (1 / 2 - 702 * (n1 : ℝ))) := by rw [h2]
        _ ≤ 4 * (2 ^ 702 * a ^ ((n1 : ℝ) - t)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 ^ 704 * a ^ ((n1 : ℝ) - t) := by
            have : (2 : ℝ) ^ 704 = 4 * 2 ^ 702 := by
              rw [show (704 : ℕ) = 2 + 702 from rfl, pow_add]; norm_num
            rw [this]; ring
    have := add_le_add e1 e2
    refine hζ.trans (le_trans this (le_of_eq ?_)); ring
  -- |Pc|^n ≤ a^(-t Km)
  have hPn : |Pc| ^ n ≤ a ^ (-(t * Km)) := by
    calc |Pc| ^ n ≤ (a ^ (-t)) ^ n := pow_le_pow_left₀ (abs_nonneg _) hPc n
      _ = a ^ (-t * n) := hpow t n
      _ ≤ a ^ (-(t * Km)) := by
        apply Real.rpow_le_rpow_of_exponent_ge ha ha1.le
        have : (n : ℝ) ≤ Km := by exact_mod_cast hn
        nlinarith
  -- assemble
  have hB : a ^ (-((eps : ℝ) + nn)) * 1 = a ^ (-((eps : ℝ) + nn)) := mul_one _
  have hCc' : Cc ≤ W * (2 * c) ^ 3 * (a ^ (-((eps : ℝ) + nn))) ^ 3 := by
    refine hCc.trans (le_of_eq ?_); ring
  have hC3 : (a ^ (-((eps : ℝ) + nn))) ^ 3 = a ^ (-(3 * ((eps : ℝ) + nn))) := by
    rw [hpow]; congr 1; push_cast; ring
  rw [hC3] at hCc'
  set Q : ℝ := 123 * a ^ (-(5 * t))
  set Z : ℝ := |Pc| ^ n * ζ1
  have hZ : Z ≤ a ^ (-(t * Km)) * ((1 + 2 ^ 704) * a ^ ((n1 : ℝ) - t)) :=
    mul_le_mul hPn hζb hζ0 (Real.rpow_nonneg ha.le _)
  have hZ0 : 0 ≤ Z := by positivity
  have hstep1 : ((9 / 2) * (2 * R + 1) ^ 3 * p ^ 2 + 1) * Z ≤ Q * (a ^ (-(t * Km)) * ((1 + 2 ^ 704) * a ^ ((n1 : ℝ) - t))) :=
    mul_le_mul hC hZ hZ0 (by positivity)
  have hstep2 := mul_le_mul hstep1 hCc' hCc0 (by positivity)
  refine hstep2.trans ?_
  -- combine exponents
  have hexp : 123 * a ^ (-(5 * t)) * (a ^ (-(t * Km)) * ((1 + 2 ^ 704) * a ^ ((n1 : ℝ) - t))) *
      (W * (2 * c) ^ 3 * a ^ (-(3 * ((eps : ℝ) + nn)))) =
      (123 * (1 + 2 ^ 704) * (W * (2 * c) ^ 3)) *
        a ^ (-(5 * t) + (-(t * Km)) + ((n1 : ℝ) - t) + (-(3 * ((eps : ℝ) + nn)))) := by
    rw [Real.rpow_add ha, Real.rpow_add ha, Real.rpow_add ha]; ring
  rw [hexp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_ge ha ha1.le
  have hJ := J1_H
  have hJ' : 3 * (eps : ℝ) + 4 * nn < n1 / 2 := by exact_mod_cast hJ
  nlinarith

end Params
end UVLean
