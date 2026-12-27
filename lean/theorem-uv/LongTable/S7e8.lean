/- Section 7, job E (part 8): the symbol inequality on `[-π,π]³`.  No `sorry`. -/
import LongTable.S7e7

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

/-- `C' = 20 K₁ K'² / t₀²` with `t₀ = (12 K₁ K')⁻¹` -/
def Cp (K1 K' : ℝ) : ℝ := 2880 * K1 ^ 3 * K' ^ 4

theorem dl_sq_ge (θ : ℝ) (h : |θ| ≤ Real.pi) : (2 / 5) * θ ^ 2 ≤ ‖ex θ - 1‖ ^ 2 := by
  have h1 := ex_sub_one_ge θ h
  have hp := Real.pi_pos
  have hp2 : Real.pi < 3.15 := Real.pi_lt_d2
  have h2 : (2 / Real.pi * |θ|) ^ 2 ≤ ‖ex θ - 1‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (2 / Real.pi * |θ|) ^ 2 = 4 / Real.pi ^ 2 * θ ^ 2 := by
    rw [mul_pow, sq_abs, div_pow]; ring
  have h4 : (2 / 5 : ℝ) ≤ 4 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  nlinarith [sq_nonneg θ]

theorem symbol_ineq (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K1 K' : ℝ) (h1 : 1 ≤ K1) (h2 : 1 ≤ K')
    (hsymm : ∀ I J d, m₀ I J d = m₀ J I (-d))
    (hK : ∀ I, ∑ J, ∑ d ∈ Bx R, (1 + (n1 d : ℝ)) * |m₀ I J d| ≤ K')
    (hT0 : ∀ (k : Fin 3 → ℝ) (w : V3), 0 < nsq (dl k) → dotv (dl k) w = 0 →
      nsq w / K1 ≤ (bil (mhat m₀ R k) w w).re)
    (k : Fin 3 → ℝ) (hk : ∀ l, |k l| ≤ Real.pi) (v : V3) :
    nsq v / (2 * K1) ≤
      (bil (fun I J => mhat m₀ R k I J + rk1 (Cp K1 K') (dl k) I J) v v).re := by
  have hK0 : 0 < K1 := by linarith
  have hK'0 : 0 < K' := by linarith
  have hB : ∀ (k : Fin 3 → ℝ) (x y : V3),
      ‖bil (mhat m₀ R k) x y‖ ≤ K' * Real.sqrt (nsq x) * Real.sqrt (nsq y) :=
    fun k x y => mhat_bil m₀ R K' hsymm hK k x y
  set t0 : ℝ := (12 * K1 * K')⁻¹ with ht0def
  have ht0 : 12 * K1 * K' * t0 = 1 := mul_inv_cancel₀ (by positivity)
  have ht0pos : 0 < t0 := inv_pos.2 (by positivity)
  have ht0le : t0 ≤ 1 / 12 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  rw [bil_add, bil_rk1]
  simp only [Complex.add_re, Complex.ofReal_re]
  have hCp : 0 ≤ Cp K1 K' := by unfold Cp; positivity
  have hrk : 0 ≤ Cp K1 K' * ‖dotv (dl k) v‖ ^ 2 := by positivity
  by_cases hc : t0 ^ 2 ≤ ∑ l, k l ^ 2
  · -- high frequency
    have hns : (2 / 5) * ∑ l, k l ^ 2 ≤ nsq (dl k) := by
      unfold nsq dl
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun l _ => dl_sq_ge (k l) (hk l))
    have hspos : 0 < nsq (dl k) := by
      have : 0 < t0 ^ 2 := by positivity
      linarith
    have hC : 7 * K1 * K' ^ 2 ≤ Cp K1 K' * nsq (dl k) := by
      have e : Cp K1 K' * t0 ^ 2 = 20 * K1 * K' ^ 2 := by
        unfold Cp
        have : t0 = (12 * K1 * K')⁻¹ := rfl
        rw [this]; field_simp; ring
      have h5 : (2 / 5) * t0 ^ 2 ≤ nsq (dl k) := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hCp
      have : 0 ≤ K1 * K' ^ 2 := by positivity
      nlinarith
    have := high_ineq (mhat m₀ R k) K1 K' (Cp K1 K') h1 h2 (dl k) hspos hC (fun w hw => hT0 k w hspos hw) (hB k) v
    linarith
  · -- low frequency
    push Not at hc
    obtain ⟨n, hn1, hn2, hn3⟩ := exists_unit_perp (fun l => (v l).re) (fun l => (v l).im)
    set k' : Fin 3 → ℝ := fun l => t0 * n l with hk'
    have hδ := dl_lower t0 ht0pos.le ht0le n hn1
    have hdot := dot_small t0 ht0pos.le ht0le n hn1 v hn2 hn3
    have hlow := low_ineq (mhat m₀ R k') K1 K' t0 h1 h2 ht0 (dl k') hδ (fun w hw => hT0 k' w (lt_of_lt_of_le (by positivity) hδ) hw) (hB k') v hdot
    have hlip := mhat_lip m₀ R K' hsymm hK k k' v
    have hdist : Real.sqrt (∑ l, (k l - k' l) ^ 2) ≤ 2 * t0 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h7 : ∑ l, (k l - k' l) ^ 2 ≤ ∑ l, (2 * k l ^ 2 + 2 * (t0 * n l) ^ 2) :=
        Finset.sum_le_sum (fun l _ => by nlinarith [sq_nonneg (k l + t0 * n l)])
      have h8 : ∑ l, (2 * k l ^ 2 + 2 * (t0 * n l) ^ 2) = 2 * ∑ l, k l ^ 2 + 2 * t0 ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp only [mul_pow, ← Finset.mul_sum, hn1]; ring
      nlinarith
    have hN0 := nsq_nonneg v
    have h9 : ‖bil (mhat m₀ R k) v v - bil (mhat m₀ R k') v v‖ ≤ K' * (2 * t0) * nsq v :=
      hlip.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hK'0.le) hN0)
    have h10 : (bil (mhat m₀ R k') v v).re - (bil (mhat m₀ R k) v v).re ≤ K' * (2 * t0) * nsq v := by
      have := Complex.abs_re_le_norm (bil (mhat m₀ R k') v v - bil (mhat m₀ R k) v v)
      have h11 : ‖bil (mhat m₀ R k') v v - bil (mhat m₀ R k) v v‖ =
          ‖bil (mhat m₀ R k) v v - bil (mhat m₀ R k') v v‖ := norm_sub_rev _ _
      rw [Complex.sub_re] at this
      have := le_abs_self ((bil (mhat m₀ R k') v v).re - (bil (mhat m₀ R k) v v).re)
      linarith
    have hKt : K' * (2 * t0) * nsq v = nsq v / (6 * K1) := by
      have : K' * t0 = 1 / (12 * K1) := by
        rw [eq_div_iff (by positivity)]; linarith [ht0]
      calc K' * (2 * t0) * nsq v = 2 * (K' * t0) * nsq v := by ring
        _ = _ := by rw [this]; field_simp; ring
    have hu : nsq v / K1 = 2 * (nsq v / (2 * K1)) := by field_simp
    have hu2 : nsq v / (6 * K1) = (1 / 6) * (nsq v / K1) := by field_simp
    have hq : 0 ≤ nsq v / K1 := by positivity
    linarith
end SymE
end Lat3
end UVLean
