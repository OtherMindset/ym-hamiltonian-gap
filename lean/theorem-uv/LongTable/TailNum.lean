/- Reply 14: the real-number inequality behind `tail_exists`. -/
import LongTable.Params2
import LongTable.SLModule8
open Set
namespace UVLean
namespace Params

/-- the key inequality: `2^{26 n ℓ} 2^t ≤ 2^j` for every `t ≤ max((1-ε)ℓ, n₁ℓ+1)`. -/
theorem key_ineq {c l0 a ℓ : ℝ} {j t : ℕ} (hc : 0 < c) (hl0 : l0 ∈ Icc (1:ℝ) 4) (ha : 0 < a)
    (haj : a = c / Real.sqrt l0 / 2 ^ j) (hℓ : (2:ℝ) ^ ℓ = 1 / a) (hℓ0 : 0 < ℓ)
    (hδ : 4 / c ≤ (2:ℝ) ^ (((eps:ℝ) - 26 * nn) * ℓ))
    (ht : (t : ℝ) ≤ max ((1 - (eps:ℝ)) * ℓ) ((n1:ℝ) * ℓ + 1)) :
    (2:ℝ) ^ (26 * (nn:ℝ) * ℓ) * 2 ^ t ≤ 2 ^ j := by
  have hs : Real.sqrt l0 ≤ 2 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hl0.2
  have hs0 : 0 < Real.sqrt l0 := Real.sqrt_pos.2 (by linarith [hl0.1])
  have hj : (c / 2) * (1 / a) ≤ (2:ℝ) ^ j := by
    have : (2:ℝ) ^ j = c / Real.sqrt l0 / a := by
      rw [haj]; field_simp
    rw [this, div_div]
    calc c / 2 * (1 / a) = c / (2 * a) := by ring
      _ ≤ c / (Real.sqrt l0 * a) := by
        apply div_le_div_of_nonneg_left hc.le (by positivity)
        nlinarith
  have h2l : (0:ℝ) < 2 ^ ℓ := by positivity
  have hpos : ∀ x : ℝ, (0:ℝ) < 2 ^ x := fun x => Real.rpow_pos_of_pos (by norm_num) x
  have hnat : ((2:ℝ) ^ t) = (2:ℝ) ^ (t:ℝ) := (Real.rpow_natCast 2 t).symm
  have hn : (0:ℝ) ≤ n1 := by norm_num [n1]
  have hnn : (0:ℝ) ≤ nn := by norm_num [nn, eps, n1]
  have hε : (26 * (nn:ℝ)) < eps := by exact_mod_cast J1_sides
  rcases le_total ((1 - (eps:ℝ)) * ℓ) ((n1:ℝ) * ℓ + 1) with hm | hm
  · rw [max_eq_right hm] at ht
    -- 2^t ≤ 2^(n1 ℓ + 1)
    have h1 : (2:ℝ) ^ (t:ℝ) ≤ 2 ^ ((n1:ℝ) * ℓ + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
    have h3 : (2:ℝ) ^ ((n1:ℝ) * ℓ + 1) = 2 ^ ((n1:ℝ) * ℓ) * 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    -- 2^ℓ = 2^(n1 ℓ) * 2^((1-n1) ℓ)
    have h4 : (2:ℝ) ^ ℓ = 2 ^ ((n1:ℝ) * ℓ) * 2 ^ ((1 - (n1:ℝ)) * ℓ) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h5 : (2:ℝ) ^ (((eps:ℝ) - 26 * nn) * ℓ) ≤ 2 ^ ((1 - (n1:ℝ)) * ℓ - 26 * nn * ℓ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (eps:ℝ) ≤ 1 - n1 := by norm_num [eps, n1]
      nlinarith
    have h6 : (2:ℝ) ^ ((1 - (n1:ℝ)) * ℓ - 26 * nn * ℓ) = 2 ^ ((1 - (n1:ℝ)) * ℓ) / 2 ^ (26 * (nn:ℝ) * ℓ) := by
      rw [Real.rpow_sub (by norm_num)]
    have hq := hpos (26 * (nn:ℝ) * ℓ)
    have hA := hpos ((n1:ℝ) * ℓ)
    have hB := hpos ((1 - (n1:ℝ)) * ℓ)
    rw [h6] at h5
    have h7 : 4 / c * 2 ^ (26 * (nn:ℝ) * ℓ) ≤ 2 ^ ((1 - (n1:ℝ)) * ℓ) := by
      have := le_trans hδ h5
      rwa [le_div_iff₀ hq] at this
    have hcpos := hc
    have h8 : 4 * 2 ^ (26 * (nn:ℝ) * ℓ) ≤ c * 2 ^ ((1 - (n1:ℝ)) * ℓ) := by
      have := mul_le_mul_of_nonneg_left h7 hc.le
      rwa [show c * (4 / c * 2 ^ (26 * (nn:ℝ) * ℓ)) = 4 * 2 ^ (26 * (nn:ℝ) * ℓ) by field_simp] at this
    rw [hℓ] at h2l
    have : (c / 2) * 2 ^ ℓ ≤ 2 ^ j := by rw [hℓ]; exact hj
    rw [h4] at this
    rw [hnat]
    calc (2:ℝ) ^ (26 * (nn:ℝ) * ℓ) * 2 ^ (t:ℝ) ≤ 2 ^ (26 * (nn:ℝ) * ℓ) * (2 ^ ((n1:ℝ) * ℓ) * 2) := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left h1 hq.le
      _ = (2 ^ (26 * (nn:ℝ) * ℓ) * 4) / 2 * 2 ^ ((n1:ℝ) * ℓ) := by ring
      _ ≤ (c * 2 ^ ((1 - (n1:ℝ)) * ℓ)) / 2 * 2 ^ ((n1:ℝ) * ℓ) := by
          apply mul_le_mul_of_nonneg_right _ hA.le
          linarith
      _ = (c / 2) * (2 ^ ((n1:ℝ) * ℓ) * 2 ^ ((1 - (n1:ℝ)) * ℓ)) := by ring
      _ ≤ 2 ^ j := this
  · rw [max_eq_left hm] at ht
    have h1 : (2:ℝ) ^ (t:ℝ) ≤ 2 ^ ((1 - (eps:ℝ)) * ℓ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
    have h4 : (2:ℝ) ^ ℓ = 2 ^ ((1 - (eps:ℝ)) * ℓ) * 2 ^ ((eps:ℝ) * ℓ) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h6 : (2:ℝ) ^ (((eps:ℝ) - 26 * nn) * ℓ) = 2 ^ ((eps:ℝ) * ℓ) / 2 ^ (26 * (nn:ℝ) * ℓ) := by
      rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
    have hq := hpos (26 * (nn:ℝ) * ℓ)
    have hA := hpos ((1 - (eps:ℝ)) * ℓ)
    have hB := hpos ((eps:ℝ) * ℓ)
    rw [h6] at hδ
    have h7 : 4 / c * 2 ^ (26 * (nn:ℝ) * ℓ) ≤ 2 ^ ((eps:ℝ) * ℓ) := by
      rwa [le_div_iff₀ hq] at hδ
    have h8 : 4 * 2 ^ (26 * (nn:ℝ) * ℓ) ≤ c * 2 ^ ((eps:ℝ) * ℓ) := by
      have := mul_le_mul_of_nonneg_left h7 hc.le
      rwa [show c * (4 / c * 2 ^ (26 * (nn:ℝ) * ℓ)) = 4 * 2 ^ (26 * (nn:ℝ) * ℓ) by field_simp] at this
    have : (c / 2) * 2 ^ ℓ ≤ 2 ^ j := by rw [hℓ]; exact hj
    rw [h4] at this
    rw [hnat]
    calc (2:ℝ) ^ (26 * (nn:ℝ) * ℓ) * 2 ^ (t:ℝ) ≤ 2 ^ (26 * (nn:ℝ) * ℓ) * 2 ^ ((1 - (eps:ℝ)) * ℓ) :=
          mul_le_mul_of_nonneg_left h1 hq.le
      _ ≤ (c / 2) * (2 ^ ((1 - (eps:ℝ)) * ℓ) * 2 ^ ((eps:ℝ) * ℓ)) := by nlinarith
      _ ≤ 2 ^ j := this

end Params
end UVLean
