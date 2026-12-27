/- Theorem 8a: smallness conditions for the η-chain (pure real numerics, uniform in the number of levels `Km`). -/
import LongTable.Slack8a

open Set Filter Topology UVLean.Stmt UVLean.Poly

namespace UVLean
namespace Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem hyp_numeric (P : ℝ → ℝ) (hP : IsPolylog P) (Km : ℕ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ → a < 1 ∧ 16 ≤ (NN a : ℝ) ∧ (NN a : ℝ) ≤ 2 * a ^ (-(nn : ℝ)) ∧
      4 * |P a| ≤ Real.sqrt (NN a : ℝ) ∧
      (∀ m : ℕ, m ≤ Km → (2 ^ 702 + 2 * |P a|) ^ (2 ^ m) ≤ a ^ (-(nn : ℝ))) ∧
      (N1 a : ℝ) ^ 702 * Real.sqrt a ≤ 2 ^ 702 * a ^ ((46 : ℝ) / 100) := by
  have hnn : (0 : ℝ) < nn := by norm_num [nn, eps, n1]
  set tt : ℝ := (nn : ℝ) / 2 ^ (Km + 2) with htt
  have htt0 : 0 < tt := by positivity
  have htt4 : tt ≤ (nn : ℝ) / 4 := by
    rw [htt]; apply div_le_div_of_nonneg_left hnn.le (by norm_num)
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (Km + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨a1, ha1, h1⟩ := polylog_exists_a0 (f := P) hP htt0
  obtain ⟨a2, ha2, h2⟩ := rpow_neg_ge (M := (2 : ℝ) ^ 702 + 2) htt0
  obtain ⟨a3, ha3, h3⟩ := rpow_neg_ge (M := (16 : ℝ)) hnn
  obtain ⟨a4, ha4, h4⟩ := rpow_neg_ge (M := (4 : ℝ)) (show 0 < (nn : ℝ) / 2 - tt by linarith)
  have hs : (0 : ℝ) < 1 / 2 - 702 * n1 - 46 / 100 := by norm_num [n1]
  refine ⟨min (min (min a1 a2) (min a3 a4)) 1 , by positivity, fun a ha ha0 => ?_⟩
  have ha1' : a < 1 := lt_of_lt_of_le ha0 (min_le_right _ _)
  have hA1 : a < a1 := lt_of_lt_of_le ha0 ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hA2 : a < a2 := lt_of_lt_of_le ha0 ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hA3 : a < a3 := lt_of_lt_of_le ha0 ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hA4 : a < a4 := lt_of_lt_of_le ha0 ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hP' : |P a| ≤ a ^ (-tt) := h1 a ha hA1
  have hNge : 16 ≤ (NN a : ℝ) := (h3 a ha hA3).trans (NN_ge ha ha1')
  have hNle := NN_le ha ha1'
  refine ⟨ha1', hNge, hNle, ?_, ?_, ?_⟩
  · -- 4 |P| ≤ √N
    have hq : a ^ (-((nn : ℝ) / 2)) ≤ Real.sqrt (NN a : ℝ) := by
      have : a ^ (-((nn : ℝ) / 2)) = Real.sqrt (a ^ (-(nn : ℝ))) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]; congr 1; ring
      rw [this]; exact Real.sqrt_le_sqrt (NN_ge ha ha1')
    have e : a ^ (-((nn : ℝ) / 2)) = a ^ (-tt) * a ^ (-((nn : ℝ) / 2 - tt)) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    have h4' := h4 a ha hA4
    have hpos : 0 ≤ a ^ (-tt) := Real.rpow_nonneg ha.le _
    calc 4 * |P a| ≤ 4 * a ^ (-tt) := by linarith
      _ ≤ a ^ (-tt) * a ^ (-((nn : ℝ) / 2 - tt)) := by nlinarith
      _ = a ^ (-((nn : ℝ) / 2)) := e.symm
      _ ≤ _ := hq
  · intro m hm
    have hW : (2 : ℝ) ^ 702 + 2 * |P a| ≤ a ^ (-(2 * tt)) := by
      have h2' := h2 a ha hA2
      have e : a ^ (-(2 * tt)) = a ^ (-tt) * a ^ (-tt) := by
        rw [← Real.rpow_add ha]; congr 1; ring
      have hpos : 0 ≤ a ^ (-tt) := Real.rpow_nonneg ha.le _
      -- a^{-tt} ≥ 2^702 + 2 ≥ 3
      have h3' : (3 : ℝ) ≤ a ^ (-tt) := by
        refine le_trans ?_ h2'
        have : (4 : ℝ) ≤ 2 ^ 702 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ 702 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        generalize (2 : ℝ) ^ 702 = M at this ⊢
        linarith
      have h5 : (2 : ℝ) ^ 702 + 2 * |P a| ≤ 3 * a ^ (-tt) := by
        have h6 : (2 : ℝ) ^ 702 + 2 ≤ a ^ (-tt) := h2'
        have h7 : |P a| ≤ a ^ (-tt) := hP'
        generalize (2 : ℝ) ^ 702 = M at h6 ⊢
        linarith
      rw [e]; exact h5.trans (mul_le_mul_of_nonneg_right h3' hpos)
    have hW0 : 0 ≤ (2 : ℝ) ^ 702 + 2 * |P a| := by positivity
    calc ((2 : ℝ) ^ 702 + 2 * |P a|) ^ (2 ^ m) ≤ (a ^ (-(2 * tt))) ^ (2 ^ m) :=
          pow_le_pow_left₀ hW0 hW _
      _ = a ^ (-(2 * tt) * ((2 ^ m : ℕ) : ℝ)) := rpow_nat_mul ha _ _
      _ ≤ a ^ (-(nn : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_ge ha ha1'.le
          have hm' : ((2 ^ m : ℕ) : ℝ) ≤ 2 ^ Km := by
            exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hm
          have : 2 * tt * ((2 ^ m : ℕ) : ℝ) ≤ 2 * tt * 2 ^ Km := mul_le_mul_of_nonneg_left hm' (by positivity)
          have e : 2 * tt * (2 : ℝ) ^ Km = (nn : ℝ) / 2 := by
            rw [htt, pow_add]; field_simp
          nlinarith
  · -- N₁^702 √a
    have hN1 := N1_le ha ha1'
    have hN10 : 0 ≤ (N1 a : ℝ) := Nat.cast_nonneg _
    have e1 : (N1 a : ℝ) ^ 702 ≤ (2 * a ^ (-(n1 : ℝ))) ^ 702 := pow_le_pow_left₀ hN10 hN1 _
    have e2 : (2 * a ^ (-(n1 : ℝ))) ^ 702 * Real.sqrt a = 2 ^ 702 * a ^ (1 / 2 - 702 * (n1 : ℝ)) := by
      rw [mul_pow, rpow_nat_mul ha, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add ha]
      congr 2; push_cast; ring
    have e3 : a ^ (1 / 2 - 702 * (n1 : ℝ)) ≤ a ^ ((46 : ℝ) / 100) := by
      apply Real.rpow_le_rpow_of_exponent_ge ha ha1'.le
      norm_num [n1]
    calc (N1 a : ℝ) ^ 702 * Real.sqrt a ≤ (2 * a ^ (-(n1 : ℝ))) ^ 702 * Real.sqrt a :=
          mul_le_mul_of_nonneg_right e1 (Real.sqrt_nonneg _)
      _ = 2 ^ 702 * a ^ (1 / 2 - 702 * (n1 : ℝ)) := e2
      _ ≤ 2 ^ 702 * a ^ ((46 : ℝ) / 100) := mul_le_mul_of_nonneg_left e3 (by positivity)

end Params
end UVLean
