/- Theorem 8a: the numerical slack for `HypH` along the chain. -/
import LongTable.Num8a
import LongTable.EtaChain

open Set Filter Topology

namespace UVLean
namespace Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem rpow_nat_mul {a : ℝ} (ha : 0 < a) (r : ℝ) (m : ℕ) : (a ^ r) ^ m = a ^ (r * m) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]

theorem slack_num : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ → ∀ N g Wm : ℝ, 16 ≤ N →
    N ≤ 2 * a ^ (-(nn : ℝ)) → 0 ≤ g → g ≤ 2 * a ^ ((eps : ℝ) / 2) → 0 ≤ Wm → Wm ≤ a ^ (-(nn : ℝ)) →
    N ^ 2000 * (g + (Wm * a ^ ((46 : ℝ) / 100) + N ^ 701 * g)) ≤ a ^ ((eps : ℝ) / 5) := by
  have hs : (0 : ℝ) < (3 * eps / 10 - 2701 * nn : ℝ) := by
    have := J1_later
    have h : (2701 * (nn : ℝ) + eps / 5 < eps / 2) := by exact_mod_cast this
    have : (eps : ℝ) / 2 - eps / 5 - 2701 * nn = 3 * eps / 10 - 2701 * nn := by ring
    linarith
  obtain ⟨a₁, ha₁, h1⟩ := rpow_neg_ge (M := (2 : ℝ) ^ 2704) hs
  refine ⟨min a₁ 1, by positivity, fun a ha ha0 N g Wm hN hNu hg0 hgu hW0 hWu => ?_⟩
  have ha1 : a < 1 := lt_of_lt_of_le ha0 (min_le_right _ _)
  have haa : a < a₁ := lt_of_lt_of_le ha0 (min_le_left _ _)
  have hM := h1 a ha haa
  set u : ℝ := a ^ (-(nn : ℝ)) with hu
  have hnn : (0 : ℝ) < nn := by norm_num [nn, eps, n1]
  have hε : (0 : ℝ) < eps := by norm_num [eps, n1]
  have hu1 : 1 ≤ u := by
    rw [hu]
    calc (1 : ℝ) = a ^ (0 : ℝ) := (Real.rpow_zero a).symm
      _ ≤ a ^ (-(nn : ℝ)) := Real.rpow_le_rpow_of_exponent_ge ha ha1.le (by linarith)
  have hN0 : 0 < N := by linarith
  have h2u : 1 ≤ 2 * u := by linarith
  have hNp : ∀ m : ℕ, N ^ m ≤ (2 * u) ^ m := fun m => pow_le_pow_left₀ hN0.le hNu m
  -- the three terms
  set e2 : ℝ := a ^ ((eps : ℝ) / 2) with he2
  have he20 : 0 ≤ e2 := Real.rpow_nonneg ha.le _
  have hq : u * a ^ ((46 : ℝ) / 100) ≤ e2 := by
    rw [hu, ← Real.rpow_add ha, he2]
    apply Real.rpow_le_rpow_of_exponent_ge ha ha1.le
    have : (eps : ℝ) / 2 ≤ -(nn : ℝ) + 46 / 100 := by norm_num [nn, eps, n1]
    exact this
  have hPow : (2 * u) ^ 2701 = 2 ^ 2701 * a ^ (-(nn : ℝ) * 2701) := by
    rw [mul_pow, hu, rpow_nat_mul ha]; norm_num
  have hP2 : (2 * u) ^ 2000 ≤ (2 * u) ^ 2701 := pow_le_pow_right₀ h2u (by norm_num)
  have hP1 : (2 * u) ^ 701 ≤ (2 * u) ^ 2701 := pow_le_pow_right₀ h2u (by norm_num)
  have hN2000 : N ^ 2000 ≤ (2 * u) ^ 2701 := (hNp 2000).trans hP2
  have hN2701 : N ^ 2701 ≤ (2 * u) ^ 2701 := hNp 2701
  have hq0 : 0 ≤ a ^ ((46 : ℝ) / 100) := Real.rpow_nonneg ha.le _
  have hX0 : 0 ≤ (2 * u) ^ 2701 := by positivity
  -- sum ≤ (2u)^2701 * (2 * e2 + 2 * e2 + e2)
  have t1 : N ^ 2000 * g ≤ (2 * u) ^ 2701 * (2 * e2) :=
    mul_le_mul hN2000 hgu hg0 hX0
  have t2 : N ^ 2000 * (N ^ 701 * g) ≤ (2 * u) ^ 2701 * (2 * e2) := by
    have : N ^ 2000 * (N ^ 701 * g) = N ^ 2701 * g := by rw [← mul_assoc, ← pow_add]
    rw [this]; exact mul_le_mul hN2701 hgu hg0 hX0
  have t3 : N ^ 2000 * (Wm * a ^ ((46 : ℝ) / 100)) ≤ (2 * u) ^ 2701 * e2 := by
    have h3 : Wm * a ^ ((46 : ℝ) / 100) ≤ u * a ^ ((46 : ℝ) / 100) := mul_le_mul_of_nonneg_right hWu hq0
    exact mul_le_mul hN2000 (h3.trans hq) (by positivity) hX0
  have hsum : N ^ 2000 * (g + (Wm * a ^ ((46 : ℝ) / 100) + N ^ 701 * g)) ≤ (2 * u) ^ 2701 * (5 * e2) := by
    have : N ^ 2000 * (g + (Wm * a ^ ((46 : ℝ) / 100) + N ^ 701 * g)) =
        N ^ 2000 * g + N ^ 2000 * (Wm * a ^ ((46 : ℝ) / 100)) + N ^ 2000 * (N ^ 701 * g) := by ring
    rw [this]; nlinarith
  refine hsum.trans ?_
  -- (2u)^2701 * 5 e2 = 5 * 2^2701 * a^(-nn*2701 + eps/2) ≤ a^(eps/5)
  have hexp : (2 * u) ^ 2701 * (5 * e2) = 5 * 2 ^ 2701 * a ^ (-(nn : ℝ) * 2701 + (eps : ℝ) / 2) := by
    rw [hPow, he2, Real.rpow_add ha]; ring
  rw [hexp]
  have hfin : a ^ ((eps : ℝ) / 5) = a ^ (-(nn : ℝ) * 2701 + (eps : ℝ) / 2) *
      a ^ (-(3 * (eps : ℝ) / 10 - 2701 * (nn : ℝ))) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  rw [hfin]
  have hX : 0 ≤ a ^ (-(nn : ℝ) * 2701 + (eps : ℝ) / 2) := Real.rpow_nonneg ha.le _
  have h5 : (5 : ℝ) * 2 ^ 2701 ≤ 2 ^ 2704 := by
    have hp : (0 : ℝ) < 2 ^ 2701 := by positivity
    have e : (2 : ℝ) ^ 2704 = 8 * 2 ^ 2701 := by
      rw [show (2704 : ℕ) = 3 + 2701 from rfl, pow_add]; norm_num
    rw [e]; exact mul_le_mul_of_nonneg_right (by norm_num : (5:ℝ) ≤ 8) hp.le
  have := mul_le_mul_of_nonneg_right (h5.trans hM) hX
  rw [mul_comm (a ^ (-(nn : ℝ) * 2701 + (eps : ℝ) / 2))]
  exact this

end Params
end UVLean
