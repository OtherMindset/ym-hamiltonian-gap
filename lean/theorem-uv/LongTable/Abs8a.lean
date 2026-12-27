/- Reply 14, theorem 8a, the abstract part: two finite measures, a set `S` carrying almost all the mass,
   `Close` on `S`; then `|log v₁ - log v₂ - Γ| ≤ e + 2δ` for the total masses `v₁, v₂`. -/
import LongTable.Meas8a

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem log_one_sub_ge {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) : -(2 * δ) ≤ Real.log (1 - δ) := by
  have hpos : 0 < 1 - δ := by linarith
  have := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : 1 - (1 - δ)⁻¹ ≥ -(2 * δ) := by
    have : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith
    linarith
  linarith

theorem log_close_real {v₁ v₂ n₁ n₂ G e δ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (a1 : (1 - δ) * v₁ ≤ n₁) (a1' : n₁ ≤ v₁) (a2 : (1 - δ) * v₂ ≤ n₂) (a2' : n₂ ≤ v₂)
    (c1 : Real.exp (G - e) * n₂ ≤ n₁) (c2 : n₁ ≤ Real.exp (G + e) * n₂) :
    |Real.log v₁ - Real.log v₂ - G| ≤ e + 2 * δ := by
  have hd : 0 < 1 - δ := by linarith
  have hn₂ : 0 < n₂ := lt_of_lt_of_le (mul_pos hd hv₂) a2
  have hn₁ : 0 < n₁ := lt_of_lt_of_le (mul_pos hd hv₁) a1
  have hl := log_one_sub_ge h0 h1
  rw [abs_le]
  constructor
  · -- log v₁ ≥ log n₁ ≥ G - e + log n₂ ≥ G - e + log (1-δ) + log v₂
    have e1 : Real.log v₁ ≥ Real.log n₁ := Real.log_le_log hn₁ a1'
    have e2 : Real.log n₁ ≥ (G - e) + Real.log n₂ := by
      have := Real.log_le_log (mul_pos (Real.exp_pos _) hn₂) c1
      rwa [Real.log_mul (Real.exp_pos _).ne' hn₂.ne', Real.log_exp] at this
    have e3 : Real.log n₂ ≥ Real.log (1 - δ) + Real.log v₂ := by
      have := Real.log_le_log (mul_pos hd hv₂) a2
      rwa [Real.log_mul hd.ne' hv₂.ne'] at this
    linarith
  · have e1 : Real.log n₁ ≥ Real.log (1 - δ) + Real.log v₁ := by
      have := Real.log_le_log (mul_pos hd hv₁) a1
      rwa [Real.log_mul hd.ne' hv₁.ne'] at this
    have e2 : Real.log n₁ ≤ (G + e) + Real.log n₂ := by
      have := Real.log_le_log hn₁ c2
      rwa [Real.log_mul (Real.exp_pos _).ne' hn₂.ne', Real.log_exp] at this
    have e3 : Real.log n₂ ≤ Real.log v₂ := Real.log_le_log hn₂ a2'
    linarith

section M
variable {X : Type} [MeasurableSpace X]

theorem abs_log_sub_le (μ₁ μ₂ : Measure X) (S : Set X) (hS : MeasurableSet S) {v₁ v₂ G e δ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (a1 : ENNReal.ofReal ((1 - δ) * v₁) ≤ μ₁ S) (a1' : μ₁ S ≤ ENNReal.ofReal v₁)
    (a2 : ENNReal.ofReal ((1 - δ) * v₂) ≤ μ₂ S) (a2' : μ₂ S ≤ ENNReal.ofReal v₂)
    (hc : Close μ₁ μ₂ S G e) : |Real.log v₁ - Real.log v₂ - G| ≤ e + 2 * δ := by
  obtain ⟨c1, c2⟩ := hc S hS le_rfl
  have f1 : μ₁ S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top a1'
  have f2 : μ₂ S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top a2'
  have hv1' : 0 ≤ (1 - δ) * v₁ := mul_nonneg (by linarith) hv₁.le
  have hv2' : 0 ≤ (1 - δ) * v₂ := mul_nonneg (by linarith) hv₂.le
  refine log_close_real (n₁ := (μ₁ S).toReal) (n₂ := (μ₂ S).toReal) hv₁ hv₂ h0 h1 ?_ ?_ ?_ ?_ ?_ ?_
  · exact (ENNReal.ofReal_le_iff_le_toReal f1).1 a1
  · exact (ENNReal.le_ofReal_iff_toReal_le f1 hv₁.le).1 a1'
  · exact (ENNReal.ofReal_le_iff_le_toReal f2).1 a2
  · exact (ENNReal.le_ofReal_iff_toReal_le f2 hv₂.le).1 a2'
  · have := ENNReal.toReal_mono f1 c1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f2) c2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

end M
end Stmt2
end UVLean
