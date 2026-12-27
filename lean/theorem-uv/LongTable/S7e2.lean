/- Section 7, job E (part 2): the phases `e^{iθ}`.  No `sorry`. -/
import LongTable.S7e1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

/-- the phase `e^{iθ}` -/
noncomputable def ex (θ : ℝ) : ℂ := Complex.exp (Complex.I * θ)

theorem ex_norm (θ : ℝ) : ‖ex θ‖ = 1 := by
  unfold ex
  rw [Complex.norm_exp_I_mul_ofReal]

theorem ex_add (θ θ' : ℝ) : ex (θ + θ') = ex θ * ex θ' := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ex_neg (θ : ℝ) : ex (-θ) = conj (ex θ) := by
  unfold ex
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem ex_sub_ex (θ θ' : ℝ) : ‖ex θ - ex θ'‖ ≤ |θ - θ'| := by
  have h : ex θ - ex θ' = ex θ' * (ex (θ - θ') - 1) := by
    rw [mul_sub, ← ex_add, mul_one]; congr 2; ring_nf
  rw [h, norm_mul, ex_norm, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - θ')
  unfold ex; simpa using this

theorem abs_sin_half (θ : ℝ) (h : |θ| ≤ Real.pi) : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
  have hp := Real.pi_pos
  rcases le_total 0 θ with hθ | hθ
  · rw [abs_of_nonneg hθ]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by
      rw [abs_of_nonneg hθ] at h; linarith))
  · rw [abs_of_nonpos hθ] at h ⊢
    rw [show -θ / 2 = -(θ / 2) by ring, Real.sin_neg]
    exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))

theorem ex_sub_one_ge (θ : ℝ) (h : |θ| ≤ Real.pi) : 2 / Real.pi * |θ| ≤ ‖ex θ - 1‖ := by
  unfold ex
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul]
  have h0 : 0 ≤ |θ| / 2 := by positivity
  have h1 : |θ| / 2 ≤ Real.pi / 2 := by linarith
  have h2 := Real.mul_le_sin h0 h1
  simp only [Real.norm_eq_abs]
  rw [abs_sin_half θ h, abs_two]
  linarith

theorem ex_sub_one_ge' (θ : ℝ) (h : |θ| ≤ 1 / 12) : (99 / 100) * |θ| ≤ ‖ex θ - 1‖ := by
  have hp := Real.pi_pos
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : |θ| ≤ Real.pi := by linarith
  unfold ex
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul]
  simp only [Real.norm_eq_abs]
  rw [abs_sin_half θ h1, abs_two]
  have h0 : 0 ≤ |θ| / 2 := by positivity
  have h2 := Real.sin_ge_sub_cube h0
  have h3 : |θ| ^ 3 ≤ |θ| * (1 / 144) := by
    have : |θ| ^ 2 ≤ (1 / 12) ^ 2 := by gcongr
    nlinarith [abs_nonneg θ]
  nlinarith [abs_nonneg θ]

theorem abs_sin_sub_le (θ : ℝ) : |Real.sin θ - θ| ≤ |θ| ^ 3 / 6 := by
  rcases le_total 0 θ with h | h
  · have h1 := Real.sin_ge_sub_cube h
    have h2 := Real.sin_le h
    rw [abs_of_nonneg h, abs_of_nonpos (by linarith)]
    linarith
  · have h' : 0 ≤ -θ := by linarith
    have h1 := Real.sin_ge_sub_cube h'
    have h2 := Real.sin_le h'
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_nonpos h, abs_of_nonneg (by linarith)]
    nlinarith

theorem ex_sub_one_sub_le (θ : ℝ) (h : |θ| ≤ 1 / 12) : ‖ex θ - 1 - Complex.I * θ‖ ≤ (52 / 100) * θ ^ 2 := by
  have e : ex θ - 1 - Complex.I * θ = ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ - θ : ℝ) : ℂ) * Complex.I := by
    unfold ex
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    push_cast
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hc : |Real.cos θ - 1| ≤ θ ^ 2 / 2 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h2 := Real.cos_le_one θ
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hs := abs_sin_sub_le θ
  have h3 : |θ| ^ 3 ≤ θ ^ 2 * (1 / 12) := by
    have : |θ| ^ 3 = |θ| ^ 2 * |θ| := by ring
    rw [this, sq_abs]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg θ)
  nlinarith [sq_nonneg θ]

end SymE
end Lat3
end UVLean
