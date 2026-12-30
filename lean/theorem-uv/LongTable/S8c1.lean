/- Reply 21, job C (part 1): one-dimensional Gaussian integrals and their products.  No `sorry`. -/
import Mathlib

open MeasureTheory Finset

namespace UVLean
namespace Gauss
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `∫ exp(-a y² + c y) dy = √(π/a) exp(c²/(4a))`, `a > 0`. -/
theorem integral_exp_quad (a c : ℝ) (ha : 0 < a) :
    ∫ y : ℝ, Real.exp (-a * y ^ 2 + c * y) = Real.sqrt (Real.pi / a) * Real.exp (c ^ 2 / (4 * a)) := by
  have h : ∀ y : ℝ, Real.exp (-a * y ^ 2 + c * y) =
      Real.exp (c ^ 2 / (4 * a)) * Real.exp (-a * (y - c / (2 * a)) ^ 2) := by
    intro y
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => Real.exp (-a * y ^ 2)) (c / (2 * a)),
    integral_gaussian]
  ring

theorem integrable_exp_quad (a c : ℝ) (ha : 0 < a) :
    Integrable (fun y : ℝ => Real.exp (-a * y ^ 2 + c * y)) := by
  have h : ∀ y : ℝ, Real.exp (-a * y ^ 2 + c * y) =
      Real.exp (c ^ 2 / (4 * a)) * Real.exp (-a * (y - c / (2 * a)) ^ 2) := by
    intro y
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [h]
  exact ((integrable_exp_neg_mul_sq ha).comp_sub_right (c / (2 * a))).const_mul _

/-- the same, with `a = μ/2`: `∫ exp(-μ y²/2 + c y) = √(2π/μ) exp(c²/(2μ))` -/
theorem integral_exp_quad' (μ c : ℝ) (hμ : 0 < μ) :
    ∫ y : ℝ, Real.exp (-(μ / 2) * y ^ 2 + c * y) =
      Real.sqrt (2 * Real.pi / μ) * Real.exp (c ^ 2 / (2 * μ)) := by
  rw [integral_exp_quad (μ / 2) c (by positivity)]
  congr 2
  · field_simp
  · field_simp; ring

/-- a product of one-dimensional Gaussians, as a lower integral on `ι → ℝ` -/
theorem lintegral_pi_exp_quad {ι : Type*} [Fintype ι] (μ c : ι → ℝ) (hμ : ∀ i, 0 < μ i) :
    ∫⁻ y : ι → ℝ, ENNReal.ofReal (Real.exp (∑ i, (-(μ i / 2) * y i ^ 2 + c i * y i))) =
      ENNReal.ofReal (∏ i, (Real.sqrt (2 * Real.pi / μ i) * Real.exp (c i ^ 2 / (2 * μ i)))) := by
  have e : ∀ y : ι → ℝ, Real.exp (∑ i, (-(μ i / 2) * y i ^ 2 + c i * y i)) =
      ∏ i, Real.exp (-(μ i / 2) * y i ^ 2 + c i * y i) := fun y => Real.exp_sum _ _
  simp_rw [e]
  have hint : Integrable (fun y : ι → ℝ => ∏ i, Real.exp (-(μ i / 2) * y i ^ 2 + c i * y i))
      (Measure.pi fun _ : ι => (volume : Measure ℝ)) :=
    Integrable.fintype_prod (f := fun i (v : ℝ) => Real.exp (-(μ i / 2) * v ^ 2 + c i * v))
      (fun i => integrable_exp_quad _ _ (by have := hμ i; positivity))
  have hvol : (volume : Measure (ι → ℝ)) = Measure.pi fun _ : ι => (volume : Measure ℝ) := rfl
  rw [hvol, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun y => Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le)))]
  congr 1
  rw [integral_fintype_prod_eq_prod (fun i (v : ℝ) => Real.exp (-(μ i / 2) * v ^ 2 + c i * v))]
  exact Finset.prod_congr rfl (fun i _ => integral_exp_quad' _ _ (hμ i))

end Gauss
end UVLean
