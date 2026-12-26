import LongTable.Statement
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Gauss: the Poisson form of the U(1) heat kernel and `p_t(θ) e^{θ²/8t} ≤ 2 p_{4t}(θ)`
Pure real-variable statements (θ real, |θ| ≤ π). The link with `U1.p` on `Circle` is in `SLemma`. -/

open Complex

namespace UVLean.Gauss

/-- Theta side: `∑ e^{-t n²/2} cos (nθ)`. -/
noncomputable def thetaSide (t θ : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2 / 2) * Real.cos (n * θ)

/-- Gaussian side: `∑ e^{-(θ+2πk)²/2t}`. -/
noncomputable def gaussSum (t θ : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-(θ + 2 * Real.pi * k) ^ 2 / (2 * t))

theorem term_eq (t θ : ℝ) (n : ℤ) :
    jacobiTheta₂_term n ((θ / (2 * Real.pi) : ℝ) : ℂ) (((t / (2 * Real.pi) : ℝ) : ℂ) * I)
      = ((Real.exp (-t * (n : ℝ) ^ 2 / 2) : ℝ) : ℂ) * cexp (((n * θ : ℝ) : ℂ) * I) := by
  unfold jacobiTheta₂_term
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  have : I ^ 2 = -1 := I_sq
  linear_combination ((n:ℂ)^2 * (t:ℂ)) * this


theorem term_imag (a b : ℝ) (n : ℤ) :
    jacobiTheta₂_term n ((a : ℂ) * I) ((b : ℂ) * I)
      = ((Real.exp (-2 * Real.pi * n * a - Real.pi * (n : ℝ) ^ 2 * b) : ℝ) : ℂ) := by
  unfold jacobiTheta₂_term
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  have : I ^ 2 = -1 := I_sq
  linear_combination (2 * (Real.pi:ℂ) * n * a + (Real.pi:ℂ) * (n:ℂ)^2 * b) * this

theorem theta_re (t θ : ℝ) (ht : 0 < t) :
    thetaSide t θ = (jacobiTheta₂ ((θ / (2 * Real.pi) : ℝ) : ℂ) (((t / (2 * Real.pi) : ℝ) : ℂ) * I)).re := by
  have hτ : 0 < ((((t / (2 * Real.pi) : ℝ) : ℂ) * I)).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have := Real.pi_pos
    have : 0 < t / (2 * Real.pi) := by positivity
    linarith
  have hs := (summable_jacobiTheta₂_term_iff ((θ / (2 * Real.pi) : ℝ) : ℂ) _).2 hτ
  unfold jacobiTheta₂ thetaSide
  rw [Complex.re_tsum hs]
  refine tsum_congr fun n => ?_
  rw [term_eq t θ n, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]


theorem one_div_rpow_aux (x : ℝ) (hx : 0 < x) : (1 / x) ^ (1 / 2 : ℝ) = 1 / x ^ (1 / 2 : ℝ) := by
  rw [Real.div_rpow zero_le_one hx.le, Real.one_rpow]

theorem poisson (t θ : ℝ) (ht : 0 < t) :
    thetaSide t θ = Real.sqrt (2 * Real.pi / t) * gaussSum t θ := by
  have hpi := Real.pi_pos
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [theta_re t θ ht]
  set τ : ℂ := ((t / (2 * Real.pi) : ℝ) : ℂ) * I with hτdef
  set z : ℂ := ((θ / (2 * Real.pi) : ℝ) : ℂ) with hz
  rw [jacobiTheta₂_functional_equation]
  have h1 : -I * τ = ((t / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [hτdef]; have : I ^ 2 = -1 := I_sq
    linear_combination (-(((t / (2 * Real.pi) : ℝ) : ℂ))) * this
  have h2 : z / τ = (((-θ / t : ℝ) : ℂ)) * I := by
    rw [hz, hτdef]; push_cast; field_simp
    have : I ^ 2 = -1 := I_sq
    linear_combination (θ:ℂ) * this
  have h3 : -1 / τ = (((2 * Real.pi / t : ℝ) : ℂ)) * I := by
    rw [hτdef]; push_cast; field_simp
    have : I ^ 2 = -1 := I_sq
    linear_combination (-1:ℂ) * this
  have h4 : -(Real.pi : ℂ) * I * z ^ 2 / τ = ((-θ ^ 2 / (2 * t) : ℝ) : ℂ) := by
    rw [hz, hτdef]; push_cast; field_simp
  rw [h1, h2, h3, h4]
  have key : Real.exp (-θ ^ 2 / (2 * t)) *
      ∑' n : ℤ, Real.exp (-2 * Real.pi * n * (-θ / t) - Real.pi * (n : ℝ) ^ 2 * (2 * Real.pi / t))
      = gaussSum t θ := by
    rw [← tsum_mul_left]
    unfold gaussSum
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [← Real.exp_add]
    simp only [Equiv.neg_apply, Int.cast_neg]
    congr 1
    field_simp
    ring
  unfold jacobiTheta₂
  simp_rw [term_imag]
  have hB : (∑' n : ℤ, ((Real.exp (-2 * Real.pi * n * (-θ / t) - Real.pi * (n : ℝ) ^ 2 * (2 * Real.pi / t)) : ℝ) : ℂ))
      = ((∑' n : ℤ, Real.exp (-2 * Real.pi * n * (-θ / t) - Real.pi * (n : ℝ) ^ 2 * (2 * Real.pi / t)) : ℝ) : ℂ) :=
    (Complex.ofReal_tsum _).symm
  rw [hB]
  have hc : ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((t / (2 * Real.pi)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  rw [hc]
  have hsq : Real.sqrt (2 * Real.pi / t) = 1 / (t / (2 * Real.pi)) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← one_div_rpow_aux _ (by positivity)]
    congr 1; field_simp
  rw [hsq, ← key]
  have hne : (t / (2 * Real.pi)) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring


theorem summable_gauss (t θ : ℝ) (ht : 0 < t) :
    Summable fun k : ℤ => Real.exp (-(θ + 2 * Real.pi * k) ^ 2 / (2 * t)) := by
  have hpi := Real.pi_pos
  have hτ : 0 < (((2 * Real.pi / t : ℝ) : ℂ) * I).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have : 0 < 2 * Real.pi / t := by positivity
    linarith
  have hs := (summable_jacobiTheta₂_term_iff (((-θ / t : ℝ) : ℂ) * I) _).2 hτ
  have hs' : Summable fun n : ℤ => Real.exp (-2 * Real.pi * n * (-θ / t) - Real.pi * (n : ℝ) ^ 2 * (2 * Real.pi / t)) := by
    have := hs
    simp_rw [term_imag] at this
    exact Complex.summable_ofReal.1 this
  have h2 := (hs'.mul_left (Real.exp (-θ ^ 2 / (2 * t))))
  rw [← (Equiv.neg ℤ).summable_iff] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp, Equiv.neg_apply, Int.cast_neg]
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

theorem sq_le_sq_shift (θ : ℝ) (hθ : |θ| ≤ Real.pi) (k : ℤ) : θ ^ 2 ≤ (θ + 2 * Real.pi * k) ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    nlinarith [mul_nonneg hpi.le (by linarith : (0:ℝ) ≤ -(k:ℝ) - 1), mul_pos hpi hpi]
  · subst hk; simp
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_nonneg hpi.le (by linarith : (0:ℝ) ≤ (k:ℝ) - 1), mul_pos hpi hpi]

/-- **Gauss, U(1), real form.** For `t > 0`, `|θ| ≤ π`: `p_t(θ) e^{θ²/8t} ≤ 2 p_{4t}(θ)`. -/
theorem gauss_u1 (t θ : ℝ) (ht : 0 < t) (hθ : |θ| ≤ Real.pi) :
    thetaSide t θ * Real.exp (θ ^ 2 / (8 * t)) ≤ 2 * thetaSide (4 * t) θ := by
  have hpi := Real.pi_pos
  rw [poisson t θ ht, poisson (4 * t) θ (by positivity)]
  have hs : Real.sqrt (2 * Real.pi / t) = 2 * Real.sqrt (2 * Real.pi / (4 * t)) := by
    have : 2 * Real.pi / t = 2 ^ 2 * (2 * Real.pi / (4 * t)) := by field_simp; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hs]
  have hS := summable_gauss t θ ht
  have hS4 := summable_gauss (4 * t) θ (by positivity)
  have hle : gaussSum t θ * Real.exp (θ ^ 2 / (8 * t)) ≤ gaussSum (4 * t) θ := by
    unfold gaussSum
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun k => ?_) (hS.mul_right _) hS4
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := sq_le_sq_shift θ hθ k
    have e : (-(θ + 2 * Real.pi * k) ^ 2 / (2 * t) + θ ^ 2 / (8 * t)) - (-(θ + 2 * Real.pi * k) ^ 2 / (2 * (4 * t)))
        = (θ ^ 2 - 3 * (θ + 2 * Real.pi * k) ^ 2) / (8 * t) := by field_simp; ring
    have e2 : (θ ^ 2 - 3 * (θ + 2 * Real.pi * k) ^ 2) / (8 * t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (θ + 2 * Real.pi * k)]) (by positivity)
    linarith
  have hnn : 0 ≤ Real.sqrt (2 * Real.pi / (4 * t)) := Real.sqrt_nonneg _
  calc 2 * Real.sqrt (2 * Real.pi / (4 * t)) * gaussSum t θ * Real.exp (θ ^ 2 / (8 * t))
      = 2 * Real.sqrt (2 * Real.pi / (4 * t)) * (gaussSum t θ * Real.exp (θ ^ 2 / (8 * t))) := by ring
    _ ≤ 2 * Real.sqrt (2 * Real.pi / (4 * t)) * gaussSum (4 * t) θ := by gcongr
    _ = _ := by ring


/-- The angle distance on `U(1)`: `|arg z|`. -/
noncomputable def dist1 (z : Circle) : ℝ := |Complex.arg (z : ℂ)|

theorem U1_p_eq (t : ℝ) (z : Circle) : U1.p t z = thetaSide t (Complex.arg (z : ℂ)) := by
  unfold U1 thetaSide
  refine tsum_congr fun n => ?_
  have hz : (z : ℂ) = cexp ((Complex.arg (z : ℂ) : ℂ) * I) := by
    have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
    exact this.symm
  generalize Complex.arg (z : ℂ) = θ at hz ⊢
  rw [hz, ← Complex.exp_int_mul]
  congr 1
  rw [show (n : ℂ) * ((θ : ℂ) * I) = (((n * θ : ℝ)) : ℂ) * I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

/-- **Gauss for `U(1)`**: for `t > 0`, `p_t(g) e^{d(g)²/8t} ≤ 2 p_{4t}(g)`. -/
theorem gauss_U1 (t : ℝ) (ht : 0 < t) (z : Circle) :
    U1.p t z * Real.exp (dist1 z ^ 2 / (8 * t)) ≤ 2 * U1.p (4 * t) z := by
  rw [U1_p_eq, U1_p_eq]
  have := gauss_u1 t (Complex.arg (z : ℂ)) ht (Complex.abs_arg_le_pi _)
  simpa [dist1, sq_abs] using this


/-- The angle distance on `SU(2)` = unit quaternions: `g = exp(X)`, `|X| = r = 2 arccos (Re g) ∈ [0, 2π]`
(basis `−iσ_a/2`, so the antipode `−1` is at distance `2π`). -/
noncomputable def dist2 (g : S3) : ℝ := 2 * Real.arccos ((S3.val g).re)

/-- The SU(2) analogue of `gauss_U1`: for `0 < t ≤ 1/4`, `p_t(g) e^{d(g)²/8t} ≤ C p_{4t}(g)`.
Stated here as a `Prop`; it is PROVED (with `C = 128`) as `UVLean.GaussSU2_true` in `SU2Final.lean`. -/
def GaussSU2 : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 4 → ∀ g : S3,
    SU2.p t g * Real.exp (dist2 g ^ 2 / (8 * t)) ≤ C * SU2.p (4 * t) g

end UVLean.Gauss
