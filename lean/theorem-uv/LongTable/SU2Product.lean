/- The product formula ∫ χ_n(a h b h⁻¹) dh = χ_n(a) χ_n(b)/n on SU(2).
   Part A: the real-analysis identity. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import LongTable.SU2Moments

open MeasureTheory TopologicalSpace Set Filter Topology Polynomial.Chebyshev

namespace UVLean
namespace SU2k

/-- `U_n` evaluated. -/
noncomputable def Un (n : ℕ) (y : ℝ) : ℝ := (U ℝ (n : ℤ)).eval y

theorem Un_cos (n : ℕ) (θ : ℝ) : Un n (Real.cos θ) * Real.sin θ = Real.sin (((n : ℝ) + 1) * θ) := by
  have := U_real_cos θ (n : ℤ)
  rw [Un]; exact_mod_cast this

theorem hasDerivAt_T (n : ℕ) (y : ℝ) :
    HasDerivAt (fun y => (T ℝ ((n + 1 : ℕ) : ℤ)).eval y / ((n : ℝ) + 1)) (Un n y) y := by
  have h := Polynomial.hasDerivAt (T ℝ ((n + 1 : ℕ) : ℤ)) y
  have hd := T_derivative_eq_U (R := ℝ) ((n + 1 : ℕ) : ℤ)
  have h2 : (T ℝ ((n + 1 : ℕ) : ℤ)).derivative.eval y = ((n : ℝ) + 1) * Un n y := by
    rw [hd]; simp [Un]
  rw [h2] at h
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have := h.div_const ((n : ℝ) + 1)
  rwa [mul_div_cancel_left₀ _ hne] at this

theorem int_Un (n : ℕ) (p q : ℝ) :
    ∫ y in p..q, Un n y = ((T ℝ ((n + 1 : ℕ) : ℤ)).eval q - (T ℝ ((n + 1 : ℕ) : ℤ)).eval p) / ((n : ℝ) + 1) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_T n y)]
  · ring
  · exact ((U ℝ (n : ℤ)).continuous).intervalIntegrable _ _


theorem trig_int (n : ℕ) (θ φ : ℝ) (h1 : 0 < θ) (h2 : θ < Real.pi) (h3 : 0 < φ) (h4 : φ < Real.pi) :
    (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, Un n (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ * x) =
      Un n (Real.cos θ) * Un n (Real.cos φ) / ((n : ℝ) + 1) := by
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h1 h2
  have hsφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h3 h4
  have hr : 0 < Real.sin θ * Real.sin φ := mul_pos hsθ hsφ
  rw [intervalIntegral.integral_comp_add_mul (fun y => Un n y) hr.ne', int_Un]
  have hm : Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ * (-1) = Real.cos (θ + φ) := by
    rw [Real.cos_add]; ring
  have hp : Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ * 1 = Real.cos (θ - φ) := by
    rw [Real.cos_sub]; ring
  rw [hm, hp]
  have e1 := T_real_cos (θ - φ) ((n + 1 : ℕ) : ℤ)
  have e2 := T_real_cos (θ + φ) ((n + 1 : ℕ) : ℤ)
  simp only [Int.cast_natCast] at e1 e2
  rw [e1, e2]
  have u1 := Un_cos n θ
  have u2 := Un_cos n φ
  have hd : Real.cos (((n + 1 : ℕ) : ℝ) * (θ - φ)) - Real.cos (((n + 1 : ℕ) : ℝ) * (θ + φ)) =
      2 * Real.sin (((n : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * φ) := by
    have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [this, mul_sub, mul_add, Real.cos_sub, Real.cos_add]; ring
  rw [smul_eq_mul, hd]
  have hUθ : Un n (Real.cos θ) = Real.sin (((n : ℝ) + 1) * θ) / Real.sin θ := by
    field_simp; exact u1
  have hUφ : Un n (Real.cos φ) = Real.sin (((n : ℝ) + 1) * φ) / Real.sin φ := by
    field_simp; exact u2
  rw [hUθ, hUφ]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp


/-! ### Geometry -/

def im (q : Quaternion ℝ) : Quaternion ℝ := ⟨0, q.imI, q.imJ, q.imK⟩

theorem decomp (q : Quaternion ℝ) : q = q.re • (1 : Quaternion ℝ) + im q := by
  ext <;> simp [im]

theorem ip_symm (x y : Quaternion ℝ) : ip x y = ip y x := by simp [ip]; ring

theorem ip_im_left (x y : Quaternion ℝ) : ip (im x) y = ip x y := by simp [ip, im]

theorem ip_add_real (x : Quaternion ℝ) (c : ℝ) (y : Quaternion ℝ) : ip x (c • (1 : Quaternion ℝ) + y) = ip x y := by
  simp [ip]

theorem cj_real (h : S3) (c : ℝ) : cj h (c • (1 : Quaternion ℝ)) = c • (1 : Quaternion ℝ) := by
  have : cj h (1 : Quaternion ℝ) = 1 := by rw [cj, mul_one, mul_star_val]
  rw [cj_smul, this]

theorem ip_cj_im (x : Quaternion ℝ) (h : S3) (q : Quaternion ℝ) : ip x (cj h q) = ip x (cj h (im q)) := by
  conv_lhs => rw [decomp q]
  rw [cj_add, cj_real, ip_add_real]

theorem ip_self_val (g : S3) : ip (S3.val g) (S3.val g) = 1 - (S3.val g).re ^ 2 := by
  have := normSq_val g
  simp [ip]; nlinarith [this]


theorem ip_im_right (x y : Quaternion ℝ) : ip x (im y) = ip x y := by rw [ip_symm, ip_im_left, ip_symm]

theorem re_conj_prod (a b h : S3) :
    (S3.val (a * h * b * h⁻¹)).re = (S3.val a).re * (S3.val b).re - ip (S3.val a) (cj h (S3.val b)) := by
  have e : S3.val (a * h * b * h⁻¹) = S3.val a * cj h (S3.val b) := by
    simp only [val_mul, val_inv, cj]; simp only [mul_assoc]
  rw [e, Quaternion.re_mul, re_cj]
  simp [ip]; ring

theorem ip_im_self (q : Quaternion ℝ) : ip (im q) (im q) = ip q q := by simp [ip, im]

theorem unit_im (q : Quaternion ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hq : ip q q = ρ ^ 2) :
    (ρ⁻¹ • im q).re = 0 ∧ ip (ρ⁻¹ • im q) (ρ⁻¹ • im q) = 1 ∧ im q = ρ • (ρ⁻¹ • im q) := by
  refine ⟨by simp [im], ?_, by rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]⟩
  have : ip (ρ⁻¹ • im q) (ρ⁻¹ • im q) = ρ⁻¹ * ρ⁻¹ * ip (im q) (im q) := by
    simp [ip]; ring
  rw [this, ip_im_self, hq]; field_simp

/-- The product formula, nondegenerate case. -/
theorem product_nd (n : ℕ) (a b : S3) (ha : (S3.val a).re ^ 2 < 1) (hb : (S3.val b).re ^ 2 < 1) :
    ∫ h, Un n (S3.val (a * h * b * h⁻¹)).re ∂(haarP S3) =
      Un n (S3.val a).re * Un n (S3.val b).re / ((n : ℝ) + 1) := by
  set α := (S3.val a).re with hα
  set β := (S3.val b).re with hβ
  have hia : ip (S3.val a) (S3.val a) = 1 - α ^ 2 := ip_self_val a
  have hib : ip (S3.val b) (S3.val b) = 1 - β ^ 2 := ip_self_val b
  set ρa := Real.sqrt (1 - α ^ 2) with hρa
  set ρb := Real.sqrt (1 - β ^ 2) with hρb
  have hρa0 : 0 < ρa := Real.sqrt_pos.2 (by linarith)
  have hρb0 : 0 < ρb := Real.sqrt_pos.2 (by linarith)
  obtain ⟨ua0, ua1, ua2⟩ := unit_im (S3.val a) ρa hρa0 (by rw [hia, hρa, Real.sq_sqrt (by linarith)])
  obtain ⟨ub0, ub1, ub2⟩ := unit_im (S3.val b) ρb hρb0 (by rw [hib, hρb, Real.sq_sqrt (by linarith)])
  obtain ⟨k, hk⟩ := exists_cj_qi _ ub0 ub1
  set ua := ρa⁻¹ • im (S3.val a)
  have key : ∀ h : S3, (S3.val (a * h * b * h⁻¹)).re =
      α * β - ρa * ρb * ip (cj (h * k) qi) ua := by
    intro h
    rw [re_conj_prod, ip_cj_im, ub2, ← hk, cj_smul, ← cj_mul, ip_smul_right]
    have : ip (S3.val a) (cj (h * k) qi) = ρa * ip (cj (h * k) qi) ua := by
      rw [ip_symm, ← ip_im_right, ua2, ip_smul_right]
    rw [this]; ring
  simp_rw [key]
  have hr := integral_mul_right_eq_self (μ := haarP S3)
    (fun h : S3 => Un n (α * β - ρa * ρb * ip (cj h qi) ua)) k
  rw [hr]
  have hq := int_poly ((U ℝ (n : ℤ)).comp (Polynomial.C (α * β) - Polynomial.C (ρa * ρb) * Polynomial.X))
    ua ua0 ua1
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X] at hq
  have hq' : ∫ h, Un n (α * β - ρa * ρb * ip (cj h qi) ua) ∂(haarP S3) =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, Un n (α * β - ρa * ρb * x) := hq
  rw [hq']
  have hneg : ∫ x in (-1 : ℝ)..1, Un n (α * β - ρa * ρb * x) =
      ∫ x in (-1 : ℝ)..1, Un n (α * β + ρa * ρb * x) := by
    have := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun x => Un n (α * β + ρa * ρb * x))
    simp only [mul_neg, ← sub_eq_add_neg, neg_neg] at this
    exact this
  rw [hneg]
  have hαl : -1 < α := by nlinarith
  have hαu : α < 1 := by nlinarith
  have hβl : -1 < β := by nlinarith
  have hβu : β < 1 := by nlinarith
  have hθ := trig_int n (Real.arccos α) (Real.arccos β) (Real.arccos_pos.2 hαu) (Real.arccos_lt_pi.2 hαl)
    (Real.arccos_pos.2 hβu) (Real.arccos_lt_pi.2 hβl)
  rw [Real.cos_arccos hαl.le hαu.le, Real.cos_arccos hβl.le hβu.le, Real.sin_arccos, Real.sin_arccos] at hθ
  exact hθ


theorem Un_neg (n : ℕ) (x : ℝ) : Un n (-x) = (-1 : ℝ) ^ n * Un n x := by
  unfold Un
  rw [U_eval_neg (R := ℝ) n x]
  have := Int.cast_negOnePow_natCast ℝ n
  simp only [Int.cast_negOnePow] at this ⊢
  rw [← this]

theorem Un_one (n : ℕ) : Un n 1 = (n : ℝ) + 1 := by
  unfold Un; rw [U_eval_one]; simp


theorem im_zero_of (q : Quaternion ℝ) (h : ip q q = 0) : im q = 0 := by
  have h1 : q.imI = 0 := by simp [ip] at h; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have h2 : q.imJ = 0 := by simp [ip] at h; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have h3 : q.imK = 0 := by simp [ip] at h; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  ext <;> simp [im, h1, h2, h3]

theorem deg_eps (n : ℕ) (ε x : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Un n (ε * x) * ((n : ℝ) + 1) = Un n ε * Un n x := by
  rcases hε with rfl | rfl
  · simp [Un_one]; ring
  · have h1 : ((-1 : ℝ)) * x = -x := by ring
    rw [h1, Un_neg, Un_neg, Un_one]; ring

theorem product (n : ℕ) (a b : S3) :
    ∫ h, Un n (S3.val (a * h * b * h⁻¹)).re ∂(haarP S3) =
      Un n (S3.val a).re * Un n (S3.val b).re / ((n : ℝ) + 1) := by
  by_cases ha : (S3.val a).re ^ 2 < 1
  · by_cases hb : (S3.val b).re ^ 2 < 1
    · exact product_nd n a b ha hb
    · have hb1 : (S3.val b).re ^ 2 = 1 := by
        have := normSq_val b; nlinarith [sq_nonneg (S3.val b).imI, sq_nonneg (S3.val b).imJ, sq_nonneg (S3.val b).imK]
      have hip : ip (S3.val b) (S3.val b) = 0 := by rw [ip_self_val, hb1]; ring
      have hz := im_zero_of _ hip
      have : ∀ h : S3, (S3.val (a * h * b * h⁻¹)).re = (S3.val a).re * (S3.val b).re := by
        intro h
        rw [re_conj_prod, ip_cj_im, hz]
        have : cj h (0 : Quaternion ℝ) = 0 := by simp [cj]
        rw [this]; simp [ip]
      simp_rw [this]
      simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      have hε : (S3.val b).re = 1 ∨ (S3.val b).re = -1 := by
        have hm : ((S3.val b).re - 1) * ((S3.val b).re + 1) = 0 := by nlinarith
        rcases mul_eq_zero.1 hm with h | h
        · left; linarith
        · right; linarith
      have := deg_eps n (S3.val b).re (S3.val a).re hε
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [mul_comm (S3.val a).re]
      field_simp; linear_combination this
  · have ha1 : (S3.val a).re ^ 2 = 1 := by
      have := normSq_val a; nlinarith [sq_nonneg (S3.val a).imI, sq_nonneg (S3.val a).imJ, sq_nonneg (S3.val a).imK]
    have hip : ip (S3.val a) (S3.val a) = 0 := by rw [ip_self_val, ha1]; ring
    have hz := im_zero_of _ hip
    have : ∀ h : S3, (S3.val (a * h * b * h⁻¹)).re = (S3.val a).re * (S3.val b).re := by
      intro h
      rw [re_conj_prod]
      have : ip (S3.val a) (cj h (S3.val b)) = 0 := by
        rw [← ip_im_left, hz]; simp [ip]
      rw [this]; ring
    simp_rw [this]
    simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    have hε : (S3.val a).re = 1 ∨ (S3.val a).re = -1 := by
      have hm : ((S3.val a).re - 1) * ((S3.val a).re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 hm with h | h
      · left; linarith
      · right; linarith
    have := deg_eps n (S3.val a).re (S3.val b).re hε
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp; linear_combination this

end SU2k
end UVLean

#print axioms UVLean.SU2k.product
