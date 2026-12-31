/- Session C, job C1 (part 4): `HeatFacts` for U(1) and SU(2).  No `sorry`. -/
import LongTable.GaussU1
import LongTable.GaussSU2Data
import LongTable.SU2Final
import LongTable.SU2Pos
import LongTable.Rp1
import LongTable.Rp2
import LongTable.Rp3
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.Complex.Angle

open Set Filter Topology InnerProductGeometry
open scoped Quaternion RealInnerProductSpace

namespace UVLean.Rp

open UVLean.Gauss

/-! ### Distances as angles -/

theorem angle_mulC (a x y : ℂ) (ha : ‖a‖ = 1) : angle (a * x) (a * y) = angle x y := by
  let f : ℂ →ₗᵢ[ℝ] ℂ := ⟨LinearMap.mulLeft ℝ a, fun z => by
    simp [LinearMap.mulLeft_apply, ha]⟩
  exact f.angle_map x y

theorem angle_mulL (a x y : ℍ) (ha : ‖a‖ = 1) : angle (a * x) (a * y) = angle x y := by
  let f : ℍ →ₗᵢ[ℝ] ℍ := ⟨LinearMap.mulLeft ℝ a, fun z => by
    simp [LinearMap.mulLeft_apply, ha]⟩
  exact f.angle_map x y

theorem angle_mulR (a x y : ℍ) (ha : ‖a‖ = 1) : angle (x * a) (y * a) = angle x y := by
  let f : ℍ →ₗᵢ[ℝ] ℍ := ⟨LinearMap.mulRight ℝ a, fun z => by
    simp [LinearMap.mulRight_apply, ha]⟩
  exact f.angle_map x y

theorem dist1_angle (z : Circle) : dist1 z = angle (1 : ℂ) (z : ℂ) := by
  rw [Complex.angle_one_left (Circle.coe_ne_zero z)]; rfl

theorem dist1_one : dist1 1 = 0 := by simp [dist1]

theorem dist1_inv (z : Circle) : dist1 z⁻¹ = dist1 z := by
  rw [dist1_angle, dist1_angle]
  have h := angle_mulC (z : ℂ) 1 ((z⁻¹ : Circle) : ℂ) (Circle.norm_coe z)
  have e : (z : ℂ) * ((z⁻¹ : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  rw [mul_one, e, angle_comm] at h
  exact h.symm

theorem dist1_mul (g h : Circle) : dist1 (g * h) ≤ dist1 g + dist1 h := by
  rw [dist1_angle, dist1_angle, dist1_angle]
  refine (angle_le_angle_add_angle (1 : ℂ) (g : ℂ) ((g * h : Circle) : ℂ)).trans (le_of_eq ?_)
  have e := angle_mulC (g : ℂ) 1 (h : ℂ) (Circle.norm_coe g)
  rw [mul_one] at e
  rw [Circle.coe_mul, e]

theorem dist2_angle (g : S3) : dist2 g = 2 * angle (1 : ℍ) (S3.val g) := by
  unfold dist2 angle
  rw [Quaternion.inner_def, one_mul, Quaternion.re_star, norm_one, S3.norm_val, mul_one, div_one]

theorem val_one : S3.val 1 = 1 := rfl
theorem val_mul (g h : S3) : S3.val (g * h) = S3.val g * S3.val h := rfl

theorem val_mul_inv (g : S3) : S3.val g * S3.val g⁻¹ = 1 := by
  rw [← val_mul, mul_inv_cancel, val_one]

theorem dist2_one : dist2 1 = 0 := by
  unfold dist2; rw [val_one, Quaternion.re_one, Real.arccos_one, mul_zero]

theorem dist2_inv (g : S3) : dist2 g⁻¹ = dist2 g := by
  rw [dist2_angle, dist2_angle]
  have h := angle_mulL (S3.val g) 1 (S3.val g⁻¹) (S3.norm_val g)
  rw [mul_one, val_mul_inv, angle_comm] at h
  rw [← h]

theorem dist2_mul (g h : S3) : dist2 (g * h) ≤ dist2 g + dist2 h := by
  rw [dist2_angle, dist2_angle, dist2_angle, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (angle_le_angle_add_angle (1 : ℍ) (S3.val g) (S3.val (g * h))).trans (le_of_eq ?_)
  have e := angle_mulL (S3.val g) 1 (S3.val h) (S3.norm_val g)
  rw [mul_one] at e
  rw [val_mul, e]

theorem dist2_conj (g h : S3) : dist2 (h * g * h⁻¹) = dist2 g := by
  rw [dist2_angle, dist2_angle]
  congr 1
  have h1 := angle_mulR (S3.val h) 1 (S3.val (h * g * h⁻¹)) (S3.norm_val h)
  have e1 : S3.val (h * g * h⁻¹) * S3.val h = S3.val h * S3.val g := by
    rw [← val_mul, ← val_mul, inv_mul_cancel_right]
  rw [one_mul, e1] at h1
  have h2 := angle_mulL (S3.val h) 1 (S3.val g) (S3.norm_val h)
  rw [mul_one] at h2
  rw [← h1, h2]

/-! ### U(1) -/

theorem thetaSide_abs (t θ : ℝ) : thetaSide t |θ| = thetaSide t θ := by
  rcases abs_choice θ with h | h
  · rw [h]
  · rw [h]; unfold thetaSide
    exact tsum_congr fun n => by rw [mul_neg, Real.cos_neg]

theorem U1_p_gauss {t : ℝ} (ht : 0 < t) (z : Circle) :
    U1.p t z = Real.sqrt (2 * Real.pi / t) * gaussSum t (dist1 z) := by
  rw [U1_p_eq, ← thetaSide_abs, poisson t _ ht]; rfl

theorem dist1_mem (z : Circle) : dist1 z ∈ Icc 0 Real.pi :=
  ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩

theorem sqrt_pos2 {t : ℝ} (ht : 0 < t) : 0 < Real.sqrt (2 * Real.pi / t) := by
  have := Real.pi_pos
  exact Real.sqrt_pos.2 (by positivity)

theorem rpow_neg_half {t : ℝ} (ht : 0 < t) : t ^ (-((1 : ℕ) : ℝ) / 2) = (Real.sqrt t)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]; congr 1; push_cast; ring

/-- **Job C1 for U(1).** -/
theorem heatFacts_U1 : HeatFacts U1 dist1 1 := by
  refine heatFacts_of U1k.kernelFacts_U1 cont_dist1 (fun z => abs_nonneg _) dist1_one dist1_inv
    (fun g h => by rw [mul_comm h g, mul_inv_cancel_right]) dist1_mul
    ⟨2, two_pos, fun t ht _ g => gauss_U1 t ht g⟩ ⟨Bc, Bc_nonneg, ?_⟩ ⟨Bc, Bc_nonneg, ?_⟩ ?_
  · intro t ht ht4 g g' h1 h2
    have h := log_gauss_near ht ht4 (x := dist1 g) (y := dist1 g') ⟨abs_nonneg _, h1⟩
      ⟨abs_nonneg _, h2⟩
    rw [U1_p_gauss ht, U1_p_gauss ht,
      Real.log_mul (sqrt_pos2 ht).ne' (gaussSum_pos ht _).ne',
      Real.log_mul (sqrt_pos2 ht).ne' (gaussSum_pos ht _).ne']
    refine le_of_eq_of_le (congrArg abs ?_) h
    ring
  · intro t ht ht4 g g'
    have h := log_gauss_lip ht ht4 (dist1_mem g) (dist1_mem g')
    rw [U1_p_gauss ht, U1_p_gauss ht,
      Real.log_mul (sqrt_pos2 ht).ne' (gaussSum_pos ht _).ne',
      Real.log_mul (sqrt_pos2 ht).ne' (gaussSum_pos ht _).ne', add_sub_add_left_eq_sub]
    exact h
  · have hpi := Real.pi_gt_three
    have hs1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.one_le_sqrt]; linarith
    set C := Real.sqrt (2 * Real.pi) * Bc + 1 with hC
    have hB := Bc_pos
    have hC1 : 1 ≤ C := le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) hB.le)
    refine ⟨C, lt_of_lt_of_le one_pos hC1, fun t ht ht4 => ?_⟩
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have e : U1.p t 1 = Real.sqrt (2 * Real.pi) * gaussSum t 0 * (Real.sqrt t)⁻¹ := by
      rw [U1_p_gauss ht, dist1_one, Real.sqrt_div' _ ht.le]; ring
    have g1 := one_le_gaussSum_zero ht
    have g2 := gaussSum_zero_le ht ht4
    rw [rpow_neg_half ht, e, div_eq_mul_inv, mul_comm (Real.sqrt t)⁻¹ C⁻¹]
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hst.le)
      exact (inv_le_one_of_one_le₀ hC1).trans (one_le_mul_of_one_le_of_one_le hs1 g1)
    · refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hst.le)
      exact (mul_le_mul_of_nonneg_left g2 (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right
        zero_le_one)

/-! ### SU(2): the product formula -/

noncomputable def Sq (q x : ℝ) : ℝ := ∑' n, an q n / fn q n x

section Product
variable {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
include hq hq1

theorem div_fn_le (n : ℕ) (x : ℝ) : an q n / fn q n x ≤ an q n / (1 - q) ^ 2 := by
  have h1 : (1 - q) ^ 2 ≤ fn q n x := by
    refine le_trans ?_ (one_sub_sq_le_fn hq n x)
    exact pow_le_pow_left₀ (by linarith) (by linarith [an_le hq hq1 n]) 2
  exact div_le_div_of_nonneg_left (an_pos hq n).le (pow_pos (by linarith) 2) h1

theorem summable_Sq (x : ℝ) : Summable fun n => an q n / fn q n x :=
  Summable.of_nonneg_of_le (fun n => (div_pos (an_pos hq n) (fn_pos hq hq1 n x)).le)
    (fun n => div_fn_le hq hq1 n x) ((summable_an hq hq1).div_const _)

theorem Sq_pos (x : ℝ) : 0 < Sq q x :=
  (summable_Sq hq hq1 x).tsum_pos (fun n => (div_pos (an_pos hq n) (fn_pos hq hq1 n x)).le) 0
    (div_pos (an_pos hq 0) (fn_pos hq hq1 0 x))

theorem cont_Sq : Continuous (Sq q) := by
  refine continuous_tsum (u := fun n => an q n / (1 - q) ^ 2) (fun n => ?_)
    ((summable_an hq hq1).div_const _) (fun n x => ?_)
  · refine continuous_const.div ?_ (fun x => (fn_pos hq hq1 n x).ne')
    unfold fn; fun_prop
  · rw [Real.norm_eq_abs, abs_of_pos (div_pos (an_pos hq n) (fn_pos hq hq1 n x))]
    exact div_fn_le hq hq1 n x

omit hq hq1 in
theorem hasDerivAt_fn (q : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fn q n) (-(2 * an q n * Real.sin x)) x := by
  have h := (((Real.hasDerivAt_cos x).const_mul (2 * an q n)).const_add 1).add_const (an q n ^ 2)
  exact h.congr_deriv (by ring)

theorem abs_dlog_le (n : ℕ) (x : ℝ) :
    |2 * an q n * Real.sin x / fn q n x| ≤ 2 * an q n / (1 - q) ^ 2 := by
  have h1 : (1 - q) ^ 2 ≤ fn q n x := by
    refine le_trans ?_ (one_sub_sq_le_fn hq n x)
    exact pow_le_pow_left₀ (by linarith) (by linarith [an_le hq hq1 n]) 2
  have h0 := (an_pos hq n).le
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * an q n),
    abs_of_pos (fn_pos hq hq1 n x)]
  exact div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
    (pow_pos (by linarith) 2) h1

theorem hasDerivAt_Lq (x : ℝ) :
    HasDerivAt (Lq q) (∑' n, -(2 * an q n * Real.sin x / fn q n x)) x := by
  refine hasDerivAt_tsum (u := fun n => 2 * an q n / (1 - q) ^ 2)
    (((summable_an hq hq1).mul_left 2).div_const _)
    (g := fun n y => Real.log (fn q n y))
    (g' := fun n y => -(2 * an q n * Real.sin y / fn q n y)) (y₀ := 0)
    (fun n y => ?_) (fun n y => ?_) (summable_logfn hq hq1 0) x
  · exact ((hasDerivAt_fn q n y).log (fn_pos hq hq1 n y).ne').congr_deriv (by ring)
  · rw [Real.norm_eq_abs, abs_neg]; exact abs_dlog_le hq hq1 n y

omit hq hq1 in
theorem abs_thq_dterm (hq : 0 < q) (m : ℤ) (x : ℝ) :
    |q ^ (m.natAbs ^ 2) * ((m : ℝ) * Real.sin (m * x))| ≤ (m.natAbs : ℝ) ^ 1 * q ^ (m.natAbs ^ 2) := by
  rw [abs_mul, abs_of_pos (pow_pos hq _), abs_mul, pow_one, mul_comm _ (q ^ _)]
  have e : |(m : ℝ)| = (m.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (Real.abs_sin_le_one _)) (pow_pos hq _).le

theorem summable_mq : Summable fun m : ℤ => (m.natAbs : ℝ) ^ 1 * q ^ (m.natAbs ^ 2) := by
  have h : Summable fun n : ℕ => (n : ℝ) ^ 1 * q ^ (n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (pow_nonneg hq.le _))
      (fun n => ?_) (summable_pow_mul_geometric_of_norm_lt_one 1 (r := q)
        (by rwa [Real.norm_eq_abs, abs_of_pos hq]))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq1.le
      (Nat.le_self_pow two_ne_zero n)) (by positivity)
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

theorem summable_thq (x : ℝ) : Summable fun m : ℤ => q ^ (m.natAbs ^ 2) * Real.cos (m * x) := by
  refine Summable.of_norm_bounded (summable_qabs hq hq1) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hq _)]
  exact (mul_le_of_le_one_right (pow_pos hq _).le (Real.abs_cos_le_one _)).trans
    (pow_le_pow_of_le_one hq.le hq1.le (Nat.le_self_pow two_ne_zero _))

theorem hasDerivAt_thq (x : ℝ) :
    HasDerivAt (thq q) (∑' m : ℤ, -(q ^ (m.natAbs ^ 2) * ((m : ℝ) * Real.sin (m * x)))) x := by
  refine hasDerivAt_tsum (summable_mq hq hq1)
    (g := fun (m : ℤ) y => q ^ (m.natAbs ^ 2) * Real.cos (m * y))
    (g' := fun (m : ℤ) y => -(q ^ (m.natAbs ^ 2) * ((m : ℝ) * Real.sin (m * y)))) (y₀ := 0)
    (fun m y => ?_) (fun m y => ?_) (summable_thq hq hq1 0) x
  · have h := (((hasDerivAt_id y).const_mul (m : ℝ)).cos).const_mul (q ^ (m.natAbs ^ 2))
    exact h.congr_deriv (by simp only [id_eq]; ring)
  · rw [Real.norm_eq_abs, abs_neg]; exact abs_thq_dterm hq m y

theorem cont_thq : Continuous (thq q) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_thq hq hq1 x).continuousAt

/-- `θ'/θ = -∑ 2 a_n sin x / f_n`, in the form used. -/
theorem deriv_thq_eq (x : ℝ) (h0 : thq q 0 ≠ 0) :
    ∑' m : ℤ, -(q ^ (m.natAbs ^ 2) * ((m : ℝ) * Real.sin (m * x)))
      = thq q x * (-(2 * Real.sin x * Sq q x)) := by
  have key : thq q = fun y => thq q 0 / Real.exp (Lq q 0) * Real.exp (Lq q y) := by
    funext y
    have h := thq_mul_exp hq hq1 y 0
    have he := (Real.exp_pos (Lq q 0)).ne'
    field_simp
    linear_combination h
  have h1 := ((hasDerivAt_Lq hq hq1 x).exp).const_mul (thq q 0 / Real.exp (Lq q 0))
  rw [← key] at h1
  rw [(hasDerivAt_thq hq hq1 x).unique h1]
  have e : (∑' n, -(2 * an q n * Real.sin x / fn q n x)) = -(2 * Real.sin x * Sq q x) := by
    unfold Sq
    rw [tsum_neg, ← tsum_mul_left]
    exact congrArg Neg.neg (tsum_congr fun n => by ring)
  rw [e]
  have := congrFun key x
  rw [← mul_assoc, ← this]

end Product

/-! ### SU(2): the facts -/

noncomputable def qt (t : ℝ) : ℝ := Real.exp (-t / 8)

theorem qt_pos (t : ℝ) : 0 < qt t := Real.exp_pos _

theorem qt_lt_one {t : ℝ} (ht : 0 < t) : qt t < 1 := by
  unfold qt; rw [Real.exp_lt_one_iff]; linarith

theorem thq_qt (t x : ℝ) : thq (qt t) x = thetaSide (t / 4) x := by
  unfold thq thetaSide qt
  refine tsum_congr fun m => ?_
  rw [← Real.exp_nat_mul]
  congr 2
  have e : ((m.natAbs ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [e]; ring

theorem thq_qt_gauss {t : ℝ} (ht : 0 < t) (x : ℝ) :
    thq (qt t) x = Real.sqrt (2 * Real.pi / (t / 4)) * gaussSum (t / 4) x := by
  rw [thq_qt, poisson _ _ (by positivity)]

theorem thq_qt_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < thq (qt t) x := by
  rw [thq_qt_gauss ht]
  exact mul_pos (sqrt_pos2 (by positivity)) (gaussSum_pos (by positivity) _)

theorem SU2_p_sin {t : ℝ} (ht : 0 < t) {g : S3} {x : ℝ} (hg : (S3.val g).re = Real.cos x) :
    SU2.p t g * Real.sin x = Real.exp (t / 8) *
      ∑' n : ℕ, qt t ^ ((n + 1) ^ 2) * (((n : ℝ) + 1) * Real.sin (((n : ℝ) + 1) * x)) := by
  rw [SU2k.SU2_p_eq, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hU : SU2k.chi n g * Real.sin x = Real.sin (((n : ℝ) + 1) * x) := by
    have h := Polynomial.Chebyshev.U_real_cos x (n : ℤ)
    have e : SU2k.chi n g = (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval ((S3.val g).re) := rfl
    rw [e, hg, h]; push_cast; ring_nf
  have ha : SU2k.acoef t n = Real.exp (t / 8) * qt t ^ ((n + 1) ^ 2) * ((n : ℝ) + 1) := by
    unfold SU2k.acoef qt
    rw [← Real.exp_nat_mul, ← Real.exp_add, mul_comm ((n : ℝ) + 1)]
    congr 2; push_cast; ring
  rw [mul_assoc, hU, ha]; ring

theorem thq_dsum {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (x : ℝ) :
    ∑' m : ℤ, -(q ^ (m.natAbs ^ 2) * ((m : ℝ) * Real.sin (m * x)))
      = -(2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) * (((n : ℝ) + 1) * Real.sin (((n : ℝ) + 1) * x))) := by
  set h : ℤ → ℝ := fun m => q ^ (m.natAbs ^ 2) * ((m : ℝ) * Real.sin (m * x)) with hh
  have hs : Summable h := Summable.of_norm_bounded (summable_mq hq hq1)
    (fun m => by rw [Real.norm_eq_abs]; exact abs_thq_dterm hq m x)
  have h1 : Summable fun n : ℕ => h n := hs.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ => h (-((n : ℤ) + 1)) :=
    hs.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) fun a b e => by
      simpa using e
  have e1 : ∀ n : ℕ, h ((n + 1 : ℕ) : ℤ) =
      q ^ ((n + 1) ^ 2) * (((n : ℝ) + 1) * Real.sin (((n : ℝ) + 1) * x)) := by
    intro n; simp only [hh, Int.natAbs_natCast]; push_cast; ring_nf
  have e2 : ∀ n : ℕ, h (-((n : ℤ) + 1)) = h ((n + 1 : ℕ) : ℤ) := by
    intro n
    have eneg : ∀ m : ℤ, h (-m) = h m := by
      intro m
      simp only [hh, Int.natAbs_neg, Int.cast_neg, neg_mul, Real.sin_neg, mul_neg, neg_neg]
    rw [eneg]; push_cast; rfl
  have e0 : h ((0 : ℕ) : ℤ) = 0 := by simp [hh]
  have hsum : ∑' m, h m = 2 * ∑' n : ℕ, h ((n + 1 : ℕ) : ℤ) := by
    rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add, e0, zero_add, tsum_congr e2]
    ring
  rw [tsum_neg, hsum, tsum_congr e1]

/-- **Product formula.** `p_t = e^{t/8} θ(x) ∑ a_n / f_n(x)`, `x = arccos (Re g)`. -/
theorem SU2_p_prod {t : ℝ} (ht : 0 < t) (g : S3) :
    SU2.p t g = Real.exp (t / 8) * thq (qt t) (Real.arccos (S3.val g).re)
      * Sq (qt t) (Real.arccos (S3.val g).re) := by
  have hq := qt_pos t
  have hq1 := qt_lt_one ht
  set F : ℝ → ℝ := fun x => SU2.p t (SU2k.gam x) with hF
  set H : ℝ → ℝ := fun x => Real.exp (t / 8) * thq (qt t) x * Sq (qt t) x with hH
  have hre : ∀ x, (S3.val (SU2k.gam x)).re = Real.cos x := by
    intro x; rw [SU2k.val_gam, SU2k.gamq_re]
  have hio : EqOn F H (Ioo 0 Real.pi) := by
    intro x hx
    have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have h1 := SU2_p_sin ht (hre x)
    have h2 := deriv_thq_eq hq hq1 x (thq_qt_pos ht 0).ne'
    rw [thq_dsum hq hq1] at h2
    refine mul_right_cancel₀ hs.ne' ?_
    simp only [hF, hH]
    rw [h1]
    linear_combination (-(Real.exp (t / 8)) / 2) * h2
  have hFc : Continuous F := (SU2k.cont_pt ht).comp SU2k.cont_gam
  have hHc : Continuous H := (continuous_const.mul (cont_thq hq hq1)).mul (cont_Sq hq hq1)
  have hcl := hio.closure hFc hHc
  rw [closure_Ioo Real.pi_pos.ne] at hcl
  have hx : Real.arccos (S3.val g).re ∈ Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hb := abs_le.1 (SU2k.abs_re_le g)
  have e : SU2.p t g = F (Real.arccos (S3.val g).re) :=
    SU2k.p_eq_of_re (by rw [hre, Real.cos_arccos hb.1 hb.2])
  rw [e, hcl hx]

/-- Log-derivative bound for `Sq`, from a bound for each factor. -/
theorem log_Sq_lip {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {a b K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n, ∀ z ∈ Ioo a b, |2 * an q n * Real.sin z / fn q n z| ≤ K)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |Real.log (Sq q x) - Real.log (Sq q y)| ≤ K * |x - y| := by
  set D : ℝ → ℝ := fun z => ∑' n, an q n / fn q n z * (2 * an q n * Real.sin z / fn q n z) with hD
  have hder : ∀ z, HasDerivAt (Sq q) (D z) z := by
    intro z
    refine hasDerivAt_tsum (u := fun n => an q n / (1 - q) ^ 2 * (2 * q / (1 - q) ^ 2))
      (((summable_an hq hq1).div_const _).mul_right _)
      (g := fun n y => an q n / fn q n y)
      (g' := fun n y => an q n / fn q n y * (2 * an q n * Real.sin y / fn q n y)) (y₀ := 0)
      (fun n y => ?_) (fun n y => ?_) (summable_Sq hq hq1 0) z
    · have h1 := (hasDerivAt_const y (an q n)).div (hasDerivAt_fn q n y) (fn_pos hq hq1 n y).ne'
      refine h1.congr_deriv ?_
      have := (fn_pos hq hq1 n y).ne'
      field_simp
      ring
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (an_pos hq n) (fn_pos hq hq1 n y))]
      refine mul_le_mul (div_fn_le hq hq1 n y) ((abs_dlog_le hq hq1 n y).trans ?_)
        (abs_nonneg _) (div_nonneg (an_pos hq n).le (sq_nonneg _))
      have := an_le hq hq1 n
      gcongr
  refine lip_Icc (f' := fun z => D z / Sq q z)
    ((cont_Sq hq hq1).continuousOn.log fun z _ => (Sq_pos hq hq1 z).ne')
    (fun z _ => (hder z).log (Sq_pos hq hq1 z).ne') (fun z hz => ?_) hx hy
  have hS := Sq_pos hq hq1 z
  rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
  have h1 : ‖D z‖ ≤ K * Sq q z := by
    refine tsum_of_norm_bounded ((summable_Sq hq hq1 z).hasSum.mul_left K) fun n => ?_
    have hp := div_pos (an_pos hq n) (fn_pos hq hq1 n z)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, mul_comm K]
    exact mul_le_mul_of_nonneg_left (h n z hz) hp.le
  rwa [Real.norm_eq_abs] at h1

/-- The ratio is at most `1` for `z ≤ π/2`. -/
theorem ratio_near {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) :
    |2 * an q n * Real.sin z / fn q n z| ≤ 1 := by
  have hpi := Real.pi_gt_three
  have hs : 0 ≤ Real.sin z :=
    Real.sin_nonneg_of_nonneg_of_le_pi hz.1.le (by linarith [hz.2])
  have hc : 0 ≤ Real.cos z :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have ha := (an_pos hq n).le
  have hf := fn_pos hq hq1 n z
  have hsc : Real.sin z ≤ 1 + Real.cos z := by linarith [Real.sin_le_one z]
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) hs) hf.le), div_le_one hf]
  have h := mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ 2 * an q n)
  refine h.trans ?_
  unfold fn
  nlinarith [sq_nonneg (1 - an q n)]

/-- The ratio is at most `1/(1-q)` everywhere on `[0, π]`. -/
theorem ratio_all {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) Real.pi) :
    |2 * an q n * Real.sin z / fn q n z| ≤ 1 / (1 - q) := by
  have hs : 0 ≤ Real.sin z := Real.sin_nonneg_of_nonneg_of_le_pi hz.1.le hz.2.le
  have ha := (an_pos hq n).le
  have haq := an_le hq hq1 n
  have hf := fn_pos hq hq1 n z
  have h1q : 0 < 1 - q := by linarith
  have hc1 := Real.neg_one_le_cos z
  have hc2 := Real.cos_le_one z
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) hs) hf.le),
    div_le_div_iff₀ hf h1q, one_mul]
  set a := an q n
  set c := Real.cos z
  set s := Real.sin z
  have hsc : s ^ 2 = 1 - c ^ 2 := by
    have := Real.sin_sq_add_cos_sq z; simp only [s, c]; linarith
  have h2 : s ^ 2 ≤ 2 * (1 + c) := by
    rw [hsc]; nlinarith
  have h1a : 0 ≤ 1 - a := by linarith
  have key : 2 * a * s * (1 - a) ≤ fn q n z := by
    have hfe : fn q n z = (1 - a) ^ 2 + 2 * a * (1 + c) := by simp only [fn, a, c]; ring
    have hsq : (2 * a * s * (1 - a)) ^ 2 ≤ (fn q n z) ^ 2 := by
      have h3 : (2 * a * s * (1 - a)) ^ 2 ≤ 8 * a ^ 2 * (1 - a) ^ 2 * (1 + c) := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * a ^ 2 * (1 - a) ^ 2)
        nlinarith
      have h4 : 8 * a ^ 2 * (1 - a) ^ 2 * (1 + c) ≤ 8 * a * (1 - a) ^ 2 * (1 + c) := by
        have ha1 : a ≤ 1 := haq.trans hq1.le
        have : a ^ 2 ≤ a := by nlinarith
        have h5 : 0 ≤ (1 - a) ^ 2 * (1 + c) := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
      rw [hfe]
      nlinarith [sq_nonneg ((1 - a) ^ 2 - 2 * a * (1 + c))]
    exact (abs_le_of_sq_le_sq' hsq hf.le).2
  have h5 : 2 * a * s * (1 - q) ≤ 2 * a * s * (1 - a) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) hs)
  exact h5.trans key

theorem one_sub_qt {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) : t / 16 ≤ 1 - qt t := by
  have h : qt t ≤ (1 + t / 8)⁻¹ := by
    unfold qt
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (t / 8)])
  have h2 : (1 + t / 8)⁻¹ ≤ 1 - t / 16 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  linarith

theorem SU2_log {t : ℝ} (ht : 0 < t) (g : S3) :
    Real.log (SU2.p t g) = t / 8 + Real.log (Real.sqrt (2 * Real.pi / (t / 4)))
      + Real.log (gaussSum (t / 4) (dist2 g / 2))
      + Real.log (Sq (qt t) (dist2 g / 2)) := by
  have e : dist2 g / 2 = Real.arccos (S3.val g).re := by unfold dist2; ring
  have h4 : 0 < t / 4 := by positivity
  have hs := sqrt_pos2 h4
  have hG := gaussSum_pos h4 (Real.arccos (S3.val g).re)
  have hS := Sq_pos (qt_pos t) (qt_lt_one ht) (Real.arccos (S3.val g).re)
  rw [e, SU2_p_prod ht g, thq_qt_gauss ht,
    Real.log_mul (mul_pos (Real.exp_pos _) (mul_pos hs hG)).ne' hS.ne',
    Real.log_mul (Real.exp_pos _).ne' (mul_pos hs hG).ne', Real.log_mul hs.ne' hG.ne',
    Real.log_exp]
  ring

theorem sum_an {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : ∑' n, an q n = q / (1 - q ^ 2) := by
  have e : ∀ n, an q n = q * (q ^ 2) ^ n := by
    intro n; unfold an; rw [pow_succ, pow_mul]; ring
  rw [tsum_congr e, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q)
    (pow_lt_one₀ hq.le hq1 two_ne_zero), div_eq_mul_inv]

theorem Sq_zero_bounds {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    1 / (2 * t) ≤ Sq (qt t) 0 ∧ Sq (qt t) 0 ≤ 8 / t := by
  have hq := qt_pos t
  have hq1 := qt_lt_one ht
  set q := qt t with hqd
  have hf : ∀ n, fn q n 0 = (1 + an q n) ^ 2 := by
    intro n; unfold fn; rw [Real.cos_zero]; ring
  have hle : ∀ n, an q n / fn q n 0 ≤ an q n := by
    intro n
    have := (an_pos hq n).le
    refine div_le_self this ?_
    rw [hf]; exact one_le_pow₀ (by linarith)
  have hge : ∀ n, an q n / 4 ≤ an q n / fn q n 0 := by
    intro n
    have h0 := (an_pos hq n).le
    have h1 : an q n ≤ 1 := (an_le hq hq1 n).trans hq1.le
    refine div_le_div_of_nonneg_left h0 (fn_pos hq hq1 n 0) ?_
    rw [hf]; nlinarith
  have hsa := summable_an hq hq1
  have hS := summable_Sq hq hq1 0
  have hU : Sq q 0 ≤ q / (1 - q ^ 2) := by
    rw [← sum_an hq hq1]; exact Summable.tsum_le_tsum hle hS hsa
  have hL : q / (1 - q ^ 2) / 4 ≤ Sq q 0 := by
    rw [← sum_an hq hq1, ← tsum_div_const]; exact Summable.tsum_le_tsum hge (hsa.div_const 4) hS
  have hq2 : q ^ 2 = Real.exp (-(t / 4)) := by
    rw [hqd]; unfold qt; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hup : 1 - q ^ 2 ≤ t / 4 := by
    rw [hq2]; linarith [Real.add_one_le_exp (-(t / 4))]
  have hlow : t / 8 ≤ 1 - q ^ 2 := by
    have h : q ^ 2 ≤ (1 + t / 4)⁻¹ := by
      rw [hq2, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (t / 4)])
    have h2 : (1 + t / 4)⁻¹ ≤ 1 - t / 8 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
    linarith
  have hqh : 1 / 2 ≤ q := by
    have := one_sub_qt ht ht4
    have h2 : 1 - t / 8 ≤ q := by
      rw [hqd]; unfold qt; rw [neg_div]; linarith [Real.add_one_le_exp (-(t / 8))]
    linarith
  have hpos : 0 < 1 - q ^ 2 := lt_of_lt_of_le (by positivity) hlow
  constructor
  · refine le_trans ?_ hL
    rw [le_div_iff₀ four_pos, le_div_iff₀ hpos]
    have e : 1 / (2 * t) * 4 * (t / 4) = 1 / 2 := by field_simp
    have := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ 1 / (2 * t) * 4)
    linarith
  · refine hU.trans ?_
    rw [div_le_iff₀ hpos]
    have e : 8 / t * (t / 8) = 1 := by field_simp
    have := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 8 / t)
    linarith

theorem rpow_neg_three_half {t : ℝ} (ht : 0 < t) :
    t ^ (-((3 : ℕ) : ℝ) / 2) = (t * Real.sqrt t)⁻¹ := by
  rw [Real.sqrt_eq_rpow]
  nth_rewrite 2 [← Real.rpow_one t]
  rw [← Real.rpow_add ht, ← Real.rpow_neg ht.le]; congr 1; push_cast; ring

theorem kernel_SU2 : KernelFacts SU2 := SU2k.kernelFacts_SU2

/-- **Job C1 for SU(2).** -/
theorem heatFacts_SU2 : HeatFacts SU2 dist2 3 := by
  obtain ⟨CG, hg⟩ := GaussSU2_true
  have hdm : ∀ g : S3, dist2 g / 2 ∈ Icc 0 Real.pi := by
    intro g
    have e : dist2 g / 2 = Real.arccos (S3.val g).re := by unfold dist2; ring
    rw [e]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hd0 : ∀ g : S3, 0 ≤ dist2 g := fun g => by
    unfold dist2; have := Real.arccos_nonneg (S3.val g).re; linarith
  have habs : ∀ g g' : S3, |dist2 g / 2 - dist2 g' / 2| = |dist2 g - dist2 g'| / 2 := by
    intro g g'; rw [← sub_div, abs_div, abs_two]
  refine heatFacts_of kernel_SU2 cont_dist2 hd0 dist2_one dist2_inv dist2_conj dist2_mul
    ⟨max CG 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun t ht ht4 g => ?_⟩
    ⟨Bc + 1, by linarith [Bc_nonneg], ?_⟩ ⟨2 * Bc + 8, by linarith [Bc_nonneg], ?_⟩ ?_
  · exact (hg t ht ht4 g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (kernel_SU2.pos _ (by linarith) g).le)
  · intro t ht ht4 g g' h1 h2
    have h4 : 0 < t / 4 := by positivity
    have m1 : dist2 g / 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hd0 g], by linarith⟩
    have m2 : dist2 g' / 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hd0 g'], by linarith⟩
    have hG := log_gauss_near h4 (by linarith : t / 4 ≤ 1 / 4) (x := dist2 g / 2)
      (y := dist2 g' / 2) ⟨m1.1, by linarith [m1.2]⟩ ⟨m2.1, by linarith [m2.2]⟩
    have hS := log_Sq_lip (qt_pos t) (qt_lt_one ht) zero_le_one
      (fun n z hz => ratio_near (qt_pos t) (qt_lt_one ht) n hz) m1 m2
    rw [habs] at hG hS
    have e : ∀ d : ℝ, (d / 2) ^ 2 / (2 * (t / 4)) = d ^ 2 / (2 * t) := by
      intro d; field_simp; ring
    rw [e, e] at hG
    rw [SU2_log ht g, SU2_log ht g']
    have hsum := (abs_add_le _ _).trans (add_le_add hG hS)
    have hnn := mul_nonneg Bc_nonneg (abs_nonneg (dist2 g - dist2 g'))
    have h0 := abs_nonneg (dist2 g - dist2 g')
    refine le_trans (le_of_eq (congrArg abs ?_)) (hsum.trans (by linarith))
    ring
  · intro t ht ht4 g g'
    have h4 : 0 < t / 4 := by positivity
    have hG := log_gauss_lip h4 (by linarith : t / 4 ≤ 1 / 4) (hdm g) (hdm g')
    have hq1 := one_sub_qt ht ht4
    have h1q : 0 < 1 - qt t := lt_of_lt_of_le (by positivity) hq1
    have hS := log_Sq_lip (qt_pos t) (qt_lt_one ht) (one_div_nonneg.2 h1q.le)
      (fun n z hz => ratio_all (qt_pos t) (qt_lt_one ht) n hz) (hdm g) (hdm g')
    have hK : 1 / (1 - qt t) ≤ 16 / t := by
      rw [div_le_div_iff₀ h1q ht]; linarith
    have hS' := hS.trans (mul_le_mul_of_nonneg_right hK (abs_nonneg _))
    rw [habs] at hG hS'
    rw [SU2_log ht g, SU2_log ht g']
    have hsum := (abs_add_le _ _).trans (add_le_add hG hS')
    refine le_trans (le_of_eq (congrArg abs ?_)) (hsum.trans (le_of_eq ?_))
    · ring
    · field_simp; ring
  · have hpi := Real.pi_gt_three
    set s := Real.sqrt (8 * Real.pi) with hs
    have hs4 : 4 ≤ s := by
      rw [hs]; refine Real.le_sqrt_of_sq_le ?_; linarith
    have hB := Bc_pos
    set C := 16 * s * Bc + 1 with hC
    have hC1 : 1 ≤ C := le_add_of_nonneg_left (mul_nonneg (by linarith) hB.le)
    refine ⟨C, lt_of_lt_of_le one_pos hC1, fun t ht ht4 => ?_⟩
    have h4 : 0 < t / 4 := by positivity
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have e1 : SU2.p t 1 = Real.exp (t / 8) * (s / Real.sqrt (t / 4 * 4) * gaussSum (t / 4) 0)
        * Sq (qt t) 0 := by
      rw [SU2_p_prod ht 1, val_one, Quaternion.re_one, Real.arccos_one, thq_qt_gauss ht]
      congr 3
      rw [hs, ← Real.sqrt_div' _ (by positivity : 0 ≤ t / 4 * 4)]
      congr 1; field_simp; ring
    have e2 : t / 4 * 4 = t := by ring
    rw [e2] at e1
    have g1 := one_le_gaussSum_zero h4
    have g2 := gaussSum_zero_le h4 (by linarith : t / 4 ≤ 1 / 4)
    obtain ⟨S1, S2⟩ := Sq_zero_bounds ht ht4
    have x1 : 1 ≤ Real.exp (t / 8) := Real.one_le_exp (by positivity)
    have x2 : Real.exp (t / 8) ≤ 2 := by
      have h := Real.exp_bound' (x := t / 8) (by positivity) (by linarith) (n := 1) one_pos
      simp at h
      linarith
    have hss : 0 ≤ s / Real.sqrt t := div_nonneg (by linarith) hst.le
    have hS0 : 0 ≤ Sq (qt t) 0 := (Sq_pos (qt_pos t) (qt_lt_one ht) 0).le
    rw [rpow_neg_three_half ht, e1]
    constructor
    · have low : 1 * (s / Real.sqrt t * 1) * (1 / (2 * t)) ≤
          Real.exp (t / 8) * (s / Real.sqrt t * gaussSum (t / 4) 0) * Sq (qt t) 0 := by
        refine mul_le_mul (mul_le_mul x1 (mul_le_mul_of_nonneg_left g1 hss)
          (by positivity) (Real.exp_pos _).le) S1 (by positivity) ?_
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hss (by linarith))
      refine le_trans ?_ low
      have e3 : 1 * (s / Real.sqrt t * 1) * (1 / (2 * t)) = s / 2 * (t * Real.sqrt t)⁻¹ := by
        field_simp
      rw [e3, div_eq_mul_inv, mul_comm _ C⁻¹]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (inv_le_one_of_one_le₀ hC1).trans (by linarith)
    · have up : Real.exp (t / 8) * (s / Real.sqrt t * gaussSum (t / 4) 0) * Sq (qt t) 0 ≤
          2 * (s / Real.sqrt t * Bc) * (8 / t) := by
        refine mul_le_mul (mul_le_mul x2 (mul_le_mul_of_nonneg_left g2 hss)
          (mul_nonneg hss (by linarith)) zero_le_two) S2 hS0 ?_
        exact mul_nonneg zero_le_two (mul_nonneg hss hB.le)
      refine up.trans ?_
      have e3 : 2 * (s / Real.sqrt t * Bc) * (8 / t) = 16 * s * Bc * (t * Real.sqrt t)⁻¹ := by
        field_simp
        ring
      rw [e3]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end UVLean.Rp
