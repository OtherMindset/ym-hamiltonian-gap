/- `KernelFacts U1`: the heat kernel of U(1), `p_t(z) = Σ_{m ∈ ℤ} exp(-t m²/2) Re(z^m)`, has the properties
  of `KernelFacts` (continuity, symmetry, conjugation invariance, positivity via the Hurwitz-zeta
  functional equation, mass one, semigroup), and the resulting form of Theorem UV for U(1). -/
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import LongTable.Statement
import LongTable.HaarTwoSided
import LongTable.ZGeneric

open MeasureTheory TopologicalSpace Set Filter Topology Complex

namespace UVLean
set_option linter.unusedSectionVars false

namespace U1k

/-- The Gaussian weight. -/
noncomputable def c (t : ℝ) (m : ℤ) : ℝ := Real.exp (-t * (m : ℝ) ^ 2 / 2)

theorem c_pos (t : ℝ) (m : ℤ) : 0 < c t m := Real.exp_pos _

theorem c_le {t t₀ : ℝ} (h : t₀ ≤ t) (m : ℤ) : c t m ≤ c t₀ m := by
  unfold c
  apply Real.exp_le_exp.2
  nlinarith [sq_nonneg (m : ℝ)]

theorem c_add (s t : ℝ) (m : ℤ) : c s m * c t m = c (s + t) m := by
  unfold c; rw [← Real.exp_add]; congr 1; ring

theorem summable_c {t : ℝ} (ht : 0 < t) : Summable (c t) := by
  have h := (HurwitzZeta.hasSum_int_evenKernel 0 (t := t / (2 * Real.pi)) (by positivity)).summable
  refine h.congr fun m => ?_
  unfold c
  congr 1
  field_simp
  ring

theorem norm_zpow_circle (z : Circle) (m : ℤ) : ‖((z : ℂ)) ^ m‖ = 1 := by
  rw [norm_zpow, Circle.norm_coe, one_zpow]

theorem re_le_one (z : Circle) (m : ℤ) : |((z : ℂ) ^ m).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_zpow_circle z m).le

theorem p_eq (t : ℝ) (z : Circle) : U1.p t z = ∑' m : ℤ, c t m * (((z : ℂ)) ^ m).re := rfl

theorem term_cont (m : ℤ) : Continuous (fun q : ℝ × Circle => c q.1 m * (((q.2 : Circle) : ℂ) ^ m).re) := by
  unfold c
  have h1 : Continuous (fun q : ℝ × Circle => Real.exp (-q.1 * (m : ℝ) ^ 2 / 2)) := by fun_prop
  have hc : Continuous (fun x : Circle => (x : ℂ)) := by fun_prop
  have hz : Continuous (fun q : ℝ × Circle => q.2 ^ m) := (continuous_zpow m).comp continuous_snd
  have h2 : Continuous (fun q : ℝ × Circle => (((q.2 ^ m : Circle)) : ℂ).re) :=
    Complex.continuous_re.comp (hc.comp hz)
  refine h1.mul ?_
  simpa [Circle.coe_zpow] using h2

theorem cont_p : ContinuousOn (fun q : ℝ × Circle => U1.p q.1 q.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨t, z⟩ ⟨ht, -⟩
  have ht' : (0 : ℝ) < t := ht
  have ht0 : (0 : ℝ) < t / 2 := by positivity
  have hS : ContinuousOn (fun q : ℝ × Circle => ∑' m : ℤ, c q.1 m * (((q.2 : Circle) : ℂ) ^ m).re)
      (Ici (t / 2) ×ˢ univ) := by
    refine continuousOn_tsum (u := c (t / 2)) (fun m => (term_cont m).continuousOn)
      (summable_c ht0) ?_
    rintro m ⟨t', z'⟩ ⟨h1, -⟩
    have h1' : t / 2 ≤ t' := h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (c_pos _ _)]
    calc c t' m * |((z' : ℂ) ^ m).re| ≤ c t' m * 1 :=
          mul_le_mul_of_nonneg_left (re_le_one z' m) (c_pos _ _).le
      _ ≤ c (t / 2) m := by rw [mul_one]; exact c_le h1' m
  have hnhds : Ici (t / 2) ×ˢ (univ : Set Circle) ∈ 𝓝 (t, z) :=
    prod_mem_nhds (Ici_mem_nhds (by linarith)) univ_mem
  exact (hS.continuousAt hnhds).continuousWithinAt

theorem symm' (t : ℝ) (z : Circle) : U1.p t z⁻¹ = U1.p t z := by
  rw [p_eq, p_eq]
  refine tsum_congr fun m => ?_
  congr 1
  rw [Circle.coe_inv_eq_conj, ← map_zpow₀ (starRingEnd ℂ) (z : ℂ) m, Complex.conj_re]

theorem conj' (t : ℝ) (g h : Circle) : U1.p t (h * g * h⁻¹) = U1.p t g := by
  rw [mul_comm h g, mul_assoc, mul_inv_cancel, mul_one]

theorem pos' {t : ℝ} (ht : 0 < t) (z : Circle) : 0 < U1.p t z := by
  set θ := Complex.arg (z : ℂ) with hθ
  set a : ℝ := θ / (2 * Real.pi) with ha
  set x : ℝ := t / (2 * Real.pi) with hx
  have hx0 : 0 < x := by positivity
  have hzexp : (z : ℂ) = Complex.exp (2 * Real.pi * Complex.I * a) := by
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe] at h
    simp only [Complex.ofReal_one, one_mul] at h
    rw [← h]
    congr 1
    rw [ha]
    push_cast
    field_simp
    rfl
  have hsum := HurwitzZeta.hasSum_int_cosKernel a hx0
  have hre := (Complex.hasSum_re hsum)
  have hterm : ∀ m : ℤ, (Complex.exp (2 * Real.pi * Complex.I * a * m) * (Real.exp (-Real.pi * (m : ℝ) ^ 2 * x) : ℂ)).re
      = c t m * (((z : ℂ)) ^ m).re := by
    intro m
    have e1 : Complex.exp (2 * Real.pi * Complex.I * a * m) = (z : ℂ) ^ m := by
      rw [hzexp, ← Complex.exp_int_mul]; congr 1; ring
    rw [e1, Complex.re_mul_ofReal]
    unfold c
    have : -Real.pi * (m : ℝ) ^ 2 * x = -t * (m : ℝ) ^ 2 / 2 := by rw [hx]; field_simp
    rw [this]; ring
  have hfun : (fun m : ℤ => (Complex.exp (2 * Real.pi * Complex.I * a * m) * (Real.exp (-Real.pi * (m : ℝ) ^ 2 * x) : ℂ)).re)
      = fun m : ℤ => c t m * (((z : ℂ)) ^ m).re := funext hterm
  have hp : U1.p t z = HurwitzZeta.cosKernel a x := by
    rw [p_eq, ← hfun]
    have := hre.tsum_eq
    simpa [hfun] using this
  rw [hp]
  have hfe := HurwitzZeta.evenKernel_functional_equation (a : UnitAddCircle) (1 / x)
  have hxinv : 1 / (1 / x) = x := by field_simp
  rw [hxinv] at hfe
  have hev : 0 < HurwitzZeta.evenKernel (a : UnitAddCircle) (1 / x) := by
    have hs := HurwitzZeta.hasSum_int_evenKernel a (t := 1 / x) (by positivity)
    rw [← hs.tsum_eq]
    exact Summable.tsum_pos hs.summable (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have hpow : 0 < (1 / x) ^ (1 / 2 : ℝ) := by positivity
  rw [hfe] at hev
  by_contra hneg
  replace hneg := not_lt.mp hneg
  have : 1 / (1 / x) ^ (1 / 2 : ℝ) * HurwitzZeta.cosKernel (a : UnitAddCircle) x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
  linarith

/-! ### Orthogonality, mass, semigroup -/

theorem zp_cont (m : ℤ) : Continuous (fun z : Circle => (z : ℂ) ^ m) := by
  have hc : Continuous (fun x : Circle => (x : ℂ)) := by fun_prop
  have := hc.comp (continuous_zpow (G := Circle) m)
  exact this.congr (fun z => by simp [Circle.coe_zpow])

/-- `∫ z^m = [m = 0]` for the normalised Haar measure of the circle. -/
theorem orth (m : ℤ) : ∫ z : Circle, ((z : ℂ) ^ m) ∂(haarP Circle) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ite_false]
    set g : Circle := Circle.exp (Real.pi / m) with hg
    have hgm : (g : ℂ) ^ m = -1 := by
      rw [hg, Circle.coe_exp, ← Complex.exp_int_mul]
      have : (m : ℂ) * ((↑(Real.pi / m) : ℂ) * Complex.I) = Real.pi * Complex.I := by
        have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
        push_cast; field_simp
      rw [this, Complex.exp_pi_mul_I]
    have hinv := integral_mul_left_eq_self (μ := haarP Circle) (fun z : Circle => (z : ℂ) ^ m) g
    have h2 : ∫ z : Circle, (((g * z : Circle) : ℂ)) ^ m ∂(haarP Circle)
        = (g : ℂ) ^ m * ∫ z : Circle, ((z : ℂ) ^ m) ∂(haarP Circle) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp [mul_zpow]
    rw [h2, hgm] at hinv
    have : (2 : ℂ) * ∫ z : Circle, ((z : ℂ) ^ m) ∂(haarP Circle) = 0 := by linear_combination -hinv
    simpa using this

theorem int_tsum {F : ℤ → Circle → ℂ} (hc : ∀ i, Continuous (F i)) {u : ℤ → ℝ} (hu : Summable u)
    (hb : ∀ i z, ‖F i z‖ ≤ u i) :
    ∫ z, ∑' i, F i z ∂(haarP Circle) = ∑' i, ∫ z, F i z ∂(haarP Circle) := by
  have hint : ∀ i, Integrable (F i) (haarP Circle) := fun i =>
    (hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Eq.symm (integral_tsum_of_summable_integral_norm hint ?_)
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun z => norm_nonneg _) (fun i => ?_) hu
  calc ∫ z, ‖F i z‖ ∂(haarP Circle) ≤ ∫ z, u i ∂(haarP Circle) :=
        integral_mono (hint i).norm (integrable_const _) (fun z => hb i z)
    _ = u i := by simp

theorem conj_zpow (z : Circle) (m : ℤ) : ((z : ℂ)) ^ (-m) = (starRingEnd ℂ) ((z : ℂ) ^ m) := by
  have h : (z : ℂ)⁻¹ = starRingEnd ℂ (z : ℂ) := by rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
  rw [zpow_neg, map_zpow₀, ← h, inv_zpow]

theorem P_eq {t : ℝ} (ht : 0 < t) (z : Circle) :
    ∑' m : ℤ, ((c t m : ℝ) : ℂ) * (z : ℂ) ^ m = ((U1.p t z : ℝ) : ℂ) := by
  have hs : Summable (fun m : ℤ => ((c t m : ℝ) : ℂ) * (z : ℂ) ^ m) :=
    Summable.of_norm_bounded (summable_c ht) (fun m => by
      rw [norm_mul, norm_zpow_circle, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (c_pos _ _)])
  apply Complex.ext
  · rw [← (Complex.hasSum_re hs.hasSum).tsum_eq, Complex.ofReal_re, p_eq]
    refine tsum_congr fun m => ?_
    simp
  · rw [← (Complex.hasSum_im hs.hasSum).tsum_eq, Complex.ofReal_im]
    set g : ℤ → ℝ := fun m => (((c t m : ℝ) : ℂ) * (z : ℂ) ^ m).im with hg
    have hodd : ∀ m, g (-m) = - g m := by
      intro m
      simp only [hg, Complex.im_ofReal_mul]
      rw [conj_zpow, Complex.conj_im]
      have : c t (-m) = c t m := by unfold c; simp
      rw [this]; ring
    have h1 : ∑' m, g (-m) = ∑' m, g m := (Equiv.neg ℤ).tsum_eq g
    have h2 : ∑' m, g (-m) = - ∑' m, g m := by
      rw [← tsum_neg]; exact tsum_congr hodd
    have : ∑' m, g m = 0 := by linarith
    exact this

theorem mass' {t : ℝ} (ht : 0 < t) : ∫ g, U1.p t g ∂(haarP Circle) = 1 := by
  have hsum := summable_c ht
  have key := int_tsum (F := fun (m : ℤ) (z : Circle) => ((c t m : ℝ) : ℂ) * (z : ℂ) ^ m)
    (fun m => continuous_const.mul (zp_cont m)) hsum (fun m z => by
      rw [norm_mul, norm_zpow_circle, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (c_pos _ _)])
  have h1 : ∀ z : Circle, ∑' m : ℤ, ((c t m : ℝ) : ℂ) * (z : ℂ) ^ m = ((U1.p t z : ℝ) : ℂ) := by
    intro z; exact P_eq ht z
  have h2 : (((∫ g, U1.p t g ∂(haarP Circle) : ℝ)) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    simp_rw [← h1]
    rw [key]
    have hm : ∀ m : ℤ, ∫ z : Circle, ((c t m : ℝ) : ℂ) * (z : ℂ) ^ m ∂(haarP Circle)
        = ((c t m : ℝ) : ℂ) * (if m = 0 then 1 else 0) := by
      intro m
      rw [integral_const_mul, orth]
    simp_rw [hm]
    rw [tsum_eq_single 0]
    · simp [c]
    · intro m hm0; simp [hm0]
  exact_mod_cast h2

theorem cont_pt {t : ℝ} (ht : 0 < t) : Continuous (U1.p t) := by
  have : Continuous (fun z : Circle => ∑' m : ℤ, c t m * (((z : Circle) : ℂ) ^ m).re) := by
    refine continuous_tsum (u := c t) (fun m => ?_) (summable_c ht) (fun m z => ?_)
    · exact continuous_const.mul (Complex.continuous_re.comp (zp_cont m))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (c_pos _ _)]
      calc c t m * |((z : ℂ) ^ m).re| ≤ c t m * 1 :=
            mul_le_mul_of_nonneg_left (re_le_one z m) (c_pos _ _).le
        _ = c t m := mul_one _
  exact this.congr (fun z => (p_eq t z).symm)

theorem norm_pt_le {t : ℝ} (ht : 0 < t) (z : Circle) : ‖((U1.p t z : ℝ) : ℂ)‖ ≤ ∑' m, c t m := by
  rw [← P_eq ht z]
  refine tsum_of_norm_bounded (summable_c ht).hasSum (fun m => ?_)
  rw [norm_mul, norm_zpow_circle, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c_pos _ _)]

/-- `∫ h^m p_t(h⁻¹ g) dh = c_t(m) g^m`. -/
theorem step1 {t : ℝ} (ht : 0 < t) (g : Circle) (m : ℤ) :
    ∫ h : Circle, ((h : ℂ) ^ m) * ((U1.p t (h⁻¹ * g) : ℝ) : ℂ) ∂(haarP Circle)
      = ((c t m : ℝ) : ℂ) * (g : ℂ) ^ m := by
  have hexp : ∀ h : Circle, ((h : ℂ) ^ m) * ((U1.p t (h⁻¹ * g) : ℝ) : ℂ)
      = ∑' n : ℤ, ((c t n : ℝ) : ℂ) * (g : ℂ) ^ n * (h : ℂ) ^ (m - n) := by
    intro h
    rw [← P_eq ht, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hh : (h : ℂ) ≠ 0 := by
      intro h0; have := Circle.norm_coe h; rw [h0] at this; simp at this
    have e1 : (((h⁻¹ * g : Circle)) : ℂ) ^ n = (h : ℂ) ^ (-n) * (g : ℂ) ^ n := by
      rw [Circle.coe_mul, mul_zpow, Circle.coe_inv, inv_zpow, zpow_neg]
    rw [e1, sub_eq_add_neg, zpow_add₀ hh]
    ring
  simp_rw [hexp]
  rw [int_tsum (F := fun (n : ℤ) (h : Circle) => ((c t n : ℝ) : ℂ) * (g : ℂ) ^ n * (h : ℂ) ^ (m - n))
    (fun n => continuous_const.mul (zp_cont _)) (summable_c ht) (fun n h => by
      rw [norm_mul, norm_mul, norm_zpow_circle, norm_zpow_circle, mul_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c_pos _ _)] )]
  have hn : ∀ n : ℤ, ∫ h : Circle, ((c t n : ℝ) : ℂ) * (g : ℂ) ^ n * (h : ℂ) ^ (m - n) ∂(haarP Circle)
      = ((c t n : ℝ) : ℂ) * (g : ℂ) ^ n * (if m - n = 0 then 1 else 0) := by
    intro n; rw [integral_const_mul, orth]
  simp_rw [hn]
  rw [tsum_eq_single m]
  · simp
  · intro n hn0
    have : m - n ≠ 0 := fun h => hn0 (by omega)
    simp [this]

theorem semigroup' {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (g : Circle) :
    ∫ h, U1.p s h * U1.p t (h⁻¹ * g) ∂(haarP Circle) = U1.p (s + t) g := by
  have hst : 0 < s + t := by linarith
  have hexp : ∀ h : Circle, ((U1.p s h * U1.p t (h⁻¹ * g) : ℝ) : ℂ)
      = ∑' m : ℤ, ((c s m : ℝ) : ℂ) * (((h : ℂ) ^ m) * ((U1.p t (h⁻¹ * g) : ℝ) : ℂ)) := by
    intro h
    rw [Complex.ofReal_mul, ← P_eq hs, ← tsum_mul_right]
    exact tsum_congr fun m => by ring
  have h2 : (((∫ h, U1.p s h * U1.p t (h⁻¹ * g) ∂(haarP Circle) : ℝ)) : ℂ)
      = ((U1.p (s + t) g : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hexp]
    have hC := norm_pt_le ht
    rw [int_tsum (F := fun (m : ℤ) (h : Circle) =>
        ((c s m : ℝ) : ℂ) * (((h : ℂ) ^ m) * ((U1.p t (h⁻¹ * g) : ℝ) : ℂ)))
      (fun m => continuous_const.mul ((zp_cont m).mul (by
        have hcm : Continuous (fun h : Circle => h⁻¹ * g) := continuous_inv.mul continuous_const
        exact Complex.continuous_ofReal.comp ((cont_pt ht).comp hcm))))
      ((summable_c hs).mul_right (∑' m, c t m)) (fun m h => by
        rw [norm_mul, norm_mul, norm_zpow_circle, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (c_pos _ _), one_mul]
        exact mul_le_mul_of_nonneg_left (hC (h⁻¹ * g)) (c_pos _ _).le)]
    simp_rw [integral_const_mul, step1 ht g]
    rw [← P_eq hst g]
    refine tsum_congr fun m => ?_
    have := c_add s t m
    rw [← mul_assoc, ← Complex.ofReal_mul, this]
  exact_mod_cast h2

theorem kernelFacts_U1 : KernelFacts U1 where
  cont := cont_p
  symm := symm'
  conj := conj'
  pos := fun _ ht g => pos' ht g
  mass := fun _ ht => mass' ht
  semigroup := fun _ _ hs ht g => semigroup' hs ht g

end U1k
end UVLean

namespace UVLean

/-- `ZLimit`, `ZBounds` and `ZmLambdaZero` for U(1), fully proved. -/
theorem zGeneric_U1 : ZLimit U1 ∧ ZBounds (Zfun U1) ∧ ZmLambdaZero U1 :=
  zGeneric U1 U1k.kernelFacts_U1 U1_plaq U1_plaqConj

/-- **Theorem UV for U(1) follows in Lean from `PartH'`.** -/
theorem TheoremUV_U1' (hH : PartH' (Zfun U1)) : TheoremUV (Zfun U1) :=
  TheoremUV_U1 zGeneric_U1.2.1 hH

end UVLean

#print axioms UVLean.U1k.kernelFacts_U1
#print axioms UVLean.zGeneric_U1
#print axioms UVLean.TheoremUV_U1'
