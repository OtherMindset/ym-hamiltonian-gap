/- Reply 21, job C (part 6): `C1 (b)` and `C1 (c)` in final form, with real-valued versions.  No `sorry`. -/
import LongTable.S8c5

open MeasureTheory Finset ENNReal

namespace UVLean
namespace Gauss
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- from a lower-integral bound to an `Integrable` + `∫ ≤` statement -/
theorem integral_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal B) : Integrable f μ ∧ ∫ x, f x ∂μ ≤ B := by
  have hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤ := lt_of_le_of_lt h ENNReal.ofReal_lt_top
  have hint : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)]
    exact hfin
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hf.aestronglyMeasurable]
  exact (ENNReal.toReal_le_of_le_ofReal hB h)

/-- **C1 (b)**, real-valued: `∫ exp⟨l,x⟩ dγ_H = exp(½⟨l, H⁻¹ l⟩)` and the integrand is integrable. -/
theorem mgf_integral {H : E →ₗ[ℝ] E} (hH : PD H) (Hi : E → E) (hHi : ∀ x, H (Hi x) = x) (l : E) :
    Integrable (fun x : E => Real.exp (inner ℝ l x)) (gam H) ∧
      ∫ x, Real.exp (inner ℝ l x) ∂(gam H) = Real.exp (1 / 2 * inner ℝ l (Hi l)) := by
  have h := mgf_lintegral hH Hi hHi l
  have hf : Measurable fun x : E => Real.exp (inner ℝ l x) := by fun_prop
  have hint : Integrable (fun x : E => Real.exp (inner ℝ l x)) (gam H) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)), h]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))
    hf.aestronglyMeasurable, h, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- the hypothesis of C1 (c) follows from `|Lx|² ≤ κ |x|_H²` -/
theorem hyp_of_norm_le {H : E →ₗ[ℝ] E} (hH : PD H) (Hi : E →ₗ[ℝ] E) (hHi : ∀ x, H (Hi x) = x)
    (L : E →ₗ[ℝ] F) {κ : ℝ} (hκ : 0 ≤ κ) (hL : ∀ x, ‖L x‖ ^ 2 ≤ κ * qf H x) (v : F) :
    inner ℝ (LinearMap.adjoint L v) (Hi (LinearMap.adjoint L v)) ≤ κ * ‖v‖ ^ 2 := by
  set w := LinearMap.adjoint L v with hw
  set u := Hi w with hu
  set t := inner ℝ w u with ht
  have hqt : qf H u = t := by
    unfold qf; rw [hu, hHi, real_inner_comm]
  have ht0 : 0 ≤ t := by
    rw [← hqt]
    by_cases h0 : u = 0
    · simp [qf, h0]
    · exact (hH.pos u h0).le
  have h1 : t ≤ ‖v‖ * ‖L u‖ := by
    have : t = inner ℝ v (L u) := by
      rw [ht, hw, LinearMap.adjoint_inner_left]
    rw [this]
    exact real_inner_le_norm v (L u)
  have h2 := hL u
  rw [hqt] at h2
  by_contra hcon0
  have hcon := not_le.1 hcon0
  have htpos : 0 < t := lt_of_le_of_lt (mul_nonneg hκ (sq_nonneg _)) hcon
  have : t ^ 2 ≤ ‖v‖ ^ 2 * (κ * t) := by
    calc t ^ 2 ≤ (‖v‖ * ‖L u‖) ^ 2 := by gcongr
      _ = ‖v‖ ^ 2 * ‖L u‖ ^ 2 := by ring
      _ ≤ ‖v‖ ^ 2 * (κ * t) := by gcongr
  nlinarith [this, hcon, htpos]

/-- **C1 (c)**.  `L : E → F` linear with `⟨L*v, H⁻¹ L*v⟩ ≤ κ|v|²` for all `v`, `0 ≤ ε`, `8κε ≤ 1`
(i.e. `ε ≤ 1/(8κ)`): `∫ exp(ε|Lx + m|²) dγ_H ≤ 2^{D/2} e^{2ε|m|²}`, `D = dim F`, `2^{D/2} = (√2)^D`. -/
theorem exp_normsq_bound {H : E →ₗ[ℝ] E} (hH : PD H) (Hi : E →ₗ[ℝ] E) (hHi : ∀ x, H (Hi x) = x)
    (L : E →ₗ[ℝ] F) {κ : ℝ} (hκ : 0 ≤ κ)
    (hLκ : ∀ v : F, inner ℝ (LinearMap.adjoint L v) (Hi (LinearMap.adjoint L v)) ≤ κ * ‖v‖ ^ 2)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 8 * κ * ε ≤ 1) (m : F) :
    ∫⁻ x : E, ENNReal.ofReal (Real.exp (ε * ‖L x + m‖ ^ 2)) ∂(gam H) ≤
      ENNReal.ofReal (Real.sqrt 2 ^ Module.finrank ℝ F * Real.exp (2 * ε * ‖m‖ ^ 2)) := by
  have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hpt : ∀ x : E, ENNReal.ofReal (Real.exp (ε * ‖L x + m‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (2 * ε * ‖m‖ ^ 2)) * ENNReal.ofReal (Real.exp (2 * ε * ‖L x‖ ^ 2)) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h := norm_add_le (L x) m
    have h2 : ‖L x + m‖ ^ 2 ≤ 2 * ‖L x‖ ^ 2 + 2 * ‖m‖ ^ 2 := by
      nlinarith [norm_nonneg (L x), norm_nonneg m, norm_nonneg (L x + m), sq_nonneg (‖L x‖ - ‖m‖)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hε0]
  have hm : Measurable fun x : E => ENNReal.ofReal (Real.exp (2 * ε * ‖L x‖ ^ 2)) := by
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    have : Continuous fun x : E => L x := hLc
    fun_prop
  calc ∫⁻ x : E, ENNReal.ofReal (Real.exp (ε * ‖L x + m‖ ^ 2)) ∂(gam H)
      ≤ ∫⁻ x : E, ENNReal.ofReal (Real.exp (2 * ε * ‖m‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (2 * ε * ‖L x‖ ^ 2)) ∂(gam H) := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (2 * ε * ‖m‖ ^ 2)) *
          ∫⁻ x : E, ENNReal.ofReal (Real.exp (2 * ε * ‖L x‖ ^ 2)) ∂(gam H) :=
        lintegral_const_mul _ hm
    _ ≤ ENNReal.ofReal (Real.exp (2 * ε * ‖m‖ ^ 2)) * ENNReal.ofReal (Real.sqrt 2 ^ Module.finrank ℝ F) := by
        gcongr
        exact exp_normsq_core hH Hi hHi L hκ hLκ hε0 hε
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

end

end Gauss
end UVLean
