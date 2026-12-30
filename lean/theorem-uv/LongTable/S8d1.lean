/- Reply 21, job C (part 10): `C2`, density perturbation.  No `sorry`. -/
import Mathlib

open MeasureTheory ENNReal

namespace UVLean
namespace Gauss
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- the normalising constant `Z = ∫ e^{-r} dν` -/
noncomputable def ZZ (ν : Measure Ω) (r : Ω → ℝ) : ℝ := ∫ ω, Real.exp (-r ω) ∂ν

/-- `μ = e^{-r} ν / ∫ e^{-r} dν` -/
noncomputable def muR (ν : Measure Ω) (r : Ω → ℝ) : Measure Ω :=
  ν.withDensity (fun ω => ENNReal.ofReal (Real.exp (-r ω) / ZZ ν r))

theorem exp_two_le (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) : Real.exp q - 1 ≤ 2 * q := by
  have h2 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have h3 : Real.exp q * (1 - q) ≤ 1 := by
    calc Real.exp q * (1 - q) ≤ Real.exp q * Real.exp (-q) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp q ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 h1
  have h5 : Real.exp (1 / 2) < 1.7 := by
    have := Real.exp_one_lt_d9
    have h6 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  nlinarith [Real.exp_pos q]

variable (ν : Measure Ω) [IsProbabilityMeasure ν] (r : Ω → ℝ) (δ : ℝ)

theorem ZZ_bounds (hr : Measurable r) (hrb : ∀ ω, |r ω| ≤ δ) :
    Real.exp (-δ) ≤ ZZ ν r ∧ ZZ ν r ≤ Real.exp δ := by
  have hint : Integrable (fun ω => Real.exp (-r ω)) ν :=
    Integrable.of_bound (by fun_prop) (Real.exp δ) (Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by linarith [abs_le.1 (hrb ω)])))
  constructor
  · have := integral_mono (integrable_const (Real.exp (-δ))) hint (fun ω =>
      Real.exp_le_exp.2 (by linarith [abs_le.1 (hrb ω)]))
    simpa [ZZ] using this
  · have := integral_mono hint (integrable_const (Real.exp δ)) (fun ω =>
      Real.exp_le_exp.2 (by linarith [abs_le.1 (hrb ω)]))
    simpa [ZZ] using this

/-- the density `ρ = e^{-r}/Z` -/
theorem rho_bounds (hr : Measurable r) (hδ : 0 ≤ δ) (hrb : ∀ ω, |r ω| ≤ δ) (ω : Ω) :
    Real.exp (-(2 * δ)) ≤ Real.exp (-r ω) / ZZ ν r ∧ Real.exp (-r ω) / ZZ ν r ≤ Real.exp (2 * δ) := by
  obtain ⟨hZ1, hZ2⟩ := ZZ_bounds ν r δ hr hrb
  have hZ : 0 < ZZ ν r := lt_of_lt_of_le (Real.exp_pos _) hZ1
  have hω := abs_le.1 (hrb ω)
  constructor
  · rw [le_div_iff₀ hZ]
    calc Real.exp (-(2 * δ)) * ZZ ν r ≤ Real.exp (-(2 * δ)) * Real.exp δ := by gcongr
      _ = Real.exp (-δ) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-r ω) := Real.exp_le_exp.2 (by linarith)
  · rw [div_le_iff₀ hZ]
    calc Real.exp (-r ω) ≤ Real.exp δ := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (2 * δ) * Real.exp (-δ) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * δ) * ZZ ν r := by gcongr

theorem muR_measure_le (hr : Measurable r) (hδ : 0 ≤ δ) (hrb : ∀ ω, |r ω| ≤ δ) (A : Set Ω)
    (hA : MeasurableSet A) :
    ENNReal.ofReal (Real.exp (-(2 * δ))) * ν A ≤ muR ν r A ∧
      muR ν r A ≤ ENNReal.ofReal (Real.exp (2 * δ)) * ν A := by
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (-r ω) / ZZ ν r) := by fun_prop
  rw [muR, withDensity_apply _ hA]
  constructor
  · calc ENNReal.ofReal (Real.exp (-(2 * δ))) * ν A
        = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(2 * δ))) ∂ν := by
          rw [setLIntegral_const]
      _ ≤ _ := lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (rho_bounds ν r δ hr hδ hrb ω).1)
  · calc _ ≤ ∫⁻ ω in A, ENNReal.ofReal (Real.exp (2 * δ)) ∂ν :=
          lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (rho_bounds ν r δ hr hδ hrb ω).2)
      _ = _ := by rw [setLIntegral_const]

theorem muR_prob (hr : Measurable r) (hδ : 0 ≤ δ) (hrb : ∀ ω, |r ω| ≤ δ) :
    IsProbabilityMeasure (muR ν r) := by
  constructor
  obtain ⟨hZ1, hZ2⟩ := ZZ_bounds ν r δ hr hrb
  have hZ : 0 < ZZ ν r := lt_of_lt_of_le (Real.exp_pos _) hZ1
  have hint : Integrable (fun ω => Real.exp (-r ω)) ν :=
    Integrable.of_bound (by fun_prop) (Real.exp δ) (Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by linarith [abs_le.1 (hrb ω)])))
  rw [muR, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (Filter.Eventually.of_forall (fun ω => by positivity))]
  rw [integral_div]
  have : (∫ ω, Real.exp (-r ω) ∂ν) = ZZ ν r := rfl
  rw [this, div_self hZ.ne']; simp

theorem bdd_int {g : Ω → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ ω, |g ω| ≤ C) : Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall (fun ω => by
    simpa [Real.norm_eq_abs] using hC ω))

theorem muR_integral (hr : Measurable r) (hδ : 0 ≤ δ) (hrb : ∀ ω, |r ω| ≤ δ) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(muR ν r) = ∫ ω, Real.exp (-r ω) / ZZ ν r * f ω ∂ν := by
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (-r ω) / ZZ ν r) := by fun_prop
  rw [muR, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
  obtain ⟨hZ1, _⟩ := ZZ_bounds ν r δ hr hrb
  have hZ : 0 < ZZ ν r := lt_of_lt_of_le (Real.exp_pos _) hZ1
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- **C2** (b): `|μ f - ν f| ≤ 4 δ` for `|f| ≤ 1`, `δ ≤ 1/4`. -/
theorem muR_f_bound (hr : Measurable r) (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4) (hrb : ∀ ω, |r ω| ≤ δ)
    {f : Ω → ℝ} (hf : Measurable f) (hf1 : ∀ ω, |f ω| ≤ 1) :
    |∫ ω, f ω ∂(muR ν r) - ∫ ω, f ω ∂ν| ≤ 4 * δ := by
  obtain ⟨hZ1, hZ2⟩ := ZZ_bounds ν r δ hr hrb
  have hZ : 0 < ZZ ν r := lt_of_lt_of_le (Real.exp_pos _) hZ1
  have hρm : Measurable fun ω => Real.exp (-r ω) / ZZ ν r := by fun_prop
  have hρb : ∀ ω, |Real.exp (-r ω) / ZZ ν r - 1| ≤ 4 * δ := by
    intro ω
    obtain ⟨b1, b2⟩ := rho_bounds ν r δ hr hδ hrb ω
    have e1 := exp_two_le (2 * δ) (by linarith) (by linarith)
    have e2 : Real.exp (-(2 * δ)) ≥ 1 - 2 * δ := by linarith [Real.add_one_le_exp (-(2 * δ))]
    rw [abs_le]; constructor <;> linarith
  have hi1 : Integrable (fun ω => Real.exp (-r ω) / ZZ ν r * f ω) ν := by
    refine bdd_int ν (hρm.mul hf) (Real.exp (2 * δ)) (fun ω => ?_)
    rw [abs_mul]
    have := rho_bounds ν r δ hr hδ hrb ω
    have hp : 0 ≤ Real.exp (-r ω) / ZZ ν r := by positivity
    rw [abs_of_nonneg hp]
    calc _ ≤ Real.exp (2 * δ) * 1 := mul_le_mul this.2 (hf1 ω) (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := mul_one _
  have hi2 : Integrable f ν := bdd_int ν hf 1 hf1
  rw [muR_integral ν r δ hr hδ hrb, ← integral_sub hi1 hi2]
  have hpt : ∀ ω, |Real.exp (-r ω) / ZZ ν r * f ω - f ω| ≤ 4 * δ := by
    intro ω
    have : Real.exp (-r ω) / ZZ ν r * f ω - f ω = (Real.exp (-r ω) / ZZ ν r - 1) * f ω := by ring
    rw [this, abs_mul]
    calc _ ≤ 4 * δ * 1 := mul_le_mul (hρb ω) (hf1 ω) (abs_nonneg _) (by linarith)
      _ = _ := mul_one _
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun ω => Real.exp (-r ω) / ZZ ν r * f ω - f ω)
    (C := 4 * δ) (Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hpt ω))
  simpa using this

/-- **C2** (c): `|-log Z - ∫ r dν| ≤ δ²`. -/
theorem muR_log_bound (hr : Measurable r) (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4) (hrb : ∀ ω, |r ω| ≤ δ) :
    |-Real.log (ZZ ν r) - ∫ ω, r ω ∂ν| ≤ δ ^ 2 := by
  obtain ⟨hZ1, hZ2⟩ := ZZ_bounds ν r δ hr hrb
  have hZ : 0 < ZZ ν r := lt_of_lt_of_le (Real.exp_pos _) hZ1
  set m := ∫ ω, r ω ∂ν with hm
  have hri : Integrable r ν := bdd_int ν hr δ hrb
  have hmb : |m| ≤ δ := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := r) (C := δ)
      (Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hrb ω))
    simpa [hm] using this
  have hsb : ∀ ω, |r ω - m| ≤ 2 * δ := fun ω => by
    have := abs_sub (r ω) m; linarith [hrb ω]
  have hsm : Measurable fun ω => r ω - m := hr.sub measurable_const
  have hsi : Integrable (fun ω => r ω - m) ν := hri.sub (integrable_const m)
  have hs0 : ∫ ω, (r ω - m) ∂ν = 0 := by
    rw [integral_sub hri (integrable_const m)]; simp [hm]
  -- second moment
  have hr2i : Integrable (fun ω => r ω ^ 2) ν := bdd_int ν (hr.pow_const 2) (δ ^ 2) (fun ω => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hrb ω) 2 |>.trans_eq' (by rw [sq_abs]))
  have hr2 : ∫ ω, r ω ^ 2 ∂ν ≤ δ ^ 2 := by
    have := integral_mono hr2i (integrable_const (δ ^ 2)) (fun ω => by
      have := hrb ω
      have h2 : r ω ^ 2 = |r ω| ^ 2 := (sq_abs _).symm
      rw [h2]; exact pow_le_pow_left₀ (abs_nonneg _) this 2)
    simpa using this
  have hvar : ∫ ω, (r ω - m) ^ 2 ∂ν = ∫ ω, r ω ^ 2 ∂ν - m ^ 2 := by
    have I1 : Integrable (fun ω => r ω ^ 2 - 2 * m * r ω) ν := hr2i.sub (hri.const_mul (2 * m))
    have I2 : Integrable (fun ω => 2 * m * r ω) ν := hri.const_mul (2 * m)
    have : ∀ ω, (r ω - m) ^ 2 = (r ω ^ 2 - 2 * m * r ω) + m ^ 2 := fun ω => by ring
    simp_rw [this]
    have e1 := integral_add (μ := ν) I1 (integrable_const (m ^ 2))
    have e2 := integral_sub (μ := ν) hr2i I2
    have e3 := integral_const_mul (μ := ν) (2 * m) r
    rw [e1, e2, e3]
    simp [hm]; ring
  have hs2 : ∫ ω, (r ω - m) ^ 2 ∂ν ≤ δ ^ 2 := by rw [hvar]; nlinarith [sq_nonneg m]
  -- W = ∫ e^{-s}
  set W := ∫ ω, Real.exp (-(r ω - m)) ∂ν with hW
  have hei : Integrable (fun ω => Real.exp (-(r ω - m))) ν :=
    bdd_int ν (by fun_prop) (Real.exp (2 * δ)) (fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by linarith [abs_le.1 (hsb ω)]))
  have hZW : ZZ ν r = Real.exp (-m) * W := by
    unfold ZZ
    rw [hW, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
    simp only
    rw [← Real.exp_add]; congr 1; ring
  have hW1 : 1 ≤ W := by
    have I1 : Integrable (fun ω => 1 - (r ω - m)) ν := (integrable_const (1 : ℝ)).sub hsi
    have hmo := integral_mono (μ := ν) I1 hei (fun ω => by
      have := Real.add_one_le_exp (-(r ω - m)); show 1 - (r ω - m) ≤ _; linarith)
    have e := integral_sub (μ := ν) (integrable_const (1 : ℝ)) hsi
    rw [e, hs0] at hmo
    have h1 : ∫ ω, (1:ℝ) ∂ν = 1 := by simp
    rw [h1] at hmo
    have h2 : (1:ℝ) - 0 ≤ W := hmo
    linarith
  have hs2i : Integrable (fun ω => (r ω - m) ^ 2) ν := bdd_int ν (hsm.pow_const 2) ((2 * δ) ^ 2)
    (fun ω => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsb ω) 2)
  have hW2 : W ≤ 1 + δ ^ 2 := by
    have I1 : Integrable (fun ω => 1 - (r ω - m)) ν := (integrable_const (1 : ℝ)).sub hsi
    have I3 : Integrable (fun ω => (1 - (r ω - m)) + (r ω - m) ^ 2) ν := I1.add hs2i
    have hmo := integral_mono (μ := ν) hei I3 (fun ω => by
      have hb : |r ω - m| ≤ 1 := by linarith [hsb ω]
      have := Real.abs_exp_sub_one_sub_id_le (x := -(r ω - m)) (by rw [abs_neg]; exact hb)
      have h2 := (abs_le.1 this).2
      show _ ≤ (1 - (r ω - m)) + (r ω - m) ^ 2
      nlinarith [sq_nonneg (r ω - m)])
    have e := integral_add (μ := ν) I1 hs2i
    have e' := integral_sub (μ := ν) (integrable_const (1 : ℝ)) hsi
    rw [e, e', hs0] at hmo
    have h1 : ∫ ω, (1:ℝ) ∂ν = 1 := by simp
    rw [h1] at hmo
    show W ≤ 1 + δ ^ 2
    linarith
  have hlog : -Real.log (ZZ ν r) - m = -Real.log W := by
    rw [hZW, Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]; ring
  rw [hlog, abs_neg, abs_of_nonneg (Real.log_nonneg hW1)]
  calc Real.log W ≤ W - 1 := Real.log_le_sub_one_of_pos (by linarith)
    _ ≤ δ ^ 2 := by linarith

end

end Gauss
end UVLean
