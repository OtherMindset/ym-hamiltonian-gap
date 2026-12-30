/- Reply 25, C4 (abstract part 2): the Gaussian perturbation estimate. No `sorry`.
`∫ w F e^ρ / ∫ w F` is within `δ(1+T) + 2η` in the logarithm, `η = 2^{d/2} e^{2Λ+1-T/8}`. -/
import LongTable.S11u2

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 1600000 in
theorem gauss_perturb {s : E → ℝ} (hs : PD s) {F ρ : E → ℝ} (hFm : Measurable F) (hρm : Measurable ρ)
    {Λ δ T : ℝ} (hΛ : 0 ≤ Λ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hT : 0 ≤ T)
    (hF : ∀ x, Real.exp (-Λ) ≤ F x ∧ F x ≤ Real.exp Λ) (hρ : ∀ x, |ρ x| ≤ δ * (1 + s x))
    (hη : (Real.sqrt 2) ^ finrank ℝ E * Real.exp (2 * Λ + 1 - T / 8) ≤ 1 / 2) :
    0 < ∫ x, gw s x * F x ∂μ ∧ 0 < ∫ x, gw s x * F x * Real.exp (ρ x) ∂μ ∧
    |Real.log ((∫ x, gw s x * F x * Real.exp (ρ x) ∂μ) / ∫ x, gw s x * F x ∂μ)| ≤
      δ * (1 + T) + 2 * ((Real.sqrt 2) ^ finrank ℝ E * Real.exp (2 * Λ + 1 - T / 8)) := by
  set d := finrank ℝ E with hd
  set Z := Zg μ s with hZ
  have hZpos : 0 < Z := Zg_pos μ hs
  set q : ℝ := (Real.sqrt 2) ^ d * Z with hq
  set η : ℝ := (Real.sqrt 2) ^ d * Real.exp (2 * Λ + 1 - T / 8) with hηdef
  have hsm : Measurable s := hs.cont.measurable
  have hS : MeasurableSet {x | s x ≤ T} := measurableSet_le hsm measurable_const
  have hSc : MeasurableSet {x | T < s x} := measurableSet_lt measurable_const hsm
  have hcompl : {x | s x ≤ T}ᶜ = {x | T < s x} := by ext x; simp
  have hw := gw_integrable μ hs
  have hwpos : ∀ x, 0 < gw s x := fun x => Real.exp_pos _
  have hFpos : ∀ x, 0 < F x := fun x => lt_of_lt_of_le (Real.exp_pos _) (hF x).1
  -- integrability
  have iwF : Integrable (fun x => gw s x * F x) μ := by
    refine (hw.mul_const (Real.exp Λ)).mono' ((hw.aestronglyMeasurable).mul hFm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (hwpos x) (hFpos x))]
    exact mul_le_mul_of_nonneg_left (hF x).2 (hwpos x).le
  have i38 : Integrable (fun x => Real.exp (-((3 / 8) * s x))) μ := hs.integrable μ (by norm_num)
  have hgb : ∀ x, gw s x * F x * Real.exp (ρ x) ≤ Real.exp Λ * Real.exp δ * Real.exp (-((3 / 8) * s x)) := by
    intro x
    have h1 : Real.exp (ρ x) ≤ Real.exp (δ * (1 + s x)) := Real.exp_le_exp.2 ((le_abs_self _).trans (hρ x))
    have h2 : gw s x * F x * Real.exp (ρ x) ≤ gw s x * Real.exp Λ * Real.exp (δ * (1 + s x)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hF x).2 (hwpos x).le) h1 (Real.exp_pos _).le
        (by have := hwpos x; positivity)
    refine h2.trans ?_
    simp only [gw, ← Real.exp_add]
    have hsx : 0 ≤ s x := hs.nonneg x
    exact Real.exp_le_exp.2 (by nlinarith [hδ, hsx])
  have ig : Integrable (fun x => gw s x * F x * Real.exp (ρ x)) μ := by
    refine ((i38.const_mul (Real.exp Λ * Real.exp δ))).mono'
      ((hw.aestronglyMeasurable.mul hFm.aestronglyMeasurable).mul (Real.measurable_exp.comp hρm).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos (hwpos x) (hFpos x)) (Real.exp_pos _))]
    have := hgb x; linarith [mul_assoc (Real.exp Λ) (Real.exp δ) (Real.exp (-((3 / 8) * s x)))]
  -- A
  set A : ℝ := ∫ x, gw s x * F x ∂μ with hA
  have hAlb : Real.exp (-Λ) * Z ≤ A := by
    rw [hZ]; unfold Zg
    rw [← integral_const_mul]
    refine integral_mono (hw.const_mul _) iwF fun x => ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hF x).1 (hwpos x).le
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hAlb
  have hqA : q ≤ Real.exp Λ * (Real.sqrt 2) ^ d * A := by
    have : Z ≤ Real.exp Λ * A := by
      have := mul_le_mul_of_nonneg_left hAlb (Real.exp_pos Λ).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    rw [hq]; nlinarith [pow_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)) d]
  -- tail of `wF`
  set τ : ℝ := ∫ x in {x | T < s x}, gw s x * F x ∂μ with hτ
  have hτle : τ ≤ η * A := by
    have h1 : τ ≤ ∫ x in {x | T < s x}, Real.exp Λ * gw s x ∂μ :=
      setIntegral_mono_on iwF.integrableOn (hw.const_mul _).integrableOn hSc fun x _ => by
        rw [mul_comm (Real.exp Λ)]; exact mul_le_mul_of_nonneg_left (hF x).2 (hwpos x).le
    rw [integral_const_mul] at h1
    have h2 := tail_quarter μ hs T
    have h3 : τ ≤ Real.exp Λ * (Real.exp (-(T / 4)) * q) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    have h4 : Real.exp (-(T / 4)) ≤ Real.exp (-(T / 8)) := Real.exp_le_exp.2 (by linarith)
    have hsq : 0 < (Real.sqrt 2) ^ d := by positivity
    calc τ ≤ Real.exp Λ * (Real.exp (-(T / 4)) * q) := h3
      _ ≤ Real.exp Λ * (Real.exp (-(T / 8)) * (Real.exp Λ * (Real.sqrt 2) ^ d * A)) := by
          gcongr
      _ ≤ η * A := by
          have : η = (Real.sqrt 2) ^ d * (Real.exp Λ * Real.exp Λ * Real.exp 1 * Real.exp (-(T / 8))) := by
            rw [hηdef, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
          rw [this]
          have h1' : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
          have : 0 ≤ Real.exp Λ * Real.exp Λ * Real.exp (-(T / 8)) * (Real.sqrt 2) ^ d * A := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h1' this]
  -- the integral over `S` of `wF`
  have hSsplit : ∫ x in {x | s x ≤ T}, gw s x * F x ∂μ + τ = A := by
    rw [hτ, ← hcompl]; exact integral_add_compl hS iwF
  have hSnn : 0 ≤ ∫ x in {x | s x ≤ T}, gw s x * F x ∂μ :=
    setIntegral_nonneg hS fun x _ => (mul_pos (hwpos x) (hFpos x)).le
  have hτnn : 0 ≤ τ := setIntegral_nonneg hSc fun x _ => (mul_pos (hwpos x) (hFpos x)).le
  -- bounds for `I`
  set I : ℝ := ∫ x, gw s x * F x * Real.exp (ρ x) ∂μ with hI
  have hIsplit : ∫ x in {x | s x ≤ T}, gw s x * F x * Real.exp (ρ x) ∂μ +
      ∫ x in {x | T < s x}, gw s x * F x * Real.exp (ρ x) ∂μ = I := by
    rw [hI, ← hcompl]; exact integral_add_compl hS ig
  have hIS_lo : Real.exp (-(δ * (1 + T))) * ∫ x in {x | s x ≤ T}, gw s x * F x ∂μ ≤
      ∫ x in {x | s x ≤ T}, gw s x * F x * Real.exp (ρ x) ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (iwF.const_mul _).integrableOn ig.integrableOn hS fun x hx => ?_
    simp only [Set.mem_setOf_eq] at hx
    have : -(δ * (1 + T)) ≤ ρ x := by
      have := hρ x; have := neg_abs_le (ρ x)
      nlinarith [hs.nonneg x]
    have h1 : Real.exp (-(δ * (1 + T))) ≤ Real.exp (ρ x) := Real.exp_le_exp.2 this
    have := mul_pos (hwpos x) (hFpos x)
    nlinarith [mul_le_mul_of_nonneg_left h1 this.le]
  have hIS_hi : ∫ x in {x | s x ≤ T}, gw s x * F x * Real.exp (ρ x) ∂μ ≤
      Real.exp (δ * (1 + T)) * ∫ x in {x | s x ≤ T}, gw s x * F x ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ig.integrableOn (iwF.const_mul _).integrableOn hS fun x hx => ?_
    simp only [Set.mem_setOf_eq] at hx
    have : ρ x ≤ δ * (1 + T) := by
      have := hρ x; have := le_abs_self (ρ x)
      nlinarith [hs.nonneg x]
    have h1 : Real.exp (ρ x) ≤ Real.exp (δ * (1 + T)) := Real.exp_le_exp.2 this
    have := mul_pos (hwpos x) (hFpos x)
    nlinarith [mul_le_mul_of_nonneg_left h1 this.le]
  have hItail_nn : 0 ≤ ∫ x in {x | T < s x}, gw s x * F x * Real.exp (ρ x) ∂μ :=
    setIntegral_nonneg hSc fun x _ => (mul_pos (mul_pos (hwpos x) (hFpos x)) (Real.exp_pos _)).le
  have hItail : ∫ x in {x | T < s x}, gw s x * F x * Real.exp (ρ x) ∂μ ≤ η * A := by
    have h1 : ∫ x in {x | T < s x}, gw s x * F x * Real.exp (ρ x) ∂μ ≤
        ∫ x in {x | T < s x}, Real.exp Λ * Real.exp δ * Real.exp (-((3 / 8) * s x)) ∂μ :=
      setIntegral_mono_on ig.integrableOn (i38.const_mul _).integrableOn hSc fun x _ => hgb x
    rw [integral_const_mul] at h1
    have h2 := tail_threeeighth μ hs T
    have hsq : 0 < (Real.sqrt 2) ^ d := by positivity
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.exp Λ * Real.exp δ))
    refine h3.trans ?_
    have e : η = (Real.sqrt 2) ^ d * (Real.exp Λ * Real.exp Λ * Real.exp 1 * Real.exp (-(T / 8))) := by
      rw [hηdef, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have hδ1 : Real.exp δ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    have hq' : Real.exp (-(T / 8)) * q ≤ Real.exp (-(T / 8)) * (Real.exp Λ * (Real.sqrt 2) ^ d * A) :=
      mul_le_mul_of_nonneg_left hqA (Real.exp_pos _).le
    calc Real.exp Λ * Real.exp δ * (Real.exp (-(T / 8)) * q)
        ≤ Real.exp Λ * Real.exp 1 * (Real.exp (-(T / 8)) * (Real.exp Λ * (Real.sqrt 2) ^ d * A)) := by
          gcongr
      _ = η * A := by rw [e]; ring
  -- assemble
  have hupper : I ≤ (Real.exp (δ * (1 + T)) + η) * A := by
    have := hIS_hi
    nlinarith [mul_le_mul_of_nonneg_left hSsplit.le (Real.exp_pos (δ * (1 + T))).le,
      Real.exp_pos (δ * (1 + T))]
  have hlower : Real.exp (-(δ * (1 + T))) * ((1 - η) * A) ≤ I := by
    have h1 : A - τ ≤ ∫ x in {x | s x ≤ T}, gw s x * F x ∂μ := by linarith
    have h2 : (1 - η) * A ≤ A - τ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(δ * (1 + T)))).le,
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(δ * (1 + T)))).le]
  have hη0 : 0 ≤ η := by positivity
  have hη12 : η ≤ 1 / 2 := hη
  -- logarithms
  have hIpos : 0 < I := by
    refine lt_of_lt_of_le ?_ hlower
    have : 0 < 1 - η := by linarith
    positivity
  have hup : I / A ≤ Real.exp (δ * (1 + T) + η) := by
    rw [div_le_iff₀ hApos, Real.exp_add]
    refine hupper.trans ?_
    have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
    have h0 : 1 ≤ Real.exp (δ * (1 + T)) := Real.one_le_exp (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (δ * (1 + T))).le]
  have hlo : Real.exp (-(δ * (1 + T)) - 2 * η) ≤ I / A := by
    rw [le_div_iff₀ hApos, sub_eq_add_neg, Real.exp_add]
    have h1 : Real.exp (-(2 * η)) ≤ 1 - η := by
      have h2 : 1 + 2 * η ≤ Real.exp (2 * η) := by linarith [Real.add_one_le_exp (2 * η)]
      have key : 1 ≤ (1 - η) * Real.exp (2 * η) := by
        nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - η)]
      have e : Real.exp (-(2 * η)) * Real.exp (2 * η) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [mul_le_mul_of_nonneg_left key (Real.exp_pos (-(2 * η))).le]
    calc Real.exp (-(δ * (1 + T))) * Real.exp (-(2 * η)) * A
        ≤ Real.exp (-(δ * (1 + T))) * ((1 - η) * A) := by
          rw [mul_assoc]; gcongr
      _ ≤ I := hlower
  have hlog_up : Real.log (I / A) ≤ δ * (1 + T) + η := by
    rw [← Real.log_exp (δ * (1 + T) + η)]
    exact Real.log_le_log (div_pos hIpos hApos) hup
  have hlog_lo : -(δ * (1 + T)) - 2 * η ≤ Real.log (I / A) := by
    rw [← Real.log_exp (-(δ * (1 + T)) - 2 * η)]
    exact Real.log_le_log (Real.exp_pos _) hlo
  refine ⟨hApos, hIpos, ?_⟩
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hδ0 (by linarith : 0 ≤ 1 + T)]

end Gauss
end UVLean
