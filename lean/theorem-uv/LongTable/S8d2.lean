/- Reply 21, job C (part 11): `C3`, the Hölder self-improvement.  No `sorry`. -/
import Mathlib

open MeasureTheory ENNReal Finset

namespace UVLean
namespace Gauss
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem prod_rpow_eq {ι : Type*} (s : Finset ι) (M : ℝ≥0∞) (h0 : M ≠ 0) (htop : M ≠ ⊤) (w : ι → ℝ) :
    ∏ i ∈ s, M ^ w i = M ^ (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, ENNReal.rpow_add _ _ h0 htop]

section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- one-step Hölder: `E exp(ε Σ w X) ≤ Π (E e^{ε X_{f'}})^{w_{f'}}` when `Σ w ≤ 1` -/
theorem holder_step (P : Measure Ω) [IsProbabilityMeasure P] {I : Type*} [Fintype I]
    (X : I → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (ε : ℝ) (hε : 0 ≤ ε) (w : I → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (ε * ∑ i, w i * X i ω)) ∂P ≤
      ∏ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (ε * X i ω)) ∂P) ^ w i := by
  have key := ENNReal.lintegral_mul_prod_norm_pow_le (μ := P) (s := (Finset.univ : Finset I))
    (g := fun _ => (1 : ℝ≥0∞)) (f := fun i ω => ENNReal.ofReal (Real.exp (ε * X i ω)))
    aemeasurable_const (fun i _ => by
      have : Measurable fun ω => ENNReal.ofReal (Real.exp (ε * X i ω)) := by
        have := hX i; fun_prop
      exact this.aemeasurable)
    (1 - ∑ i, w i) (p := w) (by ring) (by linarith) (fun i _ => hw0 i)
  simp only [ENNReal.one_rpow, one_mul, lintegral_const, measure_univ, mul_one] at key
  refine le_trans (le_of_eq ?_) key
  refine lintegral_congr (fun ω => ?_)
  have : ∀ i, ENNReal.ofReal (Real.exp (ε * X i ω)) ^ w i =
      ENNReal.ofReal (Real.exp (ε * w i * X i ω)) := by
    intro i
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; ring
  simp_rw [this]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  rw [mul_sum]; refine sum_congr rfl (fun i _ => by ring)

/-- **C3**: self-improvement; moment bound `E e^{ε X_f} ≤ A²` and tail bound. -/
theorem holder_selfimprove (P : Measure Ω) [IsProbabilityMeasure P] {I : Type*} [Fintype I]
    [Nonempty I] (X : I → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hX0 : ∀ i ω, 0 ≤ X i ω)
    (ε A : ℝ) (hε : 0 ≤ ε) (hA : 1 ≤ A) (w : I → I → ℝ) (hw0 : ∀ f f', 0 ≤ w f f')
    (hw : ∀ f, ∑ f', w f f' ≤ 1 / 2)
    (hfin : ∀ f, ∫⁻ ω, ENNReal.ofReal (Real.exp (ε * X f ω)) ∂P < ⊤)
    (hineq : ∀ f, ∫⁻ ω, ENNReal.ofReal (Real.exp (ε * X f ω)) ∂P ≤
      ENNReal.ofReal A * ∫⁻ ω, ENNReal.ofReal (Real.exp (ε * ∑ f', w f f' * X f' ω)) ∂P) :
    (∀ f, ∫⁻ ω, ENNReal.ofReal (Real.exp (ε * X f ω)) ∂P ≤ ENNReal.ofReal (A ^ 2)) ∧
    (∀ f (t : ℝ), P {ω | t < X f ω} ≤ ENNReal.ofReal (A ^ 2 * Real.exp (-(ε * t)))) := by
  set Mf : I → ℝ≥0∞ := fun f => ∫⁻ ω, ENNReal.ofReal (Real.exp (ε * X f ω)) ∂P with hMf
  have hM1 : ∀ f, 1 ≤ Mf f := by
    intro f
    have : ∫⁻ ω, (1 : ℝ≥0∞) ∂P ≤ Mf f := lintegral_mono (fun ω => by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith [hX0 f ω])))
    simpa using this
  obtain ⟨f₀, -, hf₀⟩ := Finset.exists_max_image (Finset.univ : Finset I) Mf Finset.univ_nonempty
  set M := Mf f₀ with hMdef
  have hMle : ∀ f, Mf f ≤ M := fun f => hf₀ f (Finset.mem_univ f)
  have hMtop : M ≠ ⊤ := (hfin f₀).ne
  have hMge : 1 ≤ M := hM1 f₀
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le hMge).ne'

  -- M ≤ A * M^(1/2)
  have step : M ≤ ENNReal.ofReal A * M ^ (1 / 2 : ℝ) := by
    refine (hineq f₀).trans ?_
    gcongr
    refine (holder_step P X hX ε hε (w f₀) (hw0 f₀) (by linarith [hw f₀])).trans ?_
    calc ∏ i, (Mf i) ^ w f₀ i ≤ ∏ i, M ^ w f₀ i :=
          Finset.prod_le_prod' (fun i _ => ENNReal.rpow_le_rpow (hMle i) (hw0 f₀ i))
      _ = M ^ (∑ i, w f₀ i) := prod_rpow_eq _ M hM0 hMtop _
      _ ≤ M ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hMge (hw f₀)
  have hhalf0 : M ^ (1 / 2 : ℝ) ≠ 0 := by
    intro h; rw [ENNReal.rpow_eq_zero_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hM0 h1
    · norm_num at h2
  have hhalftop : M ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hMtop
  have hMsq : M = M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add _ _ hM0 hMtop]; norm_num
  have hsqrt : M ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal A := by
    have h2 : M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) ≤ M ^ (1 / 2 : ℝ) * ENNReal.ofReal A := by
      rw [← hMsq, mul_comm]; exact step
    exact (ENNReal.mul_le_mul_iff_right hhalf0 hhalftop).1 h2
  have hMA : M ≤ ENNReal.ofReal (A ^ 2) := by
    rw [hMsq, pow_two, ENNReal.ofReal_mul (by linarith)]
    exact mul_le_mul' hsqrt hsqrt
  have hall : ∀ f, Mf f ≤ ENNReal.ofReal (A ^ 2) := fun f => (hMle f).trans hMA
  refine ⟨hall, fun f t => ?_⟩
  -- Markov
  have hmeas : Measurable fun ω => ENNReal.ofReal (Real.exp (ε * X f ω)) := by
    have := hX f; fun_prop
  have hsub : {ω | t < X f ω} ⊆ {ω | ENNReal.ofReal (Real.exp (ε * t)) ≤
      ENNReal.ofReal (Real.exp (ε * X f ω))} := fun ω hω => by
    simp only [Set.mem_setOf_eq] at hω ⊢
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
  have hmk := mul_meas_ge_le_lintegral hmeas (ENNReal.ofReal (Real.exp (ε * t))) (μ := P)
  have h1 : P {ω | t < X f ω} * ENNReal.ofReal (Real.exp (ε * t)) ≤ ENNReal.ofReal (A ^ 2) := by
    rw [mul_comm]
    exact ((mul_le_mul_right (measure_mono hsub) _).trans hmk).trans (hall f)
  have hpos : (0 : ℝ) < Real.exp (ε * t) := Real.exp_pos _
  have e : ENNReal.ofReal (A ^ 2 * Real.exp (-(ε * t))) =
      ENNReal.ofReal (A ^ 2) / ENNReal.ofReal (Real.exp (ε * t)) := by
    rw [← ENNReal.ofReal_div_of_pos hpos, Real.exp_neg, div_eq_mul_inv]
  rw [e, ENNReal.le_div_iff_mul_le (Or.inl (by simp [Real.exp_pos])) (Or.inl ENNReal.ofReal_ne_top)]
  exact h1

end

end Gauss
end UVLean
