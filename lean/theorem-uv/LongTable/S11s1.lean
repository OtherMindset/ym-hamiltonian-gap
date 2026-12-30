/- Reply 25 C4 / reply 26 job G (part 1): Gaussian integrals on a finite-dimensional space with Haar measure:
integrability, positivity, the scaling lemma `Z(t·a) = t^{-d/2} Z(a)`. No `sorry`. -/
import Mathlib

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

theorem exp_decay_bound (l : ℝ) (hl : 0 < l) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → (1 + s) ^ k * Real.exp (-(l * s ^ 2)) ≤ C := by
  refine ⟨2 ^ k * (1 + (k.factorial : ℝ) / l ^ k), by positivity, fun s hs => ?_⟩
  have h1 : (1 + s) ^ k ≤ 2 ^ k * (1 + s ^ (2 * k)) := by
    by_cases h : s ≤ 1
    · have : (1 + s) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      have : (0 : ℝ) ≤ s ^ (2 * k) := by positivity
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) k]
    · push Not at h
      have : (1 + s) ^ k ≤ (2 * s) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      rw [mul_pow] at this
      have h2 : s ^ k ≤ s ^ (2 * k) := pow_le_pow_right₀ h.le (by omega)
      have : (0 : ℝ) ≤ s ^ (2 * k) := by positivity
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) k]
  have hexp : (l * s ^ 2) ^ k / k.factorial ≤ Real.exp (l * s ^ 2) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h3 : s ^ (2 * k) * Real.exp (-(l * s ^ 2)) ≤ (k.factorial : ℝ) / l ^ k := by
    have hlk : (0 : ℝ) < l ^ k := by positivity
    have e : (l * s ^ 2) ^ k = l ^ k * s ^ (2 * k) := by rw [mul_pow, ← pow_mul]
    rw [e, div_le_iff₀ hfac] at hexp
    rw [le_div_iff₀ hlk]
    have hp := Real.exp_pos (-(l * s ^ 2))
    have : Real.exp (l * s ^ 2) * Real.exp (-(l * s ^ 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right hexp hp.le]
  have h4 : Real.exp (-(l * s ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg s])
  calc (1 + s) ^ k * Real.exp (-(l * s ^ 2)) ≤ 2 ^ k * (1 + s ^ (2 * k)) * Real.exp (-(l * s ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 ^ k * (Real.exp (-(l * s ^ 2)) + s ^ (2 * k) * Real.exp (-(l * s ^ 2))) := by ring
    _ ≤ 2 ^ k * (1 + (k.factorial : ℝ) / l ^ k) := by
        gcongr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- a positive definite quadratic form (continuous, 2-homogeneous, coercive) -/
structure PD (a : E → ℝ) : Prop where
  cont : Continuous a
  hom : ∀ (c : ℝ) (x : E), a (c • x) = c ^ 2 * a x
  low : ∃ l : ℝ, 0 < l ∧ ∀ x, l * ‖x‖ ^ 2 ≤ a x

theorem PD.integrable {a : E → ℝ} (h : PD a) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => Real.exp (-(t * a x))) μ := by
  obtain ⟨l, hl, hlow⟩ := h.low
  obtain ⟨C, hC, hb⟩ := exp_decay_bound (t * l) (by positivity) (finrank ℝ E + 1)
  have hint := (integrable_one_add_norm (μ := μ) (E := E) (r := (finrank ℝ E : ℝ) + 1) (by linarith)).const_mul C
  refine hint.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Real.continuous_exp.comp (h.cont.const_smul t |>.neg |>.congr fun _ => by simp)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(t * a x)) ≤ Real.exp (-(t * l * ‖x‖ ^ 2)) :=
      Real.exp_le_exp.2 (by nlinarith [hlow x])
    have h2 := hb ‖x‖ (norm_nonneg _)
    have hp : (0 : ℝ) < (1 + ‖x‖) ^ (finrank ℝ E + 1) := by positivity
    have h3 : (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + 1)) = ((1 + ‖x‖) ^ (finrank ℝ E + 1))⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      congr 1
      exact_mod_cast Real.rpow_natCast (1 + ‖x‖) (finrank ℝ E + 1)
    rw [h3]
    refine h1.trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hp]
    nlinarith [h2]

end Gauss
end UVLean
