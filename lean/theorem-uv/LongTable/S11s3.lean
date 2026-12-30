/- Reply 26, job G3: Gaussian laws of two comparable forms. No `sorry`. -/
import LongTable.S11s2

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- expectation under the Gaussian law `∝ e^{-a/2}` -/
noncomputable def Eav (a : E → ℝ) (f : E → ℝ) : ℝ := ∫ x, f x * (gw a x / Zg μ a) ∂μ

theorem close_of_common {p0 p1 p2 f : E → ℝ} {θ : ℝ} (hθ : θ ≤ 1)
    (i0 : Integrable p0 μ) (i1 : Integrable p1 μ) (i2 : Integrable p2 μ)
    (m0 : ∫ x, p0 x ∂μ = 1) (m1 : ∫ x, p1 x ∂μ = 1) (m2 : ∫ x, p2 x ∂μ = 1)
    (hp0 : ∀ x, 0 ≤ p0 x) (hθ0 : 0 ≤ θ) (h1 : ∀ x, θ * p0 x ≤ p1 x) (h2 : ∀ x, θ * p0 x ≤ p2 x)
    (hf : Measurable f) (hfb : ∀ x, |f x| ≤ 1) :
    |∫ x, f x * p1 x ∂μ - ∫ x, f x * p2 x ∂μ| ≤ 2 * (1 - θ) := by
  have bnd : ∀ {p : E → ℝ}, Integrable p μ → ∫ x, p x ∂μ = 1 → (∀ x, θ * p0 x ≤ p x) →
      Integrable (fun x => f x * (p x - θ * p0 x)) μ ∧
      |∫ x, f x * (p x - θ * p0 x) ∂μ| ≤ 1 - θ := by
    intro p ip mp hp
    have iq : Integrable (fun x => p x - θ * p0 x) μ := ip.sub (i0.const_mul θ)
    have mq : ∫ x, (p x - θ * p0 x) ∂μ = 1 - θ := by
      rw [integral_sub ip (i0.const_mul θ), integral_const_mul, m0, mp]; ring
    have ifq : Integrable (fun x => f x * (p x - θ * p0 x)) μ :=
      iq.bdd_mul hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by simpa using hfb x)
    refine ⟨ifq, ?_⟩
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le iq (Filter.Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hp x))]
      calc |f x| * (p x - θ * p0 x) ≤ 1 * (p x - θ * p0 x) :=
            mul_le_mul_of_nonneg_right (hfb x) (sub_nonneg.2 (hp x))
        _ = _ := one_mul _
    · exact mq
  obtain ⟨j1, b1⟩ := bnd i1 m1 h1
  obtain ⟨j2, b2⟩ := bnd i2 m2 h2
  have e : ∫ x, f x * p1 x ∂μ - ∫ x, f x * p2 x ∂μ =
      ∫ x, f x * (p1 x - θ * p0 x) ∂μ - ∫ x, f x * (p2 x - θ * p0 x) ∂μ := by
    rw [← integral_sub, ← integral_sub j1 j2]
    · congr 1; ext x; ring
    · exact (i1.bdd_mul hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by simpa using hfb x))
    · exact (i2.bdd_mul hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by simpa using hfb x))
  rw [e]
  calc _ ≤ |∫ x, f x * (p1 x - θ * p0 x) ∂μ| + |∫ x, f x * (p2 x - θ * p0 x) ∂μ| := abs_sub _ _
    _ ≤ _ := by linarith

theorem Zg_pos' {a : E → ℝ} (h : PD a) : 0 < Zg μ a := Zg_pos μ h

theorem normalised {a : E → ℝ} (h : PD a) :
    Integrable (fun x => gw a x / Zg μ a) μ ∧ ∫ x, gw a x / Zg μ a ∂μ = 1 := by
  refine ⟨(gw_integrable μ h).div_const _, ?_⟩
  rw [integral_div]; exact div_self (Zg_pos μ h).ne'

end Gauss
end UVLean
