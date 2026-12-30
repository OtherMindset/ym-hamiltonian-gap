/- Reply 26, job G4: second-order shift. `|E[f(y+v)] - E[f]| ≤ 2 b(v,v)` if `|f| ≤ 1` is measurable and
`E[f(y) b(v,y)] = 0`. No `sorry`. -/
import LongTable.S11v5

open MeasureTheory Module Real ProbabilityTheory

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

theorem Eav_abs_le (hpd : PD (qf b)) {g : E → ℝ} (hg : Measurable g) (hb : ∀ y, |g y| ≤ 1) :
    |Eav μ (qf b) g| ≤ 1 := by
  haveI := gam_prob μ hpd
  rw [← gam_integral μ hpd]
  have := norm_integral_le_of_norm_le_const (μ := gam μ (qf b)) (f := g) (C := 1)
    (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hb y)
  simpa using this

set_option maxHeartbeats 800000 in
theorem G4 (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (v : E)
    {f : E → ℝ} (hfm : Measurable f) (hf : ∀ y, |f y| ≤ 1)
    (h0 : Eav μ (qf b) (fun y => f y * b v y) = 0) :
    |Eav μ (qf b) (fun y => f (y + v)) - Eav μ (qf b) f| ≤ 2 * b v v := by
  haveI := gam_prob μ hpd
  set c := b v v with hc
  have hc0 : 0 ≤ c := hpd.nonneg v
  have hshift : Measurable (fun y : E => f (y + v)) := hfm.comp (measurable_id.add_const v)
  by_cases hbig : 1 < c
  · have h1 := Eav_abs_le μ b hpd hshift (fun y => hf (y + v))
    have h2 := Eav_abs_le μ b hpd hfm hf
    calc |Eav μ (qf b) (fun y => f (y + v)) - Eav μ (qf b) f| ≤
        |Eav μ (qf b) (fun y => f (y + v))| + |Eav μ (qf b) f| := abs_sub _ _
      _ ≤ 2 * c := by linarith
  · push Not at hbig
    have hLm : Measurable (fun y => b v y) :=
      (LinearMap.continuous_of_finiteDimensional (b v)).measurable
    have hMm : Measurable (fun y => Real.exp (b v y - c / 2)) :=
      Real.measurable_exp.comp (hLm.sub measurable_const)
    -- integrability under γ
    have h0m : (0 : ℝ) ∈ interior (integrableExpSet (fun y => b v y) (gam μ (qf b))) := by
      rw [int_set μ b hs hpd v]; trivial
    have iL := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0m 1
    simp only [zero_mul, Real.exp_zero, mul_one, pow_one] at iL
    have iM : Integrable (fun y => Real.exp (b v y - c / 2)) (gam μ (qf b)) := by
      have := (exp_integrable μ b hs hpd v 1).const_mul (Real.exp (-(c / 2)))
      refine this.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only [one_mul]; rw [← Real.exp_add]; congr 1; ring
    have ih : Integrable (fun y => Real.exp (b v y - c / 2) - 1 - b v y) (gam μ (qf b)) :=
      (iM.sub (integrable_const _)).sub iL
    have hfas : AEStronglyMeasurable f (gam μ (qf b)) := hfm.aestronglyMeasurable
    have bdd : ∀ {g : E → ℝ}, Integrable g (gam μ (qf b)) → Integrable (fun y => f y * g y) (gam μ (qf b)) :=
      fun {g} hg => hg.bdd_mul (c := 1) hfas (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hf y)
    have iF : Integrable f (gam μ (qf b)) := by
      simpa using bdd (integrable_const (1 : ℝ) : Integrable (fun _ : E => (1 : ℝ)) (gam μ (qf b)))
    have iFM := bdd iM
    have iFh := bdd ih
    have iFL := bdd iL
    -- the difference as an integral
    have hdiff : Eav μ (qf b) (fun y => f (y + v)) - Eav μ (qf b) f =
        ∫ y, f y * (Real.exp (b v y - c / 2) - 1 - b v y) ∂(gam μ (qf b)) +
          Eav μ (qf b) (fun y => f y * b v y) := by
      rw [Eav_shift μ b hs f v, show (1 / 2 : ℝ) * b v v = c / 2 by rw [hc]; ring,
        ← gam_integral μ hpd, ← gam_integral μ hpd, ← gam_integral μ hpd,
        ← integral_add iFh iFL, ← integral_sub iFM iF]
      congr 1; funext y; ring
    rw [hdiff, h0, add_zero]
    -- `∫ |h| ≤ σ²`
    have hsec := second_moment μ b hs hpd v
    have hbound : c ^ 2 ≥ Real.exp c - 1 - c := by
      have := Real.abs_exp_sub_one_sub_id_le (x := c) (by rw [abs_of_nonneg hc0]; exact hbig)
      have h2 := (abs_le.1 this).2; linarith
    have hh2 : Integrable (fun y => (Real.exp (b v y - c / 2) - 1 - b v y) ^ 2) (gam μ (qf b)) :=
      second_int μ b hs hpd v
    have habs : ∫ y, |Real.exp (b v y - c / 2) - 1 - b v y| ∂(gam μ (qf b)) ≤ c := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hcc : 0 < c + ε := by linarith
      have h1 : ∫ y, |Real.exp (b v y - c / 2) - 1 - b v y| ∂(gam μ (qf b)) ≤
          ∫ y, ((Real.exp (b v y - c / 2) - 1 - b v y) ^ 2 / (2 * (c + ε)) + (c + ε) / 2) ∂(gam μ (qf b)) := by
        refine integral_mono ih.abs (hh2.div_const _ |>.add (integrable_const _)) fun y => ?_
        simp only
        set h := Real.exp (b v y - c / 2) - 1 - b v y
        have : |h| ≤ h ^ 2 / (2 * (c + ε)) + (c + ε) / 2 := by
          rw [← sub_nonneg]
          have : h ^ 2 / (2 * (c + ε)) + (c + ε) / 2 - |h| = (|h| - (c + ε)) ^ 2 / (2 * (c + ε)) := by
            field_simp; linear_combination (-1) * sq_abs h
          rw [this]; positivity
        exact this
      rw [integral_add (hh2.div_const _) (integrable_const _), integral_div, hsec] at h1
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
      have : (Real.exp c - 1 - c) / (2 * (c + ε)) ≤ c / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hbound, hε]
      linarith
    calc |∫ y, f y * (Real.exp (b v y - c / 2) - 1 - b v y) ∂(gam μ (qf b))| ≤
        ∫ y, |f y * (Real.exp (b v y - c / 2) - 1 - b v y)| ∂(gam μ (qf b)) := abs_integral_le_integral_abs
      _ ≤ ∫ y, |Real.exp (b v y - c / 2) - 1 - b v y| ∂(gam μ (qf b)) := by
          refine integral_mono iFh.abs ih.abs fun y => ?_
          simp only [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hf y)
      _ ≤ c := habs
      _ ≤ 2 * c := by linarith

end Gauss
end UVLean
