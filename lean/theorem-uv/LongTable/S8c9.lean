/- Reply 21, job C (part 9): `C1 (d)` main statement.  No `sorry`. -/
import LongTable.S8c8

open MeasureTheory Finset ENNReal

namespace UVLean
namespace Gauss
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem exp_small (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : Real.exp q - 1 ≤ 3 * q := by
  have h2 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have h3 : Real.exp q * (1 - q) ≤ 1 := by
    calc Real.exp q * (1 - q) ≤ Real.exp q * Real.exp (-q) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp q ≤ Real.exp 1 := Real.exp_le_exp.2 h1
  have h5 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos q]

/-- **C1 (d)** (shift).  `f` measurable with `|f| ≤ 1`, `f(x + X) = f(x + y)` for all `x`:
`|∫ f(x+X) dγ_H - ∫ f dγ_H| ≤ 2 |y|_H`, `|y|_H = √⟨y, H y⟩`. -/
theorem shift_bound {H : E →ₗ[ℝ] E} (hH : PD H) {f : E → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1)
    (X y : E) (hXy : ∀ x, f (x + X) = f (x + y)) :
    |∫ x, f (x + X) ∂(gam H) - ∫ x, f x ∂(gam H)| ≤ 2 * Real.sqrt (qf H y) := by
  have := gam_isProb hH
  have hS := hH.symm
  have hqnn : 0 ≤ qf H y := by
    by_cases h0 : y = 0
    · simp [qf, h0]
    · exact (hH.pos y h0).le
  set t := Real.sqrt (qf H y) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htt : t * t = qf H y := Real.mul_self_sqrt hqnn
  have hfi : Integrable f (gam H) := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => by simpa using hf1 x))
  have hfX : Integrable (fun x => f (x + X)) (gam H) := by
    simp_rw [hXy]
    exact Integrable.of_bound (hf.comp (measurable_id.add_const y)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => by simpa using hf1 (x + y)))
  have hb1 : ∀ g : E → ℝ, (∀ x, |g x| ≤ 1) → |∫ x, g x ∂(gam H)| ≤ 1 := by
    intro g hg
    have := norm_integral_le_of_norm_le_const (μ := gam H) (f := g) (C := 1)
      (Filter.Eventually.of_forall (fun x => by simpa using hg x))
    simpa using this
  by_cases ht1 : 1 ≤ t
  · calc |∫ x, f (x + X) ∂(gam H) - ∫ x, f x ∂(gam H)|
        ≤ |∫ x, f (x + X) ∂(gam H)| + |∫ x, f x ∂(gam H)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hb1 _ (fun x => by rw [hXy]; exact hf1 _)) (hb1 _ hf1)
      _ ≤ 2 * t := by linarith
  by_cases hy0 : y = 0
  · have : ∀ x, f (x + X) = f x := fun x => by rw [hXy]; simp [hy0]
    simp_rw [this]; simp [ht0]
  have htpos : 0 < t := Real.sqrt_pos.2 (hH.pos y hy0)
  have ht1' : t < 1 := not_le.1 ht1
  obtain ⟨i1, m1, i2, m2⟩ := GG_moments hH y
  set h : E → ℝ := fun u => Real.exp (GG H y u) - 1 with hh
  have hhi : Integrable h (gam H) := i1.sub (integrable_const 1)
  have hh2i : Integrable (fun u => h u ^ 2) (gam H) := by
    have : ∀ u, h u ^ 2 = Real.exp (2 * GG H y u) - 2 * Real.exp (GG H y u) + 1 := by
      intro u
      simp only [hh]
      rw [sub_sq, one_pow, ← Real.exp_nat_mul]
      push_cast; ring_nf
    simp_rw [this]
    exact (i2.sub (i1.const_mul 2)).add (integrable_const 1)
  have hV : ∫ u, h u ^ 2 ∂(gam H) = Real.exp (qf H y) - 1 := by
    have : ∀ u, h u ^ 2 = Real.exp (2 * GG H y u) - 2 * Real.exp (GG H y u) + 1 := by
      intro u
      simp only [hh]
      rw [sub_sq, one_pow, ← Real.exp_nat_mul]
      push_cast; ring_nf
    simp_rw [this]
    have A := integral_add (μ := gam H) (i2.sub (i1.const_mul 2)) (integrable_const (1 : ℝ))
    have B := integral_sub (μ := gam H) i2 (i1.const_mul 2)
    simp only [Pi.sub_apply] at A B
    rw [A, B, integral_const_mul, m1, m2]
    simp; ring
  -- the difference as an integral
  have hmeasG : Measurable fun u : E => Real.exp (GG H y u) := by unfold GG qf; fun_prop
  have hdiff : ∫ x, f (x + X) ∂(gam H) - ∫ x, f x ∂(gam H) = ∫ u, h u * f u ∂(gam H) := by
    have e1 : ∫ x, f (x + X) ∂(gam H) = ∫ x, f (x + y) ∂(gam H) := by simp_rw [hXy]
    rw [e1, shift_integral hS y f hf]
    have : ∀ u, h u * f u = Real.exp (GG H y u) * f u - f u := by intro u; simp only [hh]; ring
    simp_rw [this]
    rw [integral_sub]
    · exact (i1.mul_bdd hf.aestronglyMeasurable (c := 1)
        (Filter.Eventually.of_forall (fun x => by simpa using hf1 x)))
    · exact hfi
  rw [hdiff]
  have hbound : ∀ u, |h u * f u| ≤ (h u ^ 2 / (3 * t / 2) + 3 * t / 2) / 2 := by
    intro u
    have hs : 0 < 3 * t / 2 := by positivity
    rw [abs_mul]
    calc |h u| * |f u| ≤ |h u| * 1 := by gcongr; exact hf1 u
      _ = |h u| := mul_one _
      _ ≤ (h u ^ 2 / (3 * t / 2) + 3 * t / 2) / 2 := by
        rw [div_add' _ _ _ hs.ne', div_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (|h u| - 3 * t / 2), sq_abs (h u)]
  have hfh : Integrable (fun u => h u * f u) (gam H) :=
    hhi.mul_bdd hf.aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall (fun x => by simpa using hf1 x))
  have hint1 : Integrable (fun u => (h u ^ 2 / (3 * t / 2) + 3 * t / 2) / 2) (gam H) :=
    ((hh2i.div_const (3 * t / 2)).add (integrable_const (3 * t / 2))).div_const 2
  have habs : |∫ u, h u * f u ∂(gam H)| ≤ ∫ u, |h u * f u| ∂(gam H) := by
    have := norm_integral_le_integral_norm (μ := gam H) (fun u => h u * f u)
    simpa only [Real.norm_eq_abs] using this
  have hmono : ∫ u, |h u * f u| ∂(gam H) ≤ ∫ u, (h u ^ 2 / (3 * t / 2) + 3 * t / 2) / 2 ∂(gam H) :=
    integral_mono hfh.abs hint1 hbound
  have hval : ∫ u, (h u ^ 2 / (3 * t / 2) + 3 * t / 2) / 2 ∂(gam H)
      = (Real.exp (qf H y) - 1) / (3 * t / 2) / 2 + 3 * t / 4 := by
    rw [integral_div, integral_add (hh2i.div_const (3 * t / 2)) (integrable_const (3 * t / 2)),
      integral_div, hV]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hq1 : qf H y ≤ 1 := by nlinarith
  have h3 := exp_small (qf H y) hqnn hq1
  have hs : 0 < 3 * t / 2 := by positivity
  have h4 : (Real.exp (qf H y) - 1) / (3 * t / 2) ≤ 2 * t := by
    rw [div_le_iff₀ hs]; nlinarith
  linarith

end

end Gauss
end UVLean
