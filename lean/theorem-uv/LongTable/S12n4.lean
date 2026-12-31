/- Reply 31, property 1 of `Ψ`, part 1: `|log E e^{-ρ} + E ρ| ≤ 2δ²` for `|ρ| ≤ δ ≤ 1/10`. No `sorry`. -/
import LongTable.S12c3
import LongTable.S9e11

open MeasureTheory

namespace UVLean
namespace Cluster

theorem log_exp_neg_avg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Ω → ℝ) (hm : Measurable ρ) {δ : ℝ} (h0 : 0 ≤ δ) (h1' : δ ≤ 1 / 10) (hb : ∀ ω, |ρ ω| ≤ δ) :
    |Real.log (∫ ω, Real.exp (-ρ ω) ∂μ) + ∫ ω, ρ ω ∂μ| ≤ 2 * δ ^ 2 := by
  have hint : Integrable ρ μ := Integrable.of_bound hm.aestronglyMeasurable δ
    (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hb ω)
  have hint2 : Integrable (fun ω => ρ ω ^ 2) μ :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (δ ^ 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2)
  have hexp : Measurable fun ω => Real.exp (-ρ ω) := Real.measurable_exp.comp hm.neg
  have hint3 : Integrable (fun ω => Real.exp (-ρ ω)) μ :=
    Integrable.of_bound hexp.aestronglyMeasurable (Real.exp δ)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hb ω)).1]))
  set a := ∫ ω, ρ ω ∂μ with ha
  set m := ∫ ω, Real.exp (-ρ ω) ∂μ with hmdef
  have haδ : |a| ≤ δ := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := ρ) (C := δ)
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hb ω)
    simpa [Real.norm_eq_abs] using this
  have hI2 : ∫ ω, ρ ω ^ 2 ∂μ ≤ δ ^ 2 := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => ρ ω ^ 2) (C := δ ^ 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2)
    have h2 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
    simpa using h2
  have hlow : 1 - a ≤ m := by
    have : ∫ ω, (1 - ρ ω) ∂μ ≤ m :=
      integral_mono (by exact (integrable_const 1).sub hint) hint3 fun ω => by
        have := Real.add_one_le_exp (-ρ ω); simp only; linarith
    have e : ∫ ω, (1 - ρ ω) ∂μ = 1 - a := by
      rw [integral_sub (integrable_const 1) hint]; simp [ha]
    linarith
  have hup : m ≤ 1 - a + δ ^ 2 := by
    have : m ≤ ∫ ω, (1 - ρ ω + ρ ω ^ 2) ∂μ :=
      integral_mono hint3 (((integrable_const 1).sub hint).add hint2) fun ω => by
        have hr : |-ρ ω| ≤ 1 := by rw [abs_neg]; linarith [hb ω]
        have := Real.abs_exp_sub_one_sub_id_le hr
        have := (abs_le.1 this).2
        simp only; nlinarith
    have e : ∫ ω, (1 - ρ ω + ρ ω ^ 2) ∂μ = 1 - a + ∫ ω, ρ ω ^ 2 ∂μ := by
      have i1 : Integrable (fun ω => 1 - ρ ω) μ := (integrable_const 1).sub hint
      rw [integral_add i1 hint2, integral_sub (integrable_const 1) hint]; simp [ha]
    linarith
  have hapos : 0 < 1 - a := by linarith [(abs_le.1 haδ).2]
  have hmpos : 0 < m := lt_of_lt_of_le hapos hlow
  have hlog_up : Real.log m ≤ -a + δ ^ 2 := by
    have := Real.log_le_sub_one_of_pos hmpos; linarith
  have hlog_lo : -a - 2 * a ^ 2 ≤ Real.log m := by
    have hl1 := Real.log_le_log hapos hlow
    have h2 := Real.one_sub_inv_le_log_of_pos hapos
    have h3 : -a - 2 * a ^ 2 ≤ 1 - (1 - a)⁻¹ := by
      have hb' : (1 - a)⁻¹ ≤ 1 + a + 2 * a ^ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ hapos]
        have : a ≤ 1 / 10 := (abs_le.1 haδ).2.trans h1'
        nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) (by linarith : (0:ℝ) ≤ 1 - 2 * a)]
      linarith
    linarith
  have ha2 : a ^ 2 ≤ δ ^ 2 := by
    have := sq_le_sq' (by linarith [(abs_le.1 haδ).1]) (abs_le.1 haδ).2
    exact this
  rw [abs_le]
  constructor <;> nlinarith

end Cluster
end UVLean
