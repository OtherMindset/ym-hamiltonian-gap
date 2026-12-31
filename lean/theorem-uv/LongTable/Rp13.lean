/- Session C, job C4a (part 1): Finner's inequality when every variable lies in at most two factors. -/
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory Function
open scoped ENNReal

namespace UVLean.Rp

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Cauchy–Schwarz for at most two factors on a probability space. -/
theorem lintegral_prod_le_sqrt {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (N : Finset P) (hN : N.card ≤ 2) (g : P → α → ℝ≥0∞) (hg : ∀ p, Measurable (g p)) :
    ∫⁻ a, ∏ p ∈ N, g p a ∂ν ≤ ∏ p ∈ N, (∫⁻ a, g p a ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have key : ∀ f h : α → ℝ≥0∞, Measurable f → Measurable h →
      ∫⁻ a, f a * h a ∂ν ≤ (∫⁻ a, f a ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) *
        (∫⁻ a, h a ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := fun f h hf hh =>
    ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf.aemeasurable hh.aemeasurable
  obtain hc | hc | hc : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 := by omega
  · rw [Finset.card_eq_zero] at hc
    subst hc; simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    simp only [Finset.prod_singleton]
    have := key (g a) (fun _ => 1) (hg a) measurable_const
    simpa using this
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    rw [Finset.prod_pair hab]
    simp only [Finset.prod_pair hab]
    exact key _ _ (hg a) (hg b)

theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = x := by
  rw [← ENNReal.rpow_mul]; norm_num

theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]; norm_num

theorem finner_marginal (s : Finset ι) :
    ∀ (f : P → (∀ i, X i) → ℝ≥0∞), (∀ p, Measurable (f p)) →
    (∀ i, ∃ N : Finset P, N.card ≤ 2 ∧ ∀ p ∉ N, ∀ x t, f p (update x i t) = f p x) →
    ∀ x, (∫⋯∫⁻_s, (fun y => ∏ p, f p y) ∂μ) x
      ≤ ∏ p, ((∫⋯∫⁻_s, (fun y => f p y ^ (2 : ℝ)) ∂μ) x) ^ (1 / (2 : ℝ)) := by
  induction s using Finset.induction with
  | empty =>
    intro f _ _ x
    simp only [lmarginal_empty, sq_rpow_half]
    exact le_rfl
  | insert i s hi ih =>
    intro f hf hdeg x
    have hF : Measurable (fun y => ∏ p, f p y) := Finset.measurable_prod _ fun p _ => hf p
    have hf2 : ∀ p, Measurable (fun y => f p y ^ (2 : ℝ)) := fun p => (hf p).pow_const _
    set g : P → (∀ i, X i) → ℝ≥0∞ := fun p y =>
      (∫⁻ t, f p (update y i t) ^ (2 : ℝ) ∂(μ i)) ^ (1 / (2 : ℝ)) with hg
    have hup : Measurable (fun q : (∀ i, X i) × X i => update q.1 i q.2) := measurable_update'
    have hgm : ∀ p, Measurable (g p) := by
      intro p
      refine Measurable.pow_const ?_ _
      exact Measurable.lintegral_prod_right' (f := fun q => f p (update q.1 i q.2) ^ (2 : ℝ))
        (((hf p).comp hup).pow_const _)
    have hgdeg : ∀ j, ∃ N : Finset P, N.card ≤ 2 ∧ ∀ p ∉ N, ∀ x t, g p (update x j t) = g p x := by
      intro j
      obtain ⟨N, hN, h⟩ := hdeg j
      refine ⟨N, hN, fun p hp y u => ?_⟩
      simp only [hg]
      congr 1
      refine lintegral_congr fun t => ?_
      by_cases hji : j = i
      · subst hji; rw [update_idem]
      · rw [update_comm hji, h p hp]
    have step : ∀ y, ∫⁻ t, ∏ p, f p (update y i t) ∂(μ i) ≤ ∏ p, g p y := by
      intro y
      obtain ⟨N, hN, h⟩ := hdeg i
      have e1 : ∀ t, ∏ p, f p (update y i t) = (∏ p ∈ Nᶜ, f p y) * ∏ p ∈ N, f p (update y i t) := by
        intro t
        rw [← Finset.prod_compl_mul_prod N]
        congr 1
        exact Finset.prod_congr rfl fun p hp => h p (Finset.mem_compl.1 hp) y t
      have e2 : ∀ p ∈ Nᶜ, g p y = f p y := by
        intro p hp
        simp only [hg]
        simp only [h p (Finset.mem_compl.1 hp) y, lintegral_const, measure_univ, mul_one, sq_rpow_half]
      have hm : ∀ p, Measurable (fun t => f p (update y i t)) := fun p =>
        (hf p).comp (measurable_update y)
      simp_rw [e1]
      rw [lintegral_const_mul _ (Finset.measurable_prod _ fun p _ => hm p),
        ← Finset.prod_compl_mul_prod N (fun p => g p y), Finset.prod_congr rfl e2]
      gcongr
      exact lintegral_prod_le_sqrt (μ i) N hN _ hm
    have e3 : ∀ p, ∫⋯∫⁻_s, (fun y => g p y ^ (2 : ℝ)) ∂μ
        = ∫⋯∫⁻_(insert i s), (fun y => f p y ^ (2 : ℝ)) ∂μ := by
      intro p
      rw [lmarginal_insert' _ (hf2 p) hi]
      congr 1
      funext y
      simp only [hg, rpow_half_sq]
    rw [lmarginal_insert' _ hF hi]
    refine le_trans (lmarginal_mono (s := s) (μ := μ) step x) ?_
    refine le_trans (ih g hgm hgdeg x) ?_
    simp only [e3]
    exact le_rfl

/-- **Finner**: every variable lies in at most two of the factors. -/
theorem finner [Fintype ι] [∀ i, Nonempty (X i)] (f : P → (∀ i, X i) → ℝ≥0∞) (hf : ∀ p, Measurable (f p))
    (hdeg : ∀ i, ∃ N : Finset P, N.card ≤ 2 ∧ ∀ p ∉ N, ∀ x t, f p (update x i t) = f p x) :
    ∫⁻ x, ∏ p, f p x ∂(Measure.pi μ)
      ≤ ∏ p, (∫⁻ x, f p x ^ (2 : ℝ) ∂(Measure.pi μ)) ^ (1 / (2 : ℝ)) := by
  have x : ∀ i, X i := fun i => Classical.arbitrary (X i)
  have := finner_marginal μ Finset.univ f hf hdeg x
  simpa only [lmarginal_univ] using this

end UVLean.Rp
