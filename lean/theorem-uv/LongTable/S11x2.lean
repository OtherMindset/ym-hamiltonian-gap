/- C5, step 3 (the tail): `P(|b(v,·)| ≥ s) ≤ 2 e^{−s²/(4κ)}` under the Gaussian law when `b(v,v) ≤ 2κ`; and the Riesz form: a
linear functional `ℓ` with `ℓ² ≤ 2κ·b(·,·)` is `b(v,·)` with `b(v,v) ≤ 2κ`. No `sorry`. -/
import LongTable.S11v3
import LongTable.S11fa4

open MeasureTheory Module Real ProbabilityTheory

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

theorem gam_tail_one (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (v : E) {κ : ℝ} (hκ : 0 < κ)
    (hv : b v v ≤ 2 * κ) {s : ℝ} (hs0 : 0 ≤ s) :
    (gam μ (qf b)).real {y | s ≤ b v y} ≤ Real.exp (-(s ^ 2) / (4 * κ)) := by
  haveI := gam_prob μ hpd
  have hmgf : ∀ t : ℝ, Integrable (fun y => Real.exp (t * b v y)) (gam μ (qf b)) ∧
      mgf (fun y => b v y) (gam μ (qf b)) t = Real.exp (t ^ 2 * b v v / 2) := by
    intro t
    have h := Eav_exp μ b hs hpd v t
    have hint : Integrable (fun y => Real.exp (t * b v y)) (gam μ (qf b)) := by
      by_contra hn
      have : ∫ y, Real.exp (t * b v y) ∂(gam μ (qf b)) = 0 := integral_undef hn
      rw [gam_integral μ hpd] at this
      rw [h] at this
      exact (Real.exp_pos _).ne' this
    refine ⟨hint, ?_⟩
    unfold mgf
    rw [gam_integral μ hpd, h]
  set t := s / (2 * κ) with ht
  have ht0 : 0 ≤ t := by positivity
  have := measure_ge_le_exp_mul_mgf (μ := gam μ (qf b)) (X := fun y => b v y) s ht0 (hmgf t).1
  rw [(hmgf t).2] at this
  refine this.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : t ^ 2 * b v v / 2 ≤ t ^ 2 * κ := by nlinarith [sq_nonneg t]
  have h2 : -t * s + t ^ 2 * κ = -(s ^ 2) / (4 * κ) := by
    rw [ht]; field_simp; ring
  linarith

theorem gam_tail (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (v : E) {κ : ℝ} (hκ : 0 < κ)
    (hv : b v v ≤ 2 * κ) {s : ℝ} (hs0 : 0 ≤ s) :
    Eav μ (qf b) (fun y => if s ≤ |b v y| then 1 else 0) ≤ 2 * Real.exp (-(s ^ 2) / (4 * κ)) := by
  haveI := gam_prob μ hpd
  have hc : Continuous (fun y => b v y) := by
    have : Continuous (fun y : E => b v y) := (b v).continuous_of_finiteDimensional
    exact this
  have hm1 : MeasurableSet {y : E | s ≤ b v y} := measurableSet_le measurable_const hc.measurable
  have hm2 : MeasurableSet {y : E | s ≤ b (-v) y} :=
    measurableSet_le measurable_const ((b (-v)).continuous_of_finiteDimensional.measurable)
  have hm : MeasurableSet {y : E | s ≤ |b v y|} :=
    measurableSet_le measurable_const (hc.measurable.abs)
  have e : (fun y => if s ≤ |b v y| then (1 : ℝ) else 0) = Set.indicator {y : E | s ≤ |b v y|} 1 := by
    funext y; simp [Set.indicator]
  rw [e, ← gam_integral μ hpd, integral_indicator_one hm]
  have hsub : {y : E | s ≤ |b v y|} ⊆ {y : E | s ≤ b v y} ∪ {y : E | s ≤ b (-v) y} := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    simp only [Set.mem_union, Set.mem_setOf_eq, map_neg, LinearMap.neg_apply]
    rcases le_abs'.1 hy with h | h
    · right; linarith
    · left; exact h
  have h1 := gam_tail_one μ b hs hpd v hκ hv hs0
  have h2 := gam_tail_one μ b hs hpd (-v) hκ (by simpa using hv) hs0
  calc (gam μ (qf b)).real {y : E | s ≤ |b v y|} ≤ (gam μ (qf b)).real ({y : E | s ≤ b v y} ∪ {y : E | s ≤ b (-v) y}) :=
        measureReal_mono hsub
    _ ≤ (gam μ (qf b)).real {y : E | s ≤ b v y} + (gam μ (qf b)).real {y : E | s ≤ b (-v) y} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(s ^ 2) / (4 * κ)) := by linarith

theorem riesz_pd (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (ℓ : E →ₗ[ℝ] ℝ) : ∃ v : E, ∀ y, b v y = ℓ y := by
  obtain ⟨l, hl, hlow⟩ := hpd.low
  have hinj : Function.Injective b := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : qf b x = 0 := by unfold qf; rw [hx]; simp
    have := hlow x
    have hn : ‖x‖ ^ 2 ≤ 0 := by
      have : l * ‖x‖ ^ 2 ≤ 0 := by linarith
      nlinarith [sq_nonneg ‖x‖]
    have : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    exact norm_eq_zero.1 this
  have hsurj : Function.Surjective b :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm).1 hinj
  obtain ⟨v, hv⟩ := hsurj ℓ
  exact ⟨v, fun y => by rw [hv]⟩

theorem riesz_bound (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (ℓ : E →ₗ[ℝ] ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hℓ : ∀ y, ℓ y ^ 2 ≤ 2 * κ * qf b y) : ∃ v : E, (∀ y, b v y = ℓ y) ∧ b v v ≤ 2 * κ := by
  obtain ⟨v, hv⟩ := riesz_pd b hs hpd ℓ
  refine ⟨v, hv, ?_⟩
  have h1 := hℓ v
  have h2 : ℓ v = b v v := (hv v).symm
  have h3 : qf b v = b v v := rfl
  rw [h2, h3] at h1
  have h4 : 0 ≤ b v v := by
    have : 0 ≤ qf b v := by
      obtain ⟨l, hl, hlow⟩ := hpd.low
      have := hlow v; nlinarith [sq_nonneg ‖v‖]
    exact this
  by_contra hcon
  push_neg at hcon
  nlinarith

end Gauss
end UVLean
