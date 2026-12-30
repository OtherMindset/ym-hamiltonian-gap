/- Reply 22, job E (part 8): the link to random variables.  No `sorry`. -/
import LongTable.S9e7
import Mathlib

open Finset Relation Classical MeasureTheory ProbabilityTheory

namespace UVLean
namespace Cluster
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {Λ : Type*} [Fintype Λ] {adj : Λ → Λ → Prop}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `g_c = e^δ t_c - 1` -/
noncomputable def gg (δ : ℝ) (t : Λ → Ω → ℝ) (c : Λ) (ω : Ω) : ℝ := Real.exp δ * t c ω - 1

/-- `w(A) = E ∏_{c∈A} g_c` -/
noncomputable def wP (μ : Measure Ω) (δ : ℝ) (t : Λ → Ω → ℝ) (A : Finset Λ) : ℝ :=
  ∫ ω, ∏ c ∈ A, gg δ t c ω ∂μ

/-- `Z(S) = E ∏_{c∈S} t_c` -/
noncomputable def ZP (μ : Measure Ω) (t : Λ → Ω → ℝ) (S : Finset Λ) : ℝ :=
  ∫ ω, ∏ c ∈ S, t c ω ∂μ

theorem exp_two_delta_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) : Real.exp (2 * δ) - 1 ≤ 3 * δ := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp
  · have h2 : 0 < 2 * δ := by linarith
    have h3 : 2 * δ < 1 := by linarith
    have := Real.exp_bound_div_one_sub_of_interval' h2 h3
    have h4 : 1 / (1 - 2 * δ) ≤ 1 + 3 * δ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith

section
variable {δ : ℝ} {t : Λ → Ω → ℝ}

theorem gg_range (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) (hbd : ∀ c ω, Real.exp (-δ) ≤ t c ω ∧ t c ω ≤ Real.exp δ)
    (c : Λ) (ω : Ω) : 0 ≤ gg δ t c ω ∧ gg δ t c ω ≤ 3 * δ := by
  obtain ⟨a, b⟩ := hbd c ω
  have hp : 0 < Real.exp δ := Real.exp_pos δ
  constructor
  · have : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add]; simp
    unfold gg
    nlinarith
  · have : Real.exp δ * Real.exp δ = Real.exp (2 * δ) := by rw [← Real.exp_add]; ring_nf
    have := exp_two_delta_le h0 h1
    unfold gg
    nlinarith

theorem prod_gg_range (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10)
    (hbd : ∀ c ω, Real.exp (-δ) ≤ t c ω ∧ t c ω ≤ Real.exp δ) (A : Finset Λ) (ω : Ω) :
    0 ≤ ∏ c ∈ A, gg δ t c ω ∧ ∏ c ∈ A, gg δ t c ω ≤ (3 * δ) ^ A.card := by
  constructor
  · exact Finset.prod_nonneg (fun c _ => (gg_range h0 h1 hbd c ω).1)
  · calc ∏ c ∈ A, gg δ t c ω ≤ ∏ c ∈ A, (3 * δ) :=
          Finset.prod_le_prod₀ (fun c _ => (gg_range h0 h1 hbd c ω).1) (fun c _ => (gg_range h0 h1 hbd c ω).2)
      _ = (3 * δ) ^ A.card := by simp

theorem gg_meas (hm : ∀ c, Measurable (t c)) (A : Finset Λ) :
    Measurable (fun ω => ∏ c ∈ A, gg δ t c ω) := by
  refine Finset.measurable_prod _ (fun c _ => ?_)
  unfold gg
  exact ((hm c).const_mul _).sub_const _

theorem gg_int (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) (hm : ∀ c, Measurable (t c))
    (hbd : ∀ c ω, Real.exp (-δ) ≤ t c ω ∧ t c ω ≤ Real.exp δ) (A : Finset Λ) :
    Integrable (fun ω => ∏ c ∈ A, gg δ t c ω) μ := by
  refine Integrable.of_bound (gg_meas hm A).aestronglyMeasurable ((3 * δ) ^ A.card) (Filter.Eventually.of_forall (fun ω => ?_))
  have := prod_gg_range h0 h1 hbd A ω
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

/-- independence hypothesis: coordinate tuples on non-adjacent disjoint sets are independent -/
def IndepAdj (adj : Λ → Λ → Prop) (μ : Measure Ω) (t : Λ → Ω → ℝ) : Prop :=
  ∀ A B : Finset Λ, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ adj a b) →
    IndepFun (fun ω (a : A) => t a ω) (fun ω (b : B) => t b ω) μ

theorem polyW_of_indep (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) (hm : ∀ c, Measurable (t c))
    (hbd : ∀ c ω, Real.exp (-δ) ≤ t c ω ∧ t c ω ≤ Real.exp δ) (hI : IndepAdj adj μ t) :
    PolyW adj (wP μ δ t) (3 * δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [wP]
  · intro A
    unfold wP
    exact integral_nonneg (fun ω => (prod_gg_range h0 h1 hbd A ω).1)
  · intro A
    unfold wP
    calc ∫ ω, ∏ c ∈ A, gg δ t c ω ∂μ ≤ ∫ ω, (3 * δ) ^ A.card ∂μ :=
          integral_mono (gg_int h0 h1 hm hbd A) (integrable_const _) (fun ω => (prod_gg_range h0 h1 hbd A ω).2)
      _ = (3 * δ) ^ A.card := by simp
  · intro A B hdis hna
    unfold wP
    have hI' := hI A B hdis hna
    let φ : Finset Λ → (Finset Λ → ℝ) → ℝ := fun _ x => 0
    -- functions of the tuples
    let fA : (A → ℝ) → ℝ := fun x => ∏ a : A, (Real.exp δ * x a - 1)
    let fB : (B → ℝ) → ℝ := fun x => ∏ b : B, (Real.exp δ * x b - 1)
    have mA : Measurable fA := by
      refine Finset.measurable_prod _ (fun a _ => ?_)
      exact ((measurable_pi_apply a).const_mul _).sub_const _
    have mB : Measurable fB := by
      refine Finset.measurable_prod _ (fun a _ => ?_)
      exact ((measurable_pi_apply a).const_mul _).sub_const _
    have hind := hI'.comp mA mB
    have eA : ∀ ω, fA (fun a : A => t a ω) = ∏ c ∈ A, gg δ t c ω := by
      intro ω; simp only [fA, gg]; exact Finset.prod_coe_sort A (fun c => Real.exp δ * t c ω - 1)
    have eB : ∀ ω, fB (fun a : B => t a ω) = ∏ c ∈ B, gg δ t c ω := by
      intro ω; simp only [fB, gg]; exact Finset.prod_coe_sort B (fun c => Real.exp δ * t c ω - 1)
    have hmul := hind.integral_mul_eq_mul_integral (mA.comp (measurable_pi_iff.2 (fun a => hm a))).aestronglyMeasurable
      (mB.comp (measurable_pi_iff.2 (fun a => hm a))).aestronglyMeasurable
    simp only [Function.comp_def, eA, eB] at hmul
    have : ∀ ω, ∏ c ∈ A ∪ B, gg δ t c ω = (∏ c ∈ A, gg δ t c ω) * ∏ c ∈ B, gg δ t c ω :=
      fun ω => Finset.prod_union hdis
    simp only [this]
    exact hmul

theorem ZP_eq (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) (hm : ∀ c, Measurable (t c))
    (hbd : ∀ c ω, Real.exp (-δ) ≤ t c ω ∧ t c ω ≤ Real.exp δ) (S : Finset Λ) :
    ZP μ t S = Real.exp (-δ * S.card) * Zh (wP μ δ t) S := by
  unfold ZP Zh wP
  have e1 : ∀ ω, ∏ c ∈ S, t c ω = Real.exp (-δ * S.card) * ∑ A ∈ S.powerset, ∏ c ∈ A, gg δ t c ω := by
    intro ω
    rw [← Finset.prod_one_add]
    have : ∀ c ∈ S, t c ω = Real.exp (-δ) * (1 + gg δ t c ω) := by
      intro c _
      unfold gg
      rw [show (1 : ℝ) + (Real.exp δ * t c ω - 1) = Real.exp δ * t c ω by ring, ← mul_assoc,
        ← Real.exp_add]
      simp
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
      show -δ * (S.card : ℝ) = S.card * (-δ) by ring, Real.exp_nat_mul]
  simp only [e1]
  rw [integral_const_mul, integral_finsetSum]
  intro A _
  exact gg_int h0 h1 hm hbd A

end
end

end Cluster
end UVLean
