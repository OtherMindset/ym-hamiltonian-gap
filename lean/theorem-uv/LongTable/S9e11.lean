/- Reply 22, job E (part 11): the first-order bound
`|λ_c(S) - log E t_c| ≤ 162 Δ₀ δ²`.  No `sorry`.  Constant: `C = 162`. -/
import LongTable.S9e10

open Finset Classical MeasureTheory ProbabilityTheory

namespace UVLean
namespace Cluster
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {Λ : Type*} [Fintype Λ]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {δ : ℝ} {t : Λ → Ω → ℝ}

theorem int_of_bd {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs]; exact h ω))

theorem prod_t_bd (h0 : 0 ≤ δ) (hbd : ∀ c ω, Real.exp (-δ) ≤ t c ω ∧ t c ω ≤ Real.exp δ)
    (A : Finset Λ) (ω : Ω) :
    Real.exp (-(δ * A.card)) ≤ ∏ c ∈ A, t c ω ∧ ∏ c ∈ A, t c ω ≤ Real.exp (δ * A.card) := by
  have hpos : ∀ c ω, 0 < t c ω := fun c ω => lt_of_lt_of_le (Real.exp_pos _) (hbd c ω).1
  constructor
  · calc Real.exp (-(δ * A.card)) = ∏ _c ∈ A, Real.exp (-δ) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ∏ c ∈ A, t c ω :=
          Finset.prod_le_prod₀ (fun c _ => (Real.exp_pos _).le) (fun c _ => (hbd c ω).1)
  · calc ∏ c ∈ A, t c ω ≤ ∏ _c ∈ A, Real.exp δ :=
          Finset.prod_le_prod₀ (fun c _ => (hpos c ω).le) (fun c _ => (hbd c ω).2)
      _ = Real.exp (δ * A.card) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring

theorem first_order (h0 : 0 ≤ δ) (hm : ∀ c, Measurable (t c))
    (hbd : ∀ c ω, Real.exp (-δ) ≤ t c ω ∧ t c ω ≤ Real.exp δ)
    {Δ₀ : ℝ} (hΔ : 1 ≤ Δ₀) (hx : Δ₀ * δ ≤ 1) {c : Λ} {S N : Finset Λ} (hc : c ∉ S)
    (hNS : N ⊆ S) (hN : (N.card : ℝ) ≤ Δ₀)
    (hI : IndepFun (t c) (fun ω (b : ↥(S \ N)) => t b ω) μ) :
    |lam μ t c S - Real.log (∫ ω, t c ω ∂μ)| ≤ 162 * Δ₀ * δ ^ 2 := by
  have hpos : ∀ c ω, 0 < t c ω := fun c ω => lt_of_lt_of_le (Real.exp_pos _) (hbd c ω).1
  have he : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hδ1 : δ ≤ 1 := by nlinarith
  have hx0 : 0 ≤ Δ₀ * δ := by positivity
  -- notation
  set m : ℝ := ∫ ω, t c ω ∂μ with hmdef
  set F : Ω → ℝ := fun ω => ∏ b ∈ S \ N, t b ω with hF
  set G : Ω → ℝ := fun ω => ∏ b ∈ N, t b ω with hG
  have hPi : ∀ ω, ∏ b ∈ S, t b ω = F ω * G ω := fun ω => by
    simp only [hF, hG]; rw [Finset.prod_sdiff hNS]
  have mF : Measurable F := Finset.measurable_prod _ (fun b _ => hm b)
  have mG : Measurable G := Finset.measurable_prod _ (fun b _ => hm b)
  have mS : Measurable (fun ω => ∏ b ∈ S, t b ω) := Finset.measurable_prod _ (fun b _ => hm b)
  have e3 : Real.exp (-1) ≥ 1 / 3 := by
    rw [Real.exp_neg]; rw [ge_iff_le, one_div]
    exact inv_anti₀ (Real.exp_pos _) he.le
  -- bounds
  have hFpos : ∀ ω, 0 < F ω := fun ω => Finset.prod_pos (fun b _ => hpos b ω)
  have hFle : ∀ ω, F ω ≤ Real.exp (δ * (S \ N).card) := fun ω => (prod_t_bd h0 hbd _ ω).2
  have hGb : ∀ ω, Real.exp (-(Δ₀ * δ)) ≤ G ω ∧ G ω ≤ Real.exp (Δ₀ * δ) := by
    intro ω
    have h1 : δ * N.card ≤ Δ₀ * δ := by nlinarith
    have h2 := prod_t_bd h0 hbd N ω
    exact ⟨le_trans (Real.exp_le_exp.2 (by linarith)) h2.1, le_trans h2.2 (Real.exp_le_exp.2 h1)⟩
  have hG1 : ∀ ω, |G ω - 1| ≤ 3 * (Δ₀ * δ) := by
    intro ω
    have a := hGb ω
    have b := exp_sub_one_le hx0 hx
    have c' := Real.add_one_le_exp (-(Δ₀ * δ))
    rw [abs_le]; constructor <;> linarith
  -- m bounds
  have hmb : Real.exp (-δ) ≤ m ∧ m ≤ Real.exp δ := by
    have ib : Integrable (t c) μ := int_of_bd (hm c) (Real.exp δ) (fun ω => by
      rw [abs_of_pos (hpos c ω)]; exact (hbd c ω).2)
    constructor
    · calc Real.exp (-δ) = ∫ _ω, Real.exp (-δ) ∂μ := by simp
        _ ≤ m := integral_mono (integrable_const _) ib (fun ω => (hbd c ω).1)
    · calc m ≤ ∫ _ω, Real.exp δ ∂μ := integral_mono ib (integrable_const _) (fun ω => (hbd c ω).2)
        _ = Real.exp δ := by simp
  have hdev : ∀ ω, |t c ω - m| ≤ 6 * δ := by
    intro ω
    have a := hbd c ω
    have hed : Real.exp δ ≤ 3 := le_trans (Real.exp_le_exp.2 hδ1) he.le
    have h1 : Real.exp δ - Real.exp (-δ) ≤ 6 * δ := by
      have h2 : Real.exp (-(2 * δ)) ≥ 1 - 2 * δ := by linarith [Real.add_one_le_exp (-(2 * δ))]
      have h3 : Real.exp (-δ) = Real.exp δ * Real.exp (-(2 * δ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 : 0 < Real.exp δ := Real.exp_pos δ
      rw [h3]; nlinarith
    rw [abs_le]; constructor <;> linarith [hmb.1, hmb.2]
  -- integrability
  have iF : Integrable F μ := int_of_bd mF _ (fun ω => by
    rw [abs_of_pos (hFpos ω)]; exact hFle ω)
  have iPi : Integrable (fun ω => ∏ b ∈ S, t b ω) μ := int_of_bd mS (Real.exp (δ * S.card)) (fun ω => by
    rw [abs_of_pos (Finset.prod_pos (fun b _ => hpos b ω))]; exact (prod_t_bd h0 hbd S ω).2)
  have iP : Integrable (fun ω => t c ω * ∏ b ∈ S, t b ω) μ :=
    int_of_bd ((hm c).mul mS) (Real.exp δ * Real.exp (δ * S.card)) (fun ω => by
      have := hpos c ω
      have h2 := (hbd c ω).2
      have h3 := (prod_t_bd h0 hbd S ω).2
      have h4 : 0 < ∏ b ∈ S, t b ω := Finset.prod_pos (fun b _ => hpos b ω)
      rw [abs_of_pos (mul_pos this h4)]
      exact mul_le_mul h2 h3 h4.le (Real.exp_pos _).le)
  -- P and Q
  set Q : ℝ := ∫ ω, ∏ b ∈ S, t b ω ∂μ with hQ
  set P : ℝ := ∫ ω, t c ω * ∏ b ∈ S, t b ω ∂μ with hP
  have hZc : ZP μ t (insert c S) = P := by
    unfold ZP; simp only [Finset.prod_insert hc]; rfl
  have hZS : ZP μ t S = Q := rfl
  have hQF : (1 / 3) * ∫ ω, F ω ∂μ ≤ Q := by
    have : ∫ ω, (1 / 3 : ℝ) * F ω ∂μ ≤ Q :=
      integral_mono (iF.const_mul _) iPi (fun ω => by
        rw [hPi ω]
        have := hGb ω
        have := hFpos ω
        have e4 : Real.exp (-(Δ₀ * δ)) ≥ 1 / 3 := le_trans e3 (Real.exp_le_exp.2 (by linarith))
        nlinarith)
    rwa [integral_const_mul] at this
  have hFpos' : 0 < ∫ ω, F ω ∂μ := by
    have : ∫ _ω, Real.exp (-(δ * (S \ N).card)) ∂μ ≤ ∫ ω, F ω ∂μ :=
      integral_mono (integrable_const _) iF (fun ω => (prod_t_bd h0 hbd _ ω).1)
    simp at this
    exact lt_of_lt_of_le (Real.exp_pos _) this
  have hQpos : 0 < Q := by linarith
  -- independence: ∫ (t_c - m) F = 0
  have hind0 : ∫ ω, t c ω * F ω ∂μ = m * ∫ ω, F ω ∂μ := by
    have hind := hI.comp (φ := id) (ψ := fun x : (↥(S \ N) → ℝ) => ∏ b, x b) measurable_id
      (Finset.measurable_prod _ (fun b _ => measurable_pi_apply b))
    have mF' : Measurable ((fun x : (↥(S \ N) → ℝ) => ∏ b, x b) ∘ fun ω (b : ↥(S \ N)) => t b ω) :=
      (Finset.measurable_prod _ (fun b _ => measurable_pi_apply b)).comp
        (measurable_pi_iff.2 (fun b => hm b))
    have hmul := hind.integral_mul_eq_mul_integral (hm c).aestronglyMeasurable
      mF'.aestronglyMeasurable
    have eF : ∀ ω, (∏ b : ↥(S \ N), t b ω) = F ω := fun ω => by
      simp only [hF]; exact Finset.prod_coe_sort (S \ N) (fun c => t c ω)
    simp only [Function.comp_def, eF, id] at hmul
    exact hmul
  -- the error term
  have hdiff : P - m * Q = ∫ ω, (t c ω - m) * (G ω - 1) * F ω ∂μ := by
    have e1 : ∀ ω, t c ω * ∏ b ∈ S, t b ω - m * ∏ b ∈ S, t b ω =
        (t c ω - m) * (G ω - 1) * F ω + (t c ω * F ω - m * F ω) := by
      intro ω; rw [hPi ω]; ring
    have i1 : Integrable (fun ω => t c ω * ∏ b ∈ S, t b ω - m * ∏ b ∈ S, t b ω) μ :=
      iP.sub (iPi.const_mul _)
    have iA : Integrable (fun ω => t c ω * F ω) μ :=
      int_of_bd ((hm c).mul mF) (Real.exp δ * Real.exp (δ * (S \ N).card)) (fun ω => by
        have := hpos c ω
        rw [abs_of_pos (mul_pos this (hFpos ω))]
        exact mul_le_mul (hbd c ω).2 (hFle ω) (hFpos ω).le (Real.exp_pos _).le)
    have iB : Integrable (fun ω => (t c ω - m) * (G ω - 1) * F ω) μ := by
      refine int_of_bd (((hm c).sub_const m).mul (mG.sub_const 1) |>.mul mF)
        (6 * δ * (3 * (Δ₀ * δ)) * Real.exp (δ * (S \ N).card)) (fun ω => ?_)
      rw [abs_mul, abs_mul, abs_of_pos (hFpos ω)]
      have h1 := hdev ω
      have h2 := hG1 ω
      have h3 := hFle ω
      have := hFpos ω
      calc |t c ω - m| * |G ω - 1| * F ω ≤ (6 * δ) * (3 * (Δ₀ * δ)) * F ω := by
            gcongr
        _ ≤ _ := by gcongr
    have : P - m * Q = ∫ ω, ((t c ω * ∏ b ∈ S, t b ω) - m * ∏ b ∈ S, t b ω) ∂μ := by
      rw [integral_sub iP (iPi.const_mul _), integral_const_mul]
    rw [this]
    simp only [e1]
    have iC : Integrable (fun ω => t c ω * F ω - m * F ω) μ := iA.sub (iF.const_mul m)
    rw [integral_add iB iC, integral_sub iA (iF.const_mul m), integral_const_mul, hind0]
    ring
  have hdiffb : |P - m * Q| ≤ 18 * Δ₀ * δ ^ 2 * ∫ ω, F ω ∂μ := by
    rw [hdiff]
    have iB' : Integrable (fun ω => 18 * Δ₀ * δ ^ 2 * F ω) μ := iF.const_mul _
    have := norm_integral_le_of_norm_le (f := fun ω => (t c ω - m) * (G ω - 1) * F ω) iB' (Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hFpos ω)]
      have h1 := hdev ω
      have h2 := hG1 ω
      have := hFpos ω
      calc |t c ω - m| * |G ω - 1| * F ω ≤ (6 * δ) * (3 * (Δ₀ * δ)) * F ω := by gcongr
        _ = 18 * Δ₀ * δ ^ 2 * F ω := by ring))
    rw [integral_const_mul] at this
    rwa [Real.norm_eq_abs] at this
  -- logs
  have hPge : Q / 3 ≤ P := by
    have : ∫ ω, Real.exp (-δ) * ∏ b ∈ S, t b ω ∂μ ≤ P :=
      integral_mono (iPi.const_mul _) iP (fun ω => by
        have := (hbd c ω).1
        have h4 : 0 < ∏ b ∈ S, t b ω := Finset.prod_pos (fun b _ => hpos b ω)
        nlinarith)
    rw [integral_const_mul] at this
    have e4 : Real.exp (-δ) ≥ 1 / 3 := le_trans e3 (Real.exp_le_exp.2 (by linarith))
    nlinarith
  have hmQge : Q / 3 ≤ m * Q := by
    have e4 : Real.exp (-δ) ≥ 1 / 3 := le_trans e3 (Real.exp_le_exp.2 (by linarith))
    nlinarith [hmb.1]
  have hlog := abs_log_sub_le_of_ge (a := Q / 3) (by positivity) hPge hmQge
  have hm0 : 0 < m := lt_of_lt_of_le (Real.exp_pos _) hmb.1
  have hlam : lam μ t c S - Real.log m = Real.log P - Real.log (m * Q) := by
    unfold lam
    rw [hZc, hZS, Real.log_mul hm0.ne' hQpos.ne']; ring
  rw [hlam]
  refine hlog.trans ?_
  rw [div_div_eq_mul_div, div_le_iff₀ hQpos]
  have hd : 0 ≤ 18 * Δ₀ * δ ^ 2 := by positivity
  nlinarith [hdiffb, hQF, hFpos', mul_nonneg hd hFpos'.le]

/-- **First-order bound for a graph of bounded degree.**  If `t_c` is independent of the `t_b`,
`b ∈ S` not adjacent to `c` (the hypothesis `IndepAdj`), `c ∉ S`, `Δ ≥ 1` bounds the number of
neighbours of `c` and `Δ δ ≤ 1`, then `|λ_c(S) - log E t_c| ≤ 162 Δ δ²`. -/
theorem first_order_adj {adj : Λ → Λ → Prop} (h0 : 0 ≤ δ) (hm : ∀ c, Measurable (t c))
    (hbd : ∀ c ω, Real.exp (-δ) ≤ t c ω ∧ t c ω ≤ Real.exp δ) (hI : IndepAdj adj μ t)
    (Δ : ℕ) (hΔ1 : 1 ≤ Δ) (hΔ : ∀ s, (Nb adj s).card ≤ Δ) (hx : (Δ : ℝ) * δ ≤ 1)
    {c : Λ} {S : Finset Λ} (hc : c ∉ S) :
    |lam μ t c S - Real.log (∫ ω, t c ω ∂μ)| ≤ 162 * (Δ : ℝ) * δ ^ 2 := by
  set N : Finset Λ := S.filter (fun b => adj c b) with hNdef
  have hNS : N ⊆ S := Finset.filter_subset _ _
  have hNcard : (N.card : ℝ) ≤ Δ := by
    have : N ⊆ Nb adj c := fun b hb => by
      simp only [hNdef, Finset.mem_filter] at hb
      simp [Nb, hb.2]
    exact_mod_cast (Finset.card_le_card this).trans (hΔ c)
  have hdis : Disjoint ({c} : Finset Λ) (S \ N) := by
    rw [Finset.disjoint_singleton_left]; intro h; exact hc (Finset.mem_sdiff.1 h).1
  have hna : ∀ a ∈ ({c} : Finset Λ), ∀ b ∈ S \ N, ¬ adj a b := by
    intro a ha b hb
    rw [Finset.mem_singleton] at ha; subst ha
    intro hab
    have := Finset.mem_sdiff.1 hb
    exact this.2 (by simp only [hNdef, Finset.mem_filter]; exact ⟨this.1, hab⟩)
  have h1 := hI {c} (S \ N) hdis hna
  have mφ : Measurable (fun x : (↥({c} : Finset Λ) → ℝ) => x ⟨c, Finset.mem_singleton_self c⟩) :=
    measurable_pi_apply (⟨c, Finset.mem_singleton_self c⟩ : ↥({c} : Finset Λ))
  have h2 : IndepFun (t c) (fun ω (b : ↥(S \ N)) => t b ω) μ :=
    h1.comp (ψ := id) mφ measurable_id
  exact first_order h0 hm hbd (Nat.one_le_cast.2 hΔ1) hx hc hNS hNcard h2

end
end Cluster
end UVLean
