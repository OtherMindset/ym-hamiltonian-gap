/- Slice independence, part 3: the one-plaquette estimate
   `∫∫ x_τ(U,W) |w_t(W) - w_t(U)| ≤ 8 L² λ t √τ`, from the group data `SliceData`. -/
import LongTable.SliceError

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

/-- The one-plaquette facts: a distance function `dd` with `dd(g)² = f(g)` in the intended examples. -/
structure SliceData (D : Gauge G) where
  dd : G → ℝ
  cont : Continuous dd
  nonneg : ∀ g, 0 ≤ dd g
  lip : ∀ a b c e a' b' c' e' : G,
    |D.f (a * b * c⁻¹ * e⁻¹) - D.f (a' * b' * c'⁻¹ * e'⁻¹)| ≤
      2 * (dd (a⁻¹ * a') + dd (b⁻¹ * b') + dd (c⁻¹ * c') + dd (e⁻¹ * e'))
  moment : ∀ t : ℝ, 0 < t → ∫ g, D.p t g * dd g ∂(haarP G) ≤ Real.sqrt t

theorem abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have key : ∀ a b : ℝ, 0 ≤ b → b ≤ a → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    intro a b hb hba
    have h1 : Real.exp (-a) ≤ Real.exp (-b) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    have h2 : Real.exp (-a) = Real.exp (-b) * Real.exp (-(a - b)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : 1 - (a - b) ≤ Real.exp (-(a - b)) := by linarith [Real.add_one_le_exp (-(a - b))]
    have h4 : 0 < Real.exp (-b) := Real.exp_pos _
    have h5 : Real.exp (-b) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    rw [h2]
    nlinarith
  rcases le_total b a with h | h
  · exact key a b hb h
  · rw [abs_sub_comm, abs_sub_comm a b]; exact key b a ha h

/-- One link: `∫ q_τ(U, Z) dd(U_e⁻¹ Z_e) dZ ≤ √τ`. -/
theorem qf_link_moment (D : Gauge G) (hK : KernelFacts D) (sd : SliceData D) {τ : ℝ} (hτ : 0 < τ)
    (U : Link L → G) (e : Link L) :
    ∫ Z, qf D τ U Z * sd.dd ((U e)⁻¹ * Z e) ∂(μL L G) ≤ Real.sqrt τ := by
  unfold qf μL
  have h : ∀ Z : Link L → G, (∏ e' : Link L, D.p τ ((U e')⁻¹ * Z e')) * sd.dd ((U e)⁻¹ * Z e) =
      ∏ e' : Link L, (D.p τ ((U e')⁻¹ * Z e') * (if e' = e then sd.dd ((U e')⁻¹ * Z e') else 1)) := by
    intro Z
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single e]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ e) h
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Link L => haarP G)
    (fun e' (z : G) => D.p τ ((U e')⁻¹ * z) * (if e' = e then sd.dd ((U e')⁻¹ * z) else 1))]
  rw [Finset.prod_eq_single e]
  · simp only [ite_true]
    rw [integral_mul_left_eq_self (fun z => D.p τ z * sd.dd z) (U e)⁻¹]
    exact sd.moment τ hτ
  · intro e' _ hne
    simp only [hne, ite_false, mul_one]
    rw [integral_mul_left_eq_self (fun z => D.p τ z) (U e')⁻¹]
    exact (hK.mass τ hτ)
  · intro h; exact absurd (Finset.mem_univ e) h

/-- Gauge average removal. -/
theorem int_xf_eq_qf (D : Gauge G) (hK : KernelFacts D) (hC : PlaqConj D) (hP : PlaqFacts D) {τ : ℝ} (hτ : 0 < τ)
    (lam t : ℝ) (U : Link L → G) :
    ∫ Z, xf D τ U Z * |wf D lam t Z - wf D lam t U| ∂(μL L G) =
      ∫ Z, qf D τ U Z * |wf D lam t Z - wf D lam t U| ∂(μL L G) := by
  set g : (Link L → G) → ℝ := fun Z => |wf D lam t Z - wf D lam t U| with hg
  have hgc : Continuous g := continuous_abs.comp ((cont_wf (L := L) D hP lam t).sub continuous_const)
  have hginv : ∀ (h : Sites L → G) Z, g (gact h Z) = g Z := by
    intro h Z
    show |wf D lam t (gact h Z) - wf D lam t U| = |wf D lam t Z - wf D lam t U|
    rw [wf_gact D hC]
  have e1 : ∀ Z, xf D τ U Z * |wf D lam t Z - wf D lam t U| =
      ∫ h, qf D τ U (gact h Z) * g Z ∂(νL L G) := by
    intro Z; unfold xf; rw [integral_mul_const]
  simp_rw [e1]
  have hjc : Continuous (fun p : (Link L → G) × (Sites L → G) => qf D τ U (gact p.2 p.1) * g p.1) :=
    ((cont_qf (L := L) D hK hτ).comp (continuous_const.prodMk
      (continuous_gact_pair.comp (continuous_snd.prodMk continuous_fst)))).mul (hgc.comp continuous_fst)
  rw [swap_cont (μL L G) (νL L G) (fun Z h => qf D τ U (gact h Z) * g Z) hjc]
  have : ∀ h : Sites L → G, ∫ Z, qf D τ U (gact h Z) * g Z ∂(μL L G) =
      ∫ Z, qf D τ U Z * g Z ∂(μL L G) := by
    intro h
    have := integral_gact h (fun Z => qf D τ U Z * g Z)
    simp only [hginv] at this
    exact this
  simp_rw [this]
  simp
  rfl

/-- The four link-distances around a plaquette. -/
noncomputable def ddq (D : Gauge G) (sd : SliceData D) (U W : Link L → G) (x : Sites L) : ℝ :=
  sd.dd ((U (x, 0))⁻¹ * W (x, 0)) + sd.dd ((U (shift 0 x, 1))⁻¹ * W (shift 0 x, 1)) +
    sd.dd ((U (shift 1 x, 0))⁻¹ * W (shift 1 x, 0)) + sd.dd ((U (x, 1))⁻¹ * W (x, 1))

theorem wf_diff_le (D : Gauge G) (hP : PlaqFacts D) (sd : SliceData D) {lam t : ℝ} (hl : 0 ≤ lam) (ht : 0 < t)
    (U W : Link L → G) :
    |wf D lam t W - wf D lam t U| ≤ 2 * (t * lam) * ∑ x : Sites L, ddq D sd U W x := by
  have h1 := abs_exp_neg_sub_le (a := t * lam * ∑ x : Sites L, D.f (plaq W x))
    (b := t * lam * ∑ x : Sites L, D.f (plaq U x))
    (mul_nonneg (mul_nonneg ht.le hl) (sum_f_nonneg D hP W)) (mul_nonneg (mul_nonneg ht.le hl) (sum_f_nonneg D hP U))
  have e : ∀ V : Link L → G, wf D lam t V = Real.exp (-(t * lam * ∑ x : Sites L, D.f (plaq V x))) := by
    intro V; unfold wf; congr 1; ring
  rw [e, e]
  refine h1.trans ?_
  have h2 : |t * lam * ∑ x : Sites L, D.f (plaq W x) - t * lam * ∑ x : Sites L, D.f (plaq U x)| =
      t * lam * |∑ x : Sites L, D.f (plaq W x) - ∑ x : Sites L, D.f (plaq U x)| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg ht.le hl)]
  rw [h2]
  have h3 : |∑ x : Sites L, D.f (plaq W x) - ∑ x : Sites L, D.f (plaq U x)| ≤
      ∑ x : Sites L, 2 * ddq D sd U W x := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_sub_comm]
    unfold plaq ddq
    exact sd.lip _ _ _ _ _ _ _ _
  rw [← Finset.mul_sum] at h3
  have := mul_le_mul_of_nonneg_left h3 (mul_nonneg ht.le hl)
  nlinarith [this]

theorem card_sites : Fintype.card (Sites L) = L ^ 2 := by
  simp [Sites, Fintype.card_prod, ZMod.card]; ring

theorem int_q_ddq (D : Gauge G) (hK : KernelFacts D) (sd : SliceData D) {τ : ℝ} (hτ : 0 < τ)
    (U : Link L → G) (x : Sites L) :
    ∫ Z, qf D τ U Z * ddq D sd U Z x ∂(μL L G) ≤ 4 * Real.sqrt τ := by
  have hq : Continuous (fun Z : Link L → G => qf D τ U Z) :=
    (cont_qf (L := L) D hK hτ).comp (continuous_const.prodMk continuous_id)
  have hl : ∀ e : Link L, Continuous (fun Z : Link L → G => sd.dd ((U e)⁻¹ * Z e)) :=
    fun e => sd.cont.comp (continuous_const.mul (continuous_apply e))
  have hi : ∀ e : Link L, Integrable (fun Z : Link L → G => qf D τ U Z * sd.dd ((U e)⁻¹ * Z e)) (μL L G) :=
    fun e => Ker.integrable_of_cont (hq.mul (hl e))
  have e1 : ∀ Z, qf D τ U Z * ddq D sd U Z x =
      qf D τ U Z * sd.dd ((U (x, 0))⁻¹ * Z (x, 0)) + qf D τ U Z * sd.dd ((U (shift 0 x, 1))⁻¹ * Z (shift 0 x, 1))
      + qf D τ U Z * sd.dd ((U (shift 1 x, 0))⁻¹ * Z (shift 1 x, 0)) + qf D τ U Z * sd.dd ((U (x, 1))⁻¹ * Z (x, 1)) := by
    intro Z; unfold ddq; ring
  simp_rw [e1]
  set A : (Link L → G) → ℝ := fun Z => qf D τ U Z * sd.dd ((U (x, 0))⁻¹ * Z (x, 0)) with hA
  set B : (Link L → G) → ℝ := fun Z => qf D τ U Z * sd.dd ((U (shift 0 x, 1))⁻¹ * Z (shift 0 x, 1)) with hB
  set C : (Link L → G) → ℝ := fun Z => qf D τ U Z * sd.dd ((U (shift 1 x, 0))⁻¹ * Z (shift 1 x, 0)) with hC
  set E : (Link L → G) → ℝ := fun Z => qf D τ U Z * sd.dd ((U (x, 1))⁻¹ * Z (x, 1)) with hE
  have iA : Integrable A (μL L G) := hi _
  have iB : Integrable B (μL L G) := hi _
  have iC : Integrable C (μL L G) := hi _
  have iE : Integrable E (μL L G) := hi _
  have h1 : ∫ Z, (A Z + B Z) ∂(μL L G) = ∫ Z, A Z ∂(μL L G) + ∫ Z, B Z ∂(μL L G) := integral_add iA iB
  have h2 : ∫ Z, (A Z + B Z + C Z) ∂(μL L G) = ∫ Z, (A Z + B Z) ∂(μL L G) + ∫ Z, C Z ∂(μL L G) :=
    integral_add (iA.add iB) iC
  have h3 : ∫ Z, (A Z + B Z + C Z + E Z) ∂(μL L G) = ∫ Z, (A Z + B Z + C Z) ∂(μL L G) + ∫ Z, E Z ∂(μL L G) :=
    integral_add ((iA.add iB).add iC) iE
  show ∫ Z, (A Z + B Z + C Z + E Z) ∂(μL L G) ≤ _
  rw [h3, h2, h1]
  have := qf_link_moment D hK sd hτ U (x, 0)
  have := qf_link_moment D hK sd hτ U (shift 0 x, 1)
  have := qf_link_moment D hK sd hτ U (shift 1 x, 0)
  have := qf_link_moment D hK sd hτ U (x, 1)
  linarith

theorem plaq_estimate (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (sd : SliceData D)
    {lam : ℝ} (hl : 0 ≤ lam) {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) (U : Link L → G) :
    ∫ Z, xf D τ U Z * |wf D lam t Z - wf D lam t U| ∂(μL L G) ≤
      8 * (L : ℝ) ^ 2 * (t * lam) * Real.sqrt τ := by
  rw [int_xf_eq_qf D hK hC hP hτ]
  have hq : Continuous (fun Z : Link L → G => qf D τ U Z) :=
    (cont_qf (L := L) D hK hτ).comp (continuous_const.prodMk continuous_id)
  have hdd : ∀ x : Sites L, Continuous (fun Z : Link L → G => ddq D sd U Z x) := by
    intro x; unfold ddq
    have hl : ∀ e : Link L, Continuous (fun Z : Link L → G => sd.dd ((U e)⁻¹ * Z e)) :=
      fun e => sd.cont.comp (continuous_const.mul (continuous_apply e))
    exact (((hl _).add (hl _)).add (hl _)).add (hl _)
  have hS : Continuous (fun Z : Link L → G => ∑ x : Sites L, ddq D sd U Z x) :=
    continuous_finsetSum _ fun x _ => hdd x
  have hΔ : Continuous (fun Z : Link L → G => |wf D lam t Z - wf D lam t U|) :=
    continuous_abs.comp ((cont_wf (L := L) D hP lam t).sub continuous_const)
  calc ∫ Z, qf D τ U Z * |wf D lam t Z - wf D lam t U| ∂(μL L G)
      ≤ ∫ Z, qf D τ U Z * (2 * (t * lam) * ∑ x : Sites L, ddq D sd U Z x) ∂(μL L G) :=
        integral_mono (Ker.integrable_of_cont (hq.mul hΔ))
          (Ker.integrable_of_cont (hq.mul (continuous_const.mul hS))) fun Z =>
          mul_le_mul_of_nonneg_left (wf_diff_le D hP sd hl ht U Z) (qf_pos D hK hτ U Z).le
    _ = 2 * (t * lam) * ∑ x : Sites L, ∫ Z, qf D τ U Z * ddq D sd U Z x ∂(μL L G) := by
        have e : ∀ Z, qf D τ U Z * (2 * (t * lam) * ∑ x : Sites L, ddq D sd U Z x) =
            2 * (t * lam) * ∑ x : Sites L, qf D τ U Z * ddq D sd U Z x := by
          intro Z; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        simp_rw [e]
        rw [integral_const_mul]
        congr 1
        exact integral_finsetSum _ fun x _ => Ker.integrable_of_cont (hq.mul (hdd x))
    _ ≤ 2 * (t * lam) * ∑ x : Sites L, 4 * Real.sqrt τ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => int_q_ddq D hK sd hτ U x)
          (by positivity)
    _ = 8 * (L : ℝ) ^ 2 * (t * lam) * Real.sqrt τ := by
        rw [Finset.sum_const, Finset.card_univ, card_sites]
        simp; ring

theorem plaq_estimate_int (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
    (sd : SliceData D) {lam : ℝ} (hl : 0 ≤ lam) {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) :
    ∫ U, ∫ Z, xf D τ U Z * |wf D lam t Z - wf D lam t U| ∂(μL L G) ∂(μL L G) ≤
      8 * (L : ℝ) ^ 2 * (t * lam) * Real.sqrt τ := by
  have hc : Continuous (fun U : Link L → G => ∫ Z, xf D τ U Z * |wf D lam t Z - wf D lam t U| ∂(μL L G)) :=
    cont_param (μL L G) (fun U Z => xf D τ U Z * |wf D lam t Z - wf D lam t U|)
      ((cont_xf (L := L) D hK hτ).mul (continuous_abs.comp
        (((cont_wf (L := L) D hP lam t).comp continuous_snd).sub ((cont_wf (L := L) D hP lam t).comp continuous_fst))))
  calc _ ≤ ∫ U : Link L → G, 8 * (L : ℝ) ^ 2 * (t * lam) * Real.sqrt τ ∂(μL L G) :=
        integral_mono (Ker.integrable_of_cont hc) (integrable_const _)
          fun U => plaq_estimate D hK hP hC sd hl ht hτ U
    _ = _ := by simp

end
end UVLean
