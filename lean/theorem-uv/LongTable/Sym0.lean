/- Reply 15, job H: `w₀` as a product of symmetric kernels (half potential weight at both ends). -/
import LongTable.Chain2

open MeasureTheory Set

namespace UVLean
namespace Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

/-- The symmetric one-sub-step kernel `k_sym(U,V) = w_{t/2}(U) q_t(U,V) w_{t/2}(V)`. -/
noncomputable def kSym (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Ker (μL L G) :=
  mk (fun p => wf D lam (t / 2) p.1 * qf D t p.1 p.2 * wf D lam (t / 2) p.2)
    (((cont_wf D hP lam (t / 2)).comp continuous_fst |>.mul (cont_qf D hK ht)).mul
      ((cont_wf D hP lam (t / 2)).comp continuous_snd))

theorem ev_kSym (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) (p) :
    (kSym (L := L) D hK hP lam ht).ev p = wf D lam (t / 2) p.1 * qf D t p.1 p.2 * wf D lam (t / 2) p.2 := rfl

/-- `k_sym` is symmetric. -/
theorem kSym_symm (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t)
    (U V : Link L → G) :
    (kSym (L := L) D hK hP lam ht).ev (U, V) = (kSym (L := L) D hK hP lam ht).ev (V, U) := by
  rw [ev_kSym, ev_kSym]; simp only []
  rw [qf_symm D hK t U V]; ring

/-- `k_sym` is invariant under `(U, V) ↦ (U^h, V^h)`. -/
theorem kSym_gact (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam : ℝ) {t : ℝ}
    (ht : 0 < t) (h : Sites L → G) (U V : Link L → G) :
    (kSym (L := L) D hK hP lam ht).ev (gact h U, gact h V) = (kSym (L := L) D hK hP lam ht).ev (U, V) := by
  rw [ev_kSym, ev_kSym]; simp only []
  rw [wf_gact D hC, wf_gact D hC, qf_gact D hK]

theorem wf_half (D : Gauge G) (lam t : ℝ) (U : Link L → G) :
    wf D lam (t / 2) U * wf D lam (t / 2) U = wf D lam t U := by
  unfold wf; rw [← Real.exp_add]; congr 1; ring

/-- The symmetric kernel of one time step with `S = j + 1` sub-steps. -/
noncomputable def kStepSym (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t)
    (j : ℕ) : Ker (μL L G) :=
  Ker.kmul (kSym (L := L) D hK hP lam ht) j (kSym D hK hP lam ht)

/-- The relation between the two kernels: `k_S(U,V) w_{t/2}(V) = w_{t/2}(U) k_S^{sym}(U,V)`. -/
theorem kStep_sym_rel (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t)
    (j : ℕ) (U V : Link L → G) :
    (kStep (L := L) D hK hP lam ht j).ev (U, V) * wf D lam (t / 2) V =
      wf D lam (t / 2) U * (kStepSym (L := L) D hK hP lam ht j).ev (U, V) := by
  have key : ∀ (n : ℕ) (b b' : Ker (μL L G)),
      (∀ U V, b.ev (U, V) * wf D lam (t / 2) V = wf D lam (t / 2) U * b'.ev (U, V)) →
      ∀ U V, (Ker.kmul (kK (L := L) D hK hP lam ht) n b).ev (U, V) * wf D lam (t / 2) V =
        wf D lam (t / 2) U * (Ker.kmul (kSym (L := L) D hK hP lam ht) n b').ev (U, V) := by
    intro n
    induction n with
    | zero => intro b b' h; exact h
    | succ n ih =>
      intro b b' h
      refine ih (kK D hK hP lam ht * b) (kSym D hK hP lam ht * b') ?_
      intro U V
      simp only [Ker.ev_mul]
      rw [← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
      simp only []
      have h1 := h W V
      have e1 : (kK (L := L) D hK hP lam ht).ev (U, W) * wf D lam (t / 2) W =
          wf D lam (t / 2) U * (kSym (L := L) D hK hP lam ht).ev (U, W) := by
        rw [ev_kK, ev_kSym]; simp only []
        have := wf_half D lam t U
        rw [← this]; ring
      calc (kK (L := L) D hK hP lam ht).ev (U, W) * b.ev (W, V) * wf D lam (t / 2) V
          = (kK (L := L) D hK hP lam ht).ev (U, W) * (b.ev (W, V) * wf D lam (t / 2) V) := by ring
        _ = (kK (L := L) D hK hP lam ht).ev (U, W) * (wf D lam (t / 2) W * b'.ev (W, V)) := by rw [h1]
        _ = ((kK (L := L) D hK hP lam ht).ev (U, W) * wf D lam (t / 2) W) * b'.ev (W, V) := by ring
        _ = _ := by rw [e1]; ring
  unfold kStep kStepSym
  refine key j _ _ ?_ U V
  intro U V
  rw [ev_kK, ev_kSym]; simp only []
  have := wf_half D lam t U
  rw [← this]; ring

theorem prod_cyc_div {n : ℕ} [NeZero n] (f : ZMod n → ℝ) (hf : ∀ t, f t ≠ 0) :
    ∏ t : ZMod n, (f t / f (t + 1)) = 1 := by
  rw [Finset.prod_div_distrib]
  have : ∏ t : ZMod n, f (t + 1) = ∏ t : ZMod n, f t :=
    Fintype.prod_equiv (Equiv.addRight (1 : ZMod n)) _ _ (fun t => rfl)
  rw [this, div_self]
  exact Finset.prod_ne_zero_iff.2 fun t _ => hf t

/-- **`w₀` as the product of the symmetric step kernels.** -/
theorem w0_eq_symprod (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam : ℝ)
    {τ : ℝ} (hτ : 0 < τ) (j : ℕ) {Nt : ℕ} [NeZero Nt] (U : Lat3.Conf (n3 L Nt) G) :
    w0 D hK hP lam hτ j U =
      ∏ t : ZMod Nt, (kStepSym (L := L) D hK hP lam hτ j).ev (spat U t, gact (temp U t) (spat U (t + 1))) := by
  unfold w0
  set s : ZMod Nt → ℝ := fun t => wf D lam (τ / 2) (spat U t) with hs
  have hs0 : ∀ t, 0 < s t := fun t => wf_pos D lam _ _
  have h1 : ∀ t : ZMod Nt, (kStep (L := L) D hK hP lam hτ j).ev (spat U t, gact (temp U t) (spat U (t + 1))) =
      (s t / s (t + 1)) * (kStepSym (L := L) D hK hP lam hτ j).ev (spat U t, gact (temp U t) (spat U (t + 1))) := by
    intro t
    have := kStep_sym_rel D hK hP lam hτ j (spat U t) (gact (temp U t) (spat U (t + 1)))
    rw [wf_gact D hC] at this
    have hpos := hs0 (t + 1)
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
    exact this
  rw [Finset.prod_congr rfl fun t _ => h1 t, Finset.prod_mul_distrib,
    prod_cyc_div s (fun t => (hs0 t).ne'), one_mul]

end
end Chain
end UVLean
