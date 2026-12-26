/- Generic part of the proof that `Z` exists and is bounded: from `KernelFacts` and `PlaqFacts` (and the
  conjugation invariance of the plaquette potential) for a compact group `G` on the `L × L` torus.
  Sections: gauge action; kernels on `Link L → G`; gauge average `x_t`; absorption; `Z_m = tr(K^m)`;
  monotonicity (via `Golden`); the limit; the bounds. -/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import LongTable.Statement
import LongTable.Golden
import LongTable.HaarTwoSided
import LongTable.KernelAlgebra

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

/-! ## The gauge action -/

theorem gact_gact (h h' : Sites L → G) (V : Link L → G) :
    gact h' (gact h V) = gact (h' * h) V := by
  funext e
  simp [gact, mul_assoc]

theorem gact_one (V : Link L → G) : gact (1 : Sites L → G) V = V := by
  funext e; simp [gact]

theorem gact_inv_gact (h : Sites L → G) (V : Link L → G) : gact h⁻¹ (gact h V) = V := by
  rw [gact_gact, inv_mul_cancel, gact_one]

theorem gact_gact_inv (h : Sites L → G) (V : Link L → G) : gact h (gact h⁻¹ V) = V := by
  rw [gact_gact, mul_inv_cancel, gact_one]

theorem continuous_gact (h : Sites L → G) : Continuous (gact (L := L) h) := by
  refine continuous_pi fun e => ?_
  unfold gact
  fun_prop

theorem continuous_gact_pair : Continuous (fun p : (Sites L → G) × (Link L → G) => gact p.1 p.2) := by
  refine continuous_pi fun e => ?_
  unfold gact
  have h1 : Continuous (fun p : (Sites L → G) × (Link L → G) => p.1 e.1) :=
    (continuous_apply _).comp continuous_fst
  have h2 : Continuous (fun p : (Sites L → G) × (Link L → G) => p.2 e) :=
    (continuous_apply _).comp continuous_snd
  have h3 : Continuous (fun p : (Sites L → G) × (Link L → G) => p.1 (shift e.2 e.1)) :=
    (continuous_apply _).comp continuous_fst
  exact (h1.mul h2).mul h3.inv

/-- The gauge action as a homeomorphism. -/
def gactHomeo (h : Sites L → G) : (Link L → G) ≃ₜ (Link L → G) where
  toFun := gact h
  invFun := gact h⁻¹
  left_inv V := gact_inv_gact h V
  right_inv V := gact_gact_inv h V
  continuous_toFun := continuous_gact h
  continuous_invFun := continuous_gact h⁻¹

/-- The product Haar measure on the links. -/
noncomputable def μL (L : ℕ) [NeZero L] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G] : Measure (Link L → G) :=
  Measure.pi fun _ => haarP G

/-- The product Haar measure on the gauge transformations. -/
noncomputable def νL (L : ℕ) [NeZero L] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G] : Measure (Sites L → G) :=
  Measure.pi fun _ => haarP G

instance : IsProbabilityMeasure (μL L G) := by unfold μL; infer_instance
instance : IsProbabilityMeasure (νL L G) := by unfold νL; infer_instance

theorem gact_measurePreserving (h : Sites L → G) :
    MeasurePreserving (gact h) (μL L G) (μL L G) := by
  unfold μL
  refine measurePreserving_pi (fun _ => haarP G) (fun _ => haarP G)
    (f := fun (e : Link L) (v : G) => h e.1 * v * (h (shift e.2 e.1))⁻¹) (fun e => ?_)
  exact (measurePreserving_mul_right (haarP G) _).comp (measurePreserving_mul_left (haarP G) _)

theorem integral_gact (h : Sites L → G) (F : (Link L → G) → ℝ) :
    ∫ V, F (gact h V) ∂(μL L G) = ∫ V, F V ∂(μL L G) :=
  (gact_measurePreserving h).integral_comp (gactHomeo h).toMeasurableEquiv.measurableEmbedding F

/-! ## Weights and transition kernels -/

/-- `f(h g h⁻¹) = f(g)`: the plaquette potential is a class function. -/
def PlaqConj (D : Gauge G) : Prop := ∀ g h : G, D.f (h * g * h⁻¹) = D.f g

/-- `q_t(U, V) = ∏_e p_t(U_e⁻¹ V_e)`. -/
noncomputable def qf (D : Gauge G) (t : ℝ) (U V : Link L → G) : ℝ :=
  ∏ e : Link L, D.p t ((U e)⁻¹ * V e)

/-- `w_t(U) = exp(-t λ Σ_x f(U_x))`. -/
noncomputable def wf (D : Gauge G) (lam t : ℝ) (U : Link L → G) : ℝ :=
  Real.exp (-t * lam * ∑ x : Sites L, D.f (plaq U x))

/-- The gauge average `x_t(U, V) = ∫ q_t(U, V^h) dh`. -/
noncomputable def xf (D : Gauge G) (t : ℝ) (U V : Link L → G) : ℝ :=
  ∫ h, qf D t U (gact h V) ∂(νL L G)

theorem plaq_gact (h : Sites L → G) (U : Link L → G) (x : Sites L) :
    plaq (gact h U) x = h x * plaq U x * (h x)⁻¹ := by
  simp only [plaq, gact, shift]
  simp [mul_assoc]

theorem wf_gact (D : Gauge G) (hC : PlaqConj D) (lam t : ℝ) (h : Sites L → G) (U : Link L → G) :
    wf D lam t (gact h U) = wf D lam t U := by
  have : ∑ x : Sites L, D.f (plaq (gact h U) x) = ∑ x : Sites L, D.f (plaq U x) :=
    Finset.sum_congr rfl fun x _ => by rw [plaq_gact, hC]
  unfold wf
  rw [this]

theorem qf_gact (D : Gauge G) (hK : KernelFacts D) (t : ℝ) (h : Sites L → G) (U V : Link L → G) :
    qf D t (gact h U) (gact h V) = qf D t U V := by
  unfold qf
  refine Finset.prod_congr rfl fun e _ => ?_
  have : ((gact h U e)⁻¹ * gact h V e) = h (shift e.2 e.1) * ((U e)⁻¹ * V e) * (h (shift e.2 e.1))⁻¹ := by
    simp [gact, mul_assoc]
  rw [this, hK.conj]

theorem qf_symm (D : Gauge G) (hK : KernelFacts D) (t : ℝ) (U V : Link L → G) :
    qf D t U V = qf D t V U := by
  unfold qf
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← hK.symm t ((U e)⁻¹ * V e)]
  simp

theorem qf_pos (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) (U V : Link L → G) :
    0 < qf D t U V :=
  Finset.prod_pos fun _ _ => hK.pos t ht _

theorem cont_p_slice (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) : Continuous (D.p t) := by
  have := hK.cont.comp_continuous (continuous_const.prodMk continuous_id : Continuous (fun g : G => (t, g)))
    (fun g => ⟨ht, mem_univ g⟩)
  exact this

theorem cont_qf (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : (Link L → G) × (Link L → G) => qf D t p.1 p.2) := by
  unfold qf
  refine continuous_finsetProd _ fun e _ => ?_
  have hp := cont_p_slice D hK ht
  have h1 : Continuous (fun p : (Link L → G) × (Link L → G) => p.1 e) :=
    (continuous_apply e).comp continuous_fst
  have h2 : Continuous (fun p : (Link L → G) × (Link L → G) => p.2 e) :=
    (continuous_apply e).comp continuous_snd
  exact hp.comp (h1.inv.mul h2)

theorem cont_wf (D : Gauge G) (hP : PlaqFacts D) (lam t : ℝ) : Continuous (wf D lam t (L := L)) := by
  unfold wf
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  refine continuous_finsetSum _ fun x _ => hP.cont.comp ?_
  unfold plaq
  have hl : ∀ e : Link L, Continuous (fun U : Link L → G => U e) := fun e => continuous_apply e
  exact ((((hl _).mul (hl _)).mul (hl _).inv).mul (hl _).inv)

/-! ## Kernels as elements of `Ker` -/

/-- A continuous function on pairs as an element of `Ker`. -/
noncomputable def mk (f : (Link L → G) × (Link L → G) → ℝ) (hf : Continuous f) : Ker (μL L G) :=
  Ker.ofC ⟨f, hf⟩

@[simp] theorem ev_mk (f : (Link L → G) × (Link L → G) → ℝ) (hf : Continuous f) (p) :
    (mk f hf).ev p = f p := rfl

/-- `q_t` as a kernel. -/
noncomputable def qK (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) : Ker (μL L G) :=
  mk (fun p => qf D t p.1 p.2) (cont_qf D hK ht)

theorem ev_qK (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) (p) :
    (qK (L := L) D hK ht).ev p = qf D t p.1 p.2 := rfl

/-- One link: `∫ p_s(a⁻¹ w) p_t(w⁻¹ b) dw = p_{s+t}(a⁻¹ b)`. -/
theorem link_semigroup (D : Gauge G) (hK : KernelFacts D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (a b : G) : ∫ w, D.p s (a⁻¹ * w) * D.p t (w⁻¹ * b) ∂(haarP G) = D.p (s + t) (a⁻¹ * b) := by
  rw [← integral_mul_left_eq_self (fun w => D.p s (a⁻¹ * w) * D.p t (w⁻¹ * b)) a]
  have : ∀ h : G, D.p s (a⁻¹ * (a * h)) * D.p t ((a * h)⁻¹ * b) = D.p s h * D.p t (h⁻¹ * (a⁻¹ * b)) := by
    intro h; simp [mul_assoc]
  simp_rw [this]
  exact hK.semigroup s t hs ht _

theorem qK_mul (D : Gauge G) (hK : KernelFacts D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    qK (L := L) D hK hs * qK D hK ht = qK D hK (add_pos hs ht) := by
  ext ⟨U, V⟩
  rw [Ker.ev_mul, ev_qK]
  simp only [ev_qK, qf]
  simp_rw [← Finset.prod_mul_distrib]
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Link L => haarP G)
    (fun e (w : G) => D.p s ((U e)⁻¹ * w) * D.p t (w⁻¹ * V e))
  show ∫ W, ∏ e : Link L, (D.p s ((U e)⁻¹ * W e) * D.p t ((W e)⁻¹ * V e)) ∂(Measure.pi fun _ => haarP G) = _
  rw [this]
  exact Finset.prod_congr rfl fun e _ => link_semigroup D hK hs ht _ _

/-! ## The gauge average -/

instance : (νL L G).IsMulLeftInvariant := by unfold νL; infer_instance
instance : (νL L G).IsMulRightInvariant := by unfold νL; infer_instance
instance : (νL L G).IsInvInvariant := by unfold νL; infer_instance

theorem cont_xf (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : (Link L → G) × (Link L → G) => xf D t p.1 p.2) := by
  unfold xf
  refine continuous_parametric_integral_of_continuous (μ := νL L G) (s := Set.univ)
    (f := fun (p : (Link L → G) × (Link L → G)) (h : Sites L → G) => qf D t p.1 (gact h p.2)) ?_ isCompact_univ |>.congr ?_
  · have hc := cont_qf (L := L) D hK ht
    have : Continuous (fun r : ((Link L → G) × (Link L → G)) × (Sites L → G) =>
        (r.1.1, gact r.2 r.1.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_gact_pair.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    exact hc.comp this
  · intro p; simp [Measure.restrict_univ]

/-- `x_t` as a kernel. -/
noncomputable def xK (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) : Ker (μL L G) :=
  mk (fun p => xf D t p.1 p.2) (cont_xf D hK ht)

theorem ev_xK (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) (p) :
    (xK (L := L) D hK ht).ev p = xf D t p.1 p.2 := rfl

theorem qf_gact_left (D : Gauge G) (hK : KernelFacts D) (t : ℝ) (h : Sites L → G) (U W : Link L → G) :
    qf D t (gact h U) W = qf D t U (gact h⁻¹ W) := by
  rw [← qf_gact D hK t h⁻¹ (gact h U) W, gact_inv_gact]

theorem xf_gact_left (D : Gauge G) (hK : KernelFacts D) (t : ℝ) (γ : Sites L → G) (U V : Link L → G) :
    xf D t (gact γ U) V = xf D t U V := by
  unfold xf
  simp_rw [qf_gact_left D hK t γ, gact_gact]
  exact integral_mul_left_eq_self (fun h => qf D t U (gact h V)) γ⁻¹

theorem xf_symm (D : Gauge G) (hK : KernelFacts D) (t : ℝ) (U V : Link L → G) :
    xf D t V U = xf D t U V := by
  unfold xf
  have : ∀ h : Sites L → G, qf D t V (gact h U) = qf D t U (gact h⁻¹ V) := fun h => by
    rw [qf_symm D hK, qf_gact_left D hK]
  simp_rw [this]
  exact integral_inv_eq_self (fun h => qf D t U (gact h V)) (νL L G)

theorem star_xK (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) :
    star (xK (L := L) D hK ht) = xK D hK ht := by
  ext ⟨U, V⟩
  simp only [Ker.ev_star, ev_xK]
  exact xf_symm D hK t U V

end

/-! ## Swapping integrals of continuous functions on compact spaces -/

section Swap
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Y] [CompactSpace Z]
  [MeasurableSpace Y] [MeasurableSpace Z] [BorelSpace Y] [BorelSpace Z]
  [SecondCountableTopology Y] [SecondCountableTopology Z] [T2Space Y] [T2Space Z]
  (m : Measure Y) (n : Measure Z) [IsFiniteMeasure m] [IsFiniteMeasure n]

theorem swap_cont (f : Y → Z → ℝ) (hf : Continuous (fun p : Y × Z => f p.1 p.2)) :
    ∫ y, ∫ z, f y z ∂n ∂m = ∫ z, ∫ y, f y z ∂m ∂n := by
  refine integral_integral_swap ?_
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem cont_param (f : Y → Z → ℝ) (hf : Continuous (fun p : Y × Z => f p.1 p.2)) :
    Continuous (fun y => ∫ z, f y z ∂n) := by
  have := continuous_parametric_integral_of_continuous (μ := n) (s := Set.univ) (f := f) hf isCompact_univ
  simpa [Measure.restrict_univ] using this

end Swap

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

theorem int_ab (D : Gauge G) (hK : KernelFacts D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (U V : Link L → G) (γ γ' : Sites L → G) :
    ∫ W, qf D s U (gact γ W) * qf D t W (gact γ' V) ∂(μL L G) = qf D (s + t) U (gact (γ * γ') V) := by
  have hG : ∀ W, qf D s U (gact γ W) * qf D t W (gact γ' V)
      = (fun W' => qf D s U W' * qf D t W' (gact (γ * γ') V)) (gact γ W) := by
    intro W
    simp only []
    rw [← gact_gact, qf_gact D hK]
  simp_rw [hG]
  rw [integral_gact γ (fun W' => qf D s U W' * qf D t W' (gact (γ * γ') V))]
  have := congrArg (fun k : Ker (μL L G) => k.ev (U, gact (γ * γ') V)) (qK_mul (L := L) D hK hs ht)
  simpa [Ker.ev_mul, ev_qK] using this

theorem xK_mul (D : Gauge G) (hK : KernelFacts D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    xK (L := L) D hK hs * xK D hK ht = xK D hK (add_pos hs ht) := by
  ext ⟨U, V⟩
  simp only [Ker.ev_mul, ev_xK]
  unfold xf
  set a : (Sites L → G) → (Link L → G) → ℝ := fun γ W => qf D s U (gact γ W) with ha
  set b : (Sites L → G) → (Link L → G) → ℝ := fun γ' W => qf D t W (gact γ' V) with hb
  have hcont_a : Continuous (fun r : (Sites L → G) × (Link L → G) => a r.1 r.2) := by
    have hc := cont_qf (L := L) D hK hs
    exact hc.comp (continuous_const.prodMk (continuous_gact_pair.comp continuous_id))
  have hcont_b : Continuous (fun r : (Sites L → G) × (Link L → G) => b r.1 r.2) := by
    have hc := cont_qf (L := L) D hK ht
    exact hc.comp (continuous_snd.prodMk
      (continuous_gact_pair.comp (continuous_fst.prodMk continuous_const)))
  -- step 1: product of two integrals as an iterated integral
  have step1 : ∀ W, (∫ γ, a γ W ∂(νL L G)) * (∫ γ', b γ' W ∂(νL L G))
      = ∫ γ, ∫ γ', a γ W * b γ' W ∂(νL L G) ∂(νL L G) := by
    intro W
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
    show a γ W * ∫ γ', b γ' W ∂(νL L G) = ∫ γ', a γ W * b γ' W ∂(νL L G)
    rw [integral_const_mul]
  show ∫ W, (∫ γ, a γ W ∂(νL L G)) * (∫ γ', b γ' W ∂(νL L G)) ∂(μL L G)
    = ∫ γ, qf D (s + t) U (gact γ V) ∂(νL L G)
  simp_rw [step1]
  -- step 2: swap W and γ
  rw [swap_cont (μL L G) (νL L G) (fun W γ => ∫ γ', a γ W * b γ' W ∂(νL L G)) ?_]
  · -- step 3: swap W and γ' for each γ
    have step3 : ∀ γ : Sites L → G, ∫ W, ∫ γ', a γ W * b γ' W ∂(νL L G) ∂(μL L G)
        = ∫ γ', ∫ W, a γ W * b γ' W ∂(μL L G) ∂(νL L G) := by
      intro γ
      refine swap_cont (μL L G) (νL L G) (fun W γ' => a γ W * b γ' W) ?_
      exact (hcont_a.comp (continuous_const.prodMk continuous_fst)).mul
        (hcont_b.comp (continuous_snd.prodMk continuous_fst))
    simp_rw [step3]
    have step4 : ∀ γ γ' : Sites L → G, ∫ W, a γ W * b γ' W ∂(μL L G)
        = qf D (s + t) U (gact (γ * γ') V) := fun γ γ' => int_ab D hK hs ht U V γ γ'
    simp_rw [step4]
    have step5 : ∀ γ : Sites L → G, ∫ γ', qf D (s + t) U (gact (γ * γ') V) ∂(νL L G)
        = ∫ γ', qf D (s + t) U (gact γ' V) ∂(νL L G) := fun γ =>
      integral_mul_left_eq_self (fun γ' => qf D (s + t) U (gact γ' V)) γ
    simp_rw [step5]
    simp
  · exact cont_param (νL L G) (fun (p : (Link L → G) × (Sites L → G)) (γ' : Sites L → G) =>
        a p.2 p.1 * b γ' p.1) (by
      exact (hcont_a.comp (continuous_snd.comp continuous_fst |>.prodMk (continuous_fst.comp continuous_fst))).mul
        (hcont_b.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))))

/-! ## Weighted kernels and absorption -/

/-- `k_t(U, V) = w_t(U) q_t(U, V)`. -/
noncomputable def kK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Ker (μL L G) :=
  mk (fun p => wf D lam t p.1 * qf D t p.1 p.2)
    ((cont_wf D hP lam t).comp continuous_fst |>.mul (cont_qf D hK ht))

/-- `K_t(U, V) = w_t(U) x_t(U, V)`. -/
noncomputable def KK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Ker (μL L G) :=
  mk (fun p => wf D lam t p.1 * xf D t p.1 p.2)
    ((cont_wf D hP lam t).comp continuous_fst |>.mul (cont_xf D hK ht))

theorem ev_kK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) (p) :
    (kK (L := L) D hK hP lam ht).ev p = wf D lam t p.1 * qf D t p.1 p.2 := rfl

theorem ev_KK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) (p) :
    (KK (L := L) D hK hP lam ht).ev p = wf D lam t p.1 * xf D t p.1 p.2 := rfl

theorem absorption (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) :
    kK (L := L) D hK hP lam ht * KK D hK hP lam ht = KK D hK hP lam ht * KK D hK hP lam ht := by
  ext ⟨U, V⟩
  simp only [Ker.ev_mul, ev_kK, ev_KK]
  have key : ∀ γ : Sites L → G, ∫ W, qf D t U (gact γ W) * (wf D lam t W * xf D t W V) ∂(μL L G)
      = ∫ W, qf D t U W * (wf D lam t W * xf D t W V) ∂(μL L G) := by
    intro γ
    have : ∀ W, qf D t U (gact γ W) * (wf D lam t W * xf D t W V)
        = (fun W' => qf D t U W' * (wf D lam t W' * xf D t W' V)) (gact γ W) := by
      intro W
      simp only []
      rw [wf_gact D hC, xf_gact_left D hK]
    simp_rw [this]
    exact integral_gact γ (fun W' => qf D t U W' * (wf D lam t W' * xf D t W' V))
  have hL : ∀ W, wf D lam t U * qf D t U W * (wf D lam t W * xf D t W V)
      = wf D lam t U * (qf D t U W * (wf D lam t W * xf D t W V)) := fun W => by ring
  simp_rw [hL]
  rw [integral_const_mul]
  have hR : ∀ W, wf D lam t U * xf D t U W * (wf D lam t W * xf D t W V)
      = wf D lam t U * ((∫ γ, qf D t U (gact γ W) ∂(νL L G)) * (wf D lam t W * xf D t W V)) := fun W => by
    unfold xf; ring
  simp_rw [hR]
  rw [integral_const_mul]
  congr 1
  have hI : ∀ W, (∫ γ, qf D t U (gact γ W) ∂(νL L G)) * (wf D lam t W * xf D t W V)
      = ∫ γ, qf D t U (gact γ W) * (wf D lam t W * xf D t W V) ∂(νL L G) := fun W => by
    rw [integral_mul_const]
  simp_rw [hI]
  have hcont : Continuous (fun p : (Link L → G) × (Sites L → G) =>
      qf D t U (gact p.2 p.1) * (wf D lam t p.1 * xf D t p.1 V)) := by
    have h1 : Continuous (fun p : (Link L → G) × (Sites L → G) => qf D t U (gact p.2 p.1)) :=
      (cont_qf (L := L) D hK ht).comp (continuous_const.prodMk (continuous_gact_pair.comp
        (continuous_snd.prodMk continuous_fst)))
    have h2 : Continuous (fun p : (Link L → G) × (Sites L → G) => wf D lam t p.1) :=
      (cont_wf D hP lam t).comp continuous_fst
    have h3 : Continuous (fun p : (Link L → G) × (Sites L → G) => xf D t p.1 V) :=
      (cont_xf (L := L) D hK ht).comp (continuous_fst.prodMk continuous_const)
    exact h1.mul (h2.mul h3)
  rw [swap_cont (μL L G) (νL L G) (fun W γ => qf D t U (gact γ W) * (wf D lam t W * xf D t W V)) hcont]
  simp_rw [key]
  simp

/-! ## `Z_m` as a trace -/

theorem last_eq_neg_one (n : ℕ) : (show ZMod (n + 1) from Fin.last n) = -1 := by
  have : ((n : ℕ) : ZMod (n + 1)) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast ZMod.natCast_self (n + 1)
  rw [← this]
  exact (ZMod.natCast_zmod_val (show ZMod (n + 1) from Fin.last n)).symm.trans (by simp [ZMod.val])

theorem castSucc_add_one (n : ℕ) (j : Fin n) :
    (show ZMod (n + 1) from j.castSucc) + 1 = (show ZMod (n + 1) from j.succ) :=
  Fin.coeSucc_eq_succ

theorem castSucc_ne_neg_one (n : ℕ) (j : Fin n) : (show ZMod (n + 1) from j.castSucc) ≠ -1 := by
  rw [← last_eq_neg_one]
  exact Fin.castSucc_lt_last j |>.ne

/-- The integrand of `Z_{n+1}` in `Fin` form. -/
theorem Zm_integrand (D : Gauge G) (lam t : ℝ) (n : ℕ) (h : Sites L → G) (U : Fin (n + 1) → Link L → G) :
    (∏ s : ZMod (n + 1), ∏ e : Link L, D.p t ((U s e)⁻¹ * seam h U s e)) *
        ∏ s : ZMod (n + 1), Real.exp (-t * lam * ∑ x : Sites L, D.f (plaq (U s) x))
      = ((∏ j : Fin n, (wf D lam t (U j.castSucc) * qf D t (U j.castSucc) (U j.succ))) *
          (wf D lam t (U (Fin.last n)) * qf D t (U (Fin.last n)) (gact h (U 0)))) := by
  have key : ∀ f : ZMod (n + 1) → ℝ, ∏ s : ZMod (n + 1), f s = ∏ s : Fin (n + 1), f s :=
    fun f => rfl
  rw [key, key, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hs : ∀ j : Fin n, seam h U (show ZMod (n + 1) from j.castSucc) = U j.succ := by
    intro j
    have h1 := castSucc_ne_neg_one n j
    have h2 := castSucc_add_one n j
    simp only [seam, h1, h2, ↓reduceIte]
  have hl : seam h U (show ZMod (n + 1) from Fin.last n) = gact h (U 0) := by
    have h1 := last_eq_neg_one n
    simp only [seam, h1, ↓reduceIte]
    rfl
  have hq : ∀ j : Fin n, ∏ e : Link L, D.p t ((U j.castSucc e)⁻¹ * seam h U (show ZMod (n + 1) from j.castSucc) e)
      = qf D t (U j.castSucc) (U j.succ) := by
    intro j; rw [hs j]; rfl
  have hql : ∏ e : Link L, D.p t ((U (Fin.last n) e)⁻¹ * seam h U (show ZMod (n + 1) from Fin.last n) e)
      = qf D t (U (Fin.last n)) (gact h (U 0)) := by
    rw [hl]; rfl
  simp only [hq, hql]
  unfold wf
  rw [Finset.prod_mul_distrib]
  ring

/-- `Z_{n+1}` as an iterated kernel integral over `Fin (n+1)` slices. -/
theorem Zm_succ_eq_Ichain (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam T : ℝ)
    (hT : 0 < T) (n : ℕ) :
    Zm D lam T L (n + 1) =
      Ker.Ichain (kK (L := L) D hK hP lam (show 0 < T / ((n + 1 : ℕ) : ℝ) by positivity))
        (KK D hK hP lam (show 0 < T / ((n + 1 : ℕ) : ℝ) by positivity)) n := by
  set t : ℝ := T / ((n + 1 : ℕ) : ℝ) with ht_def
  have ht : 0 < t := by positivity
  unfold Zm
  have h1 : ∀ (h : Sites L → G) (U : Fin (n + 1) → Link L → G),
      ((∏ s : ZMod (n + 1), ∏ e : Link L, D.p t ((U s e)⁻¹ * seam h U s e)) *
        ∏ s : ZMod (n + 1), Real.exp (-t * lam * ∑ x : Sites L, D.f (plaq (U s) x)))
      = ((∏ j : Fin n, (wf D lam t (U j.castSucc) * qf D t (U j.castSucc) (U j.succ))) *
          (wf D lam t (U (Fin.last n)) * qf D t (U (Fin.last n)) (gact h (U 0)))) :=
    fun h U => Zm_integrand D lam t n h U
  have hcU : ∀ i : Fin (n + 1), Continuous (fun p : (Sites L → G) × (Fin (n + 1) → Link L → G) => p.2 i) :=
    fun i => (continuous_apply i).comp continuous_snd
  have hqc : ∀ i j : Fin (n + 1), Continuous (fun p : (Sites L → G) × (Fin (n + 1) → Link L → G) =>
      qf D t (p.2 i) (p.2 j)) := fun i j =>
    (cont_qf (L := L) D hK ht).comp ((hcU i).prodMk (hcU j))
  have hwc : ∀ i : Fin (n + 1), Continuous (fun p : (Sites L → G) × (Fin (n + 1) → Link L → G) =>
      wf D lam t (p.2 i)) := fun i => (cont_wf D hP lam t).comp (hcU i)
  have hcont : Continuous (fun p : (Sites L → G) × (Fin (n + 1) → Link L → G) =>
      ((∏ j : Fin n, (wf D lam t (p.2 j.castSucc) * qf D t (p.2 j.castSucc) (p.2 j.succ))) *
          (wf D lam t (p.2 (Fin.last n)) * qf D t (p.2 (Fin.last n)) (gact p.1 (p.2 0))))) := by
    refine (continuous_finsetProd _ fun j _ => (hwc _).mul (hqc _ _)).mul ((hwc _).mul ?_)
    exact (cont_qf (L := L) D hK ht).comp ((hcU _).prodMk
      (continuous_gact_pair.comp (continuous_fst.prodMk (hcU 0))))
  have h2 : ∫ h, ∫ U : ZMod (n + 1) → Link L → G,
      (∏ s : ZMod (n + 1), ∏ e : Link L, D.p t ((U s e)⁻¹ * seam h U s e)) *
        ∏ s : ZMod (n + 1), Real.exp (-t * lam * ∑ x : Sites L, D.f (plaq (U s) x))
        ∂(Measure.pi fun _ : ZMod (n + 1) => Measure.pi fun _ : Link L => haarP G)
        ∂(Measure.pi fun _ : Sites L => haarP G)
      = ∫ h, ∫ U : Fin (n + 1) → Link L → G,
        ((∏ j : Fin n, (wf D lam t (U j.castSucc) * qf D t (U j.castSucc) (U j.succ))) *
          (wf D lam t (U (Fin.last n)) * qf D t (U (Fin.last n)) (gact h (U 0))))
        ∂(Measure.pi fun _ : Fin (n + 1) => μL L G) ∂(νL L G) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    exact h1 h U
  rw [h2]
  rw [swap_cont (νL L G) (Measure.pi fun _ : Fin (n + 1) => μL L G)
    (fun (h : Sites L → G) (U : Fin (n + 1) → Link L → G) =>
      ((∏ j : Fin n, (wf D lam t (U j.castSucc) * qf D t (U j.castSucc) (U j.succ))) *
          (wf D lam t (U (Fin.last n)) * qf D t (U (Fin.last n)) (gact h (U 0))))) hcont]
  unfold Ker.Ichain
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  beta_reduce
  rw [integral_const_mul, integral_const_mul]
  simp only [ev_kK, ev_KK]
  unfold xf
  ring

theorem mul_pw_absorb (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) (j : ℕ) :
    kK (L := L) D hK hP lam ht * pw (KK D hK hP lam ht) j = pw (KK D hK hP lam ht) (j + 1) := by
  induction j with
  | zero => exact absorption D hK hP hC lam ht
  | succ j _ =>
    show kK D hK hP lam ht * (KK D hK hP lam ht * pw (KK D hK hP lam ht) j) = _
    rw [← mul_assoc, absorption D hK hP hC lam ht, mul_assoc]
    rfl

theorem kmul_pw (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) (n : ℕ) : ∀ j : ℕ,
    Ker.kmul (kK (L := L) D hK hP lam ht) n (pw (KK D hK hP lam ht) j) = pw (KK D hK hP lam ht) (n + j) := by
  induction n with
  | zero => intro j; simp [Ker.kmul]
  | succ n ih =>
    intro j
    show Ker.kmul _ n (kK D hK hP lam ht * pw (KK D hK hP lam ht) j) = _
    rw [mul_pw_absorb D hK hP hC lam ht j, ih]
    congr 1; omega

/-- `Z_{n+1} = tr (K_t^{n+1})` with `t = T/(n+1)`. -/
theorem Zm_succ_eq_tr (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam T : ℝ)
    (hT : 0 < T) (n : ℕ) :
    Zm D lam T L (n + 1) =
      Ker.tr (μL L G) (pw (KK (L := L) D hK hP lam (show 0 < T / ((n + 1 : ℕ) : ℝ) by positivity)) n) := by
  rw [Zm_succ_eq_Ichain (L := L) D hK hP lam T hT n, Ker.Ichain_eq]
  have := kmul_pw (L := L) D hK hP hC lam (show 0 < T / ((n + 1 : ℕ) : ℝ) by positivity) n 0
  simpa [pw] using congrArg (Ker.tr (μL L G)) this

theorem Zm_eq_tr_of (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam T : ℝ)
    (hT : 0 < T) (m n : ℕ) [NeZero m] (hm : m = n + 1) :
    Zm D lam T L m =
      Ker.tr (μL L G) (pw (KK (L := L) D hK hP lam (show 0 < T / (m : ℝ) by
        have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
        positivity)) n) := by
  subst hm
  exact Zm_succ_eq_tr D hK hP hC lam T hT n

/-- `Z_{2^N} = tr (K_t^{[N]})` with `t = T/2^N` (`K^{[N]}` is `K` squared `N` times). -/
theorem Zm_two_pow (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam T : ℝ)
    (hT : 0 < T) (N : ℕ) {t : ℝ} (ht : 0 < t) (htN : t = T / ((2 ^ N : ℕ) : ℝ)) :
    Zm D lam T L (2 ^ N) = Ker.tr (μL L G) (sqit (KK (L := L) D hK hP lam ht) N) := by
  have h1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have key := Zm_eq_tr_of (L := L) D hK hP hC lam T hT (2 ^ N) (2 ^ N - 1) (by omega)
  rw [key, sqit_eq_pw]
  congr 2
  subst htN
  rfl

/-! ## Monotonicity along `m = 2^N` -/

/-- `m_t(U, V) = x_t(U, V) w_t(V)`. -/
noncomputable def mmK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Ker (μL L G) :=
  mk (fun p => xf D t p.1 p.2 * wf D lam t p.2)
    ((cont_xf D hK ht).mul ((cont_wf D hP lam t).comp continuous_snd))

/-- `a_t(U, W) = w_t(U)² x_t(U, W)`. -/
noncomputable def aK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Ker (μL L G) :=
  mk (fun p => wf D lam t p.1 ^ 2 * xf D t p.1 p.2)
    (((cont_wf D hP lam t).comp continuous_fst).pow 2 |>.mul (cont_xf D hK ht))

theorem star_mmK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    star (mmK (L := L) D hK hP lam ht) = KK D hK hP lam ht := by
  ext ⟨U, V⟩
  simp only [Ker.ev_star, mmK, ev_mk, ev_KK]
  rw [xf_symm D hK t V U]
  ring

theorem wf_add (D : Gauge G) (lam t : ℝ) (U : Link L → G) :
    wf D lam (t + t) U = wf D lam t U ^ 2 := by
  unfold wf
  rw [sq, ← Real.exp_add]
  congr 1
  ring

theorem KK_double (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    KK (L := L) D hK hP lam (add_pos ht ht) = aK D hK hP lam ht * xK D hK ht := by
  ext ⟨U, V⟩
  simp only [Ker.ev_mul, ev_KK, aK, ev_mk, ev_xK, wf_add]
  have := congrArg (fun k : Ker (μL L G) => k.ev (U, V)) (xK_mul (L := L) D hK ht ht)
  simp only [Ker.ev_mul, ev_xK] at this
  rw [← this, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  ring

theorem xK_aK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    xK (L := L) D hK ht * aK D hK hP lam ht
      = mmK D hK hP lam ht * star (mmK D hK hP lam ht) := by
  ext ⟨U, V⟩
  simp only [Ker.ev_mul, Ker.ev_star, ev_xK, aK, mmK, ev_mk]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  beta_reduce
  rw [xf_symm D hK t W V]
  ring

theorem Zm_two_pow_succ_le (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
    (lam T : ℝ) (hT : 0 < T) (N : ℕ) :
    Zm D lam T L (2 ^ (N + 1)) ≤ Zm D lam T L (2 ^ N) := by
  have h2 : (0 : ℝ) < ((2 ^ (N + 1) : ℕ) : ℝ) := by positivity
  set t : ℝ := T / ((2 ^ (N + 1) : ℕ) : ℝ) with ht_def
  have ht : 0 < t := by positivity
  have hsum : t + t = T / ((2 ^ N : ℕ) : ℝ) := by
    rw [ht_def]; push_cast; rw [pow_succ]; field_simp; ring
  have hA := Zm_two_pow (L := L) D hK hP hC lam T hT (N + 1) ht ht_def
  have hB := Zm_two_pow (L := L) D hK hP hC lam T hT N (add_pos ht ht) hsum
  rw [hA, hB, KK_double D hK hP lam ht, ← star_mmK D hK hP lam ht]
  have hτ := Ker.isTrace (μ := μL L G)
  rw [hτ.sqit_cyc, xK_aK D hK hP lam ht, hτ.sqit_star]
  exact (le_abs_self _).trans (hτ.golden N _)

/-! ## The limit -/

theorem Zm_nonneg (D : Gauge G) (hK : KernelFacts D) (lam T : ℝ) (hT : 0 < T) (m : ℕ) [NeZero m] :
    0 ≤ Zm D lam T L m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have ht : 0 < T / (m : ℝ) := by positivity
  unfold Zm
  refine integral_nonneg fun h => integral_nonneg fun U => ?_
  refine mul_nonneg (Finset.prod_nonneg fun s _ => Finset.prod_nonneg fun e _ => (hK.pos _ ht _).le) ?_
  exact Finset.prod_nonneg fun s _ => (Real.exp_pos _).le

theorem zLimit (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) : ZLimit D := by
  intro lam T L _ hT
  have hanti : Antitone (fun n : ℕ => Zm D lam T L (2 ^ n)) :=
    antitone_nat_of_succ_le fun n => Zm_two_pow_succ_le D hK hP hC lam T hT n
  have hbdd : BddBelow (Set.range fun n : ℕ => Zm D lam T L (2 ^ n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Zm_nonneg D hK lam T hT _⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hz : Zfun D lam L T = ⨅ n : ℕ, Zm D lam T L (2 ^ n) := by
    have hL : L ≠ 0 := NeZero.ne L
    unfold Zfun
    simp only [hL, ↓reduceDIte]
    exact hlim.limUnder_eq
  rw [hz]
  exact hlim

/-! ## `λ = 0` -/

theorem wf_zero (D : Gauge G) (t : ℝ) (U : Link L → G) : wf D 0 t U = 1 := by
  simp [wf]

theorem ev_pw_KK_zero (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) {t : ℝ} (ht : 0 < t) (j : ℕ)
    (p : (Link L → G) × (Link L → G)) :
    (pw (KK (L := L) D hK hP 0 ht) j).ev p = xf D (((j : ℝ) + 1) * t) p.1 p.2 := by
  induction j generalizing p with
  | zero => simp [pw, ev_KK, wf_zero]
  | succ j ih =>
    obtain ⟨U, V⟩ := p
    show (KK (L := L) D hK hP 0 ht * pw (KK D hK hP 0 ht) j : Ker (μL L G)).ev (U, V) = _
    rw [Ker.ev_mul]
    simp only [ev_KK, wf_zero, one_mul]
    have hj : 0 < ((j : ℝ) + 1) * t := by positivity
    have := congrArg (fun k : Ker (μL L G) => k.ev (U, V)) (xK_mul (L := L) D hK ht hj)
    simp only [Ker.ev_mul, ev_xK] at this
    have e : t + ((j : ℝ) + 1) * t = (((j + 1 : ℕ) : ℝ) + 1) * t := by push_cast; ring
    rw [e] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    simp only []
    rw [ih (W, V)]

theorem Zm_zero (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (T : ℝ)
    (hT : 0 < T) (m : ℕ) [NeZero m] : Zm D 0 T L m = ∫ U, xf D T U U ∂(μL L G) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have key := Zm_eq_tr_of (L := L) D hK hP hC 0 T hT m (m - 1) (by omega)
  rw [key, Ker.tr_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  beta_reduce
  rw [ev_pw_KK_zero]
  have : (((m - 1 : ℕ) : ℝ) + 1) * (T / (m : ℝ)) = T := by
    have : ((m - 1 : ℕ) : ℝ) + 1 = m := by
      rw [Nat.cast_sub hm]; push_cast; ring
    rw [this]; field_simp
  rw [this]

theorem zmLambdaZero (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) :
    ZmLambdaZero D := by
  intro T L _ n hT
  rw [Zm_zero D hK hP hC T hT, Zm_zero D hK hP hC T hT]

/-! ## Bounds -/

theorem sum_f_nonneg (D : Gauge G) (hP : PlaqFacts D) (U : Link L → G) :
    0 ≤ ∑ x : Sites L, D.f (plaq U x) := Finset.sum_nonneg fun _ _ => hP.nonneg _

theorem sum_f_le (D : Gauge G) (hP : PlaqFacts D) (U : Link L → G) :
    ∑ x : Sites L, D.f (plaq U x) ≤ 4 * (L : ℝ) ^ 2 := by
  calc ∑ x : Sites L, D.f (plaq U x) ≤ ∑ _x : Sites L, (4 : ℝ) := Finset.sum_le_sum fun _ _ => hP.le_four _
    _ = 4 * (L : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
      simp; ring

theorem wf_le_one (D : Gauge G) (hP : PlaqFacts D) {lam t : ℝ} (hl : 0 ≤ lam) (ht : 0 < t)
    (U : Link L → G) : wf D lam t U ≤ 1 := by
  unfold wf
  rw [Real.exp_le_one_iff]
  have := sum_f_nonneg D hP U
  nlinarith [mul_nonneg ht.le hl]

theorem le_wf (D : Gauge G) (hP : PlaqFacts D) {lam t : ℝ} (hl : 0 ≤ lam) (ht : 0 < t)
    (U : Link L → G) : Real.exp (-4 * t * lam * (L : ℝ) ^ 2) ≤ wf D lam t U := by
  unfold wf
  apply Real.exp_le_exp.2
  have h1 := sum_f_le D hP U
  have h2 := mul_nonneg ht.le hl
  nlinarith

theorem wf_pos (D : Gauge G) (lam t : ℝ) (U : Link L → G) : 0 < wf D lam t U := Real.exp_pos _

theorem xf_nonneg (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) (U V : Link L → G) :
    0 ≤ xf D t U V :=
  integral_nonneg fun _ => (qf_pos D hK ht _ _).le

/-- Monotonicity of the chain integral in the kernels (all nonnegative). -/
theorem Ichain_mono (k k0 b b0 : Ker (μL L G)) (n : ℕ)
    (hk0 : ∀ p, 0 ≤ k.ev p) (hkk : ∀ p, k.ev p ≤ k0.ev p)
    (hb0 : ∀ p, 0 ≤ b.ev p) (hbb : ∀ p, b.ev p ≤ b0.ev p) :
    Ker.Ichain k b n ≤ Ker.Ichain k0 b0 n := by
  unfold Ker.Ichain
  have hc : ∀ (k b : Ker (μL L G)), Continuous (fun w : Fin (n + 1) → Link L → G =>
      (∏ i : Fin n, k.ev (w i.castSucc, w i.succ)) * b.ev (w (Fin.last n), w 0)) := by
    intro k b
    refine (continuous_finsetProd _ fun i _ => k.continuous_ev.comp ?_).mul (b.continuous_ev.comp ?_)
    · exact ((continuous_apply _).prodMk (continuous_apply _))
    · exact ((continuous_apply _).prodMk (continuous_apply _))
  refine integral_mono ((hc k b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hc k0 b0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun w => ?_
  refine mul_le_mul (Finset.prod_le_prod₀ (fun i _ => hk0 _) fun i _ => hkk _) (hbb _) (hb0 _)
    (Finset.prod_nonneg fun i _ => (hk0 _).trans (hkk _))

theorem Ichain_scale (k k0 b b0 : Ker (μL L G)) (n : ℕ) (c : ℝ) (hc0 : 0 ≤ c)
    (hk0 : ∀ p, 0 ≤ k0.ev p) (hkk : ∀ p, c * k0.ev p ≤ k.ev p)
    (hb0 : ∀ p, 0 ≤ b0.ev p) (hbb : ∀ p, c * b0.ev p ≤ b.ev p) :
    c ^ (n + 1) * Ker.Ichain k0 b0 n ≤ Ker.Ichain k b n := by
  unfold Ker.Ichain
  have hc : ∀ (k b : Ker (μL L G)), Continuous (fun w : Fin (n + 1) → Link L → G =>
      (∏ i : Fin n, k.ev (w i.castSucc, w i.succ)) * b.ev (w (Fin.last n), w 0)) := by
    intro k b
    refine (continuous_finsetProd _ fun i _ => k.continuous_ev.comp ?_).mul (b.continuous_ev.comp ?_)
    · exact ((continuous_apply _).prodMk (continuous_apply _))
    · exact ((continuous_apply _).prodMk (continuous_apply _))
  rw [← integral_const_mul]
  refine integral_mono ((continuous_const.mul (hc k0 b0)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hc k b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun w => ?_
  have h1 : c ^ n * ∏ i : Fin n, k0.ev (w i.castSucc, w i.succ)
      ≤ ∏ i : Fin n, k.ev (w i.castSucc, w i.succ) := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i : Fin n => c * k0.ev (w i.castSucc, w i.succ))
      (g := fun i : Fin n => k.ev (w i.castSucc, w i.succ)) (fun i _ => mul_nonneg hc0 (hk0 _)) (fun i _ => hkk _)
    simpa [Finset.prod_mul_distrib] using this
  have h2 := hbb (w (Fin.last n), w 0)
  calc c ^ (n + 1) * ((∏ i : Fin n, k0.ev (w i.castSucc, w i.succ)) * b0.ev (w (Fin.last n), w 0))
      = (c ^ n * ∏ i : Fin n, k0.ev (w i.castSucc, w i.succ)) * (c * b0.ev (w (Fin.last n), w 0)) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (mul_nonneg hc0 (hb0 _))
        (Finset.prod_nonneg fun i _ => (mul_nonneg hc0 (hk0 _)).trans (hkk _))

theorem Zm_eq_Ichain_of (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam T : ℝ)
    (hT : 0 < T) (m n : ℕ) [NeZero m] (hm : m = n + 1) :
    Zm D lam T L m =
      Ker.Ichain (kK (L := L) D hK hP lam (show 0 < T / (m : ℝ) by
        have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
        positivity))
        (KK D hK hP lam (show 0 < T / (m : ℝ) by
        have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
        positivity)) n := by
  subst hm
  exact Zm_succ_eq_Ichain D hK hP lam T hT n

theorem Zm_lam_bounds (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) {lam : ℝ} (hl : 0 ≤ lam)
    (T : ℝ) (hT : 0 < T) (m : ℕ) [NeZero m] :
    Real.exp (-4 * lam * T * (L : ℝ) ^ 2) * Zm D 0 T L m ≤ Zm D lam T L m ∧
      Zm D lam T L m ≤ Zm D 0 T L m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : 0 < T / (m : ℝ) := by positivity
  rw [Zm_eq_Ichain_of (L := L) D hK hP lam T hT m (m - 1) (by omega),
    Zm_eq_Ichain_of (L := L) D hK hP 0 T hT m (m - 1) (by omega)]
  set t : ℝ := T / (m : ℝ) with ht_def
  have hq0 : ∀ p : (Link L → G) × (Link L → G), 0 ≤ qf D t p.1 p.2 := fun p => (qf_pos D hK ht _ _).le
  have hx0 : ∀ p : (Link L → G) × (Link L → G), 0 ≤ xf D t p.1 p.2 := fun p => xf_nonneg D hK ht _ _
  constructor
  · have := Ichain_scale (kK (L := L) D hK hP lam ht) (kK D hK hP 0 ht) (KK D hK hP lam ht) (KK D hK hP 0 ht)
      (m - 1) (Real.exp (-4 * t * lam * (L : ℝ) ^ 2)) (Real.exp_pos _).le
      (fun p => by rw [ev_kK, wf_zero, one_mul]; exact hq0 p)
      (fun p => by
        rw [ev_kK, ev_kK, wf_zero, one_mul]
        exact mul_le_mul_of_nonneg_right (le_wf D hP hl ht p.1) (hq0 p))
      (fun p => by rw [ev_KK, wf_zero, one_mul]; exact hx0 p)
      (fun p => by
        rw [ev_KK, ev_KK, wf_zero, one_mul]
        exact mul_le_mul_of_nonneg_right (le_wf D hP hl ht p.1) (hx0 p))
    have hexp : Real.exp (-4 * t * lam * (L : ℝ) ^ 2) ^ (m - 1 + 1)
        = Real.exp (-4 * lam * T * (L : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have : ((m - 1 + 1 : ℕ) : ℝ) = m := by rw [Nat.sub_add_cancel hm]
      rw [this, ht_def]; field_simp
    rw [hexp] at this
    exact this
  · exact Ichain_mono _ _ _ _ (m - 1)
      (fun p => by rw [ev_kK]; exact mul_nonneg (wf_pos D lam t _).le (hq0 p))
      (fun p => by
        rw [ev_kK, ev_kK, wf_zero, one_mul]
        exact mul_le_of_le_one_left (hq0 p) (wf_le_one D hP hl ht p.1))
      (fun p => by rw [ev_KK]; exact mul_nonneg (wf_pos D lam t _).le (hx0 p))
      (fun p => by
        rw [ev_KK, ev_KK, wf_zero, one_mul]
        exact mul_le_of_le_one_left (hx0 p) (wf_le_one D hP hl ht p.1))

theorem card_link : Fintype.card (Link L) = 2 * L ^ 2 := by
  simp [Fintype.card_prod, ZMod.card]; ring

theorem xf_diag_bounds (D : Gauge G) (hK : KernelFacts D) {t m0 M0 : ℝ} (ht : 0 < t) (hm0 : 0 ≤ m0)
    (hm : ∀ g, m0 ≤ D.p t g) (hM : ∀ g, D.p t g ≤ M0) :
    m0 ^ (2 * L ^ 2) ≤ ∫ U, xf D t U U ∂(μL L G) ∧ ∫ U, xf D t U U ∂(μL L G) ≤ M0 ^ (2 * L ^ 2) := by
  have hq : ∀ (U : Link L → G) (h : Sites L → G), m0 ^ (2 * L ^ 2) ≤ qf D t U (gact h U) ∧ qf D t U (gact h U) ≤ M0 ^ (2 * L ^ 2) := by
    intro U h
    unfold qf
    constructor
    · have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Link L => m0)
        (g := fun e : Link L => D.p t ((U e)⁻¹ * gact h U e)) (fun _ _ => hm0) (fun e _ => hm _)
      rwa [Finset.prod_const, Finset.card_univ, card_link] at this
    · have := Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Link L => M0)
        (f := fun e : Link L => D.p t ((U e)⁻¹ * gact h U e)) (fun e _ => (hK.pos t ht _).le)
        (fun e _ => hM _)
      rwa [Finset.prod_const, Finset.card_univ, card_link] at this
  have hcx : Continuous (fun U : Link L → G => xf D t U U) :=
    (cont_xf (L := L) D hK ht).comp (continuous_id.prodMk continuous_id)
  have hcq : ∀ U : Link L → G, Continuous (fun h : Sites L → G => qf D t U (gact h U)) := fun U =>
    (cont_qf (L := L) D hK ht).comp (continuous_const.prodMk (continuous_gact_pair.comp
      (continuous_id.prodMk continuous_const)))
  have hint : ∀ U : Link L → G, m0 ^ (2 * L ^ 2) ≤ xf D t U U ∧ xf D t U U ≤ M0 ^ (2 * L ^ 2) := by
    intro U
    unfold xf
    constructor
    · calc m0 ^ (2 * L ^ 2) = ∫ h, m0 ^ (2 * L ^ 2) ∂(νL L G) := by simp
        _ ≤ _ := integral_mono (integrable_const _)
            ((hcq U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun h => (hq U h).1
    · calc _ ≤ ∫ h, M0 ^ (2 * L ^ 2) ∂(νL L G) :=
            integral_mono ((hcq U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun h => (hq U h).2
        _ = M0 ^ (2 * L ^ 2) := by simp
  constructor
  · calc m0 ^ (2 * L ^ 2) = ∫ U, m0 ^ (2 * L ^ 2) ∂(μL L G) := by simp
      _ ≤ _ := integral_mono (integrable_const _)
          (hcx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun U => (hint U).1
  · calc _ ≤ ∫ U, M0 ^ (2 * L ^ 2) ∂(μL L G) :=
          integral_mono (hcx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) fun U => (hint U).2
      _ = M0 ^ (2 * L ^ 2) := by simp

theorem zBounds (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) :
    ZBounds (Zfun D) := by
  intro L hL T₁ T₂ hT₁ hT₁₂
  have : NeZero L := ⟨by omega⟩
  have hKc : IsCompact (Set.Icc T₁ T₂ ×ˢ (Set.univ : Set G)) := isCompact_Icc.prod isCompact_univ
  have hne : (Set.Icc T₁ T₂ ×ˢ (Set.univ : Set G)).Nonempty :=
    ⟨(T₁, 1), ⟨le_rfl, hT₁₂⟩, mem_univ _⟩
  have hcont : ContinuousOn (fun q : ℝ × G => D.p q.1 q.2) (Set.Icc T₁ T₂ ×ˢ (Set.univ : Set G)) :=
    hK.cont.mono (fun q hq => ⟨lt_of_lt_of_le hT₁ hq.1.1, mem_univ _⟩)
  obtain ⟨xm, hxm, hmin⟩ := hKc.exists_isMinOn hne hcont
  obtain ⟨xM, hxM, hmax⟩ := hKc.exists_isMaxOn hne hcont
  have hpos : ∀ q ∈ Set.Icc T₁ T₂ ×ˢ (Set.univ : Set G), 0 < D.p q.1 q.2 := fun q hq =>
    hK.pos q.1 (lt_of_lt_of_le hT₁ hq.1.1) q.2
  refine ⟨D.p xm.1 xm.2, D.p xM.1 xM.2, hpos xm hxm, hpos xM hxM, fun lam hlam T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le hT₁ hT.1
  have hm : ∀ g, D.p xm.1 xm.2 ≤ D.p T g := fun g => hmin (show (T, g) ∈ _ from ⟨hT, mem_univ _⟩)
  have hM : ∀ g, D.p T g ≤ D.p xM.1 xM.2 := fun g => hmax (show (T, g) ∈ _ from ⟨hT, mem_univ _⟩)
  have hb := xf_diag_bounds (L := L) D hK hT0 (hpos xm hxm).le hm hM
  have hlim := zLimit D hK hP hC lam T L hT0
  constructor
  · refine ge_of_tendsto' hlim fun n => ?_
    have h1 := (Zm_lam_bounds (L := L) D hK hP hlam T hT0 (2 ^ n)).1
    rw [Zm_zero D hK hP hC T hT0] at h1
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_left hb.1 (Real.exp_pos _).le
  · refine le_of_tendsto' hlim fun n => ?_
    have h1 := (Zm_lam_bounds (L := L) D hK hP hlam T hT0 (2 ^ n)).2
    rw [Zm_zero D hK hP hC T hT0] at h1
    exact h1.trans hb.2

/-! ## Conjugation invariance of the plaquette potential for the two groups -/

theorem U1_plaqConj : PlaqConj U1 := by
  intro g h
  have : h * g * h⁻¹ = g := by rw [mul_comm h g, mul_assoc, mul_inv_cancel, mul_one]
  rw [this]

theorem S3_val_mul (a b : S3) : S3.val (a * b) = S3.val a * S3.val b := rfl

theorem S3_val_inv (a : S3) : S3.val a⁻¹ = (S3.val a)⁻¹ := rfl

theorem S3_val_ne_zero (a : S3) : S3.val a ≠ 0 := by
  intro h
  have := S3.norm_val a
  rw [h] at this
  simp at this

theorem SU2_plaqConj : PlaqConj SU2 := by
  intro g h
  have ha : ∀ a b : Quaternion ℝ, (a * b).re = (b * a).re := fun a b => by
    rw [Quaternion.re_mul, Quaternion.re_mul]; ring
  show 2 - 2 * (S3.val (h * g * h⁻¹)).re = 2 - 2 * (S3.val g).re
  rw [S3_val_mul, S3_val_mul, S3_val_inv, ha, ← mul_assoc, inv_mul_cancel₀ (S3_val_ne_zero h), one_mul]

/-- The generic results: given the heat-kernel facts and the plaquette facts, `Z` exists, is bounded as
required, and `λ = 0` is independent of `n`. -/
theorem zGeneric (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) :
    ZLimit D ∧ ZBounds (Zfun D) ∧ ZmLambdaZero D :=
  ⟨zLimit D hK hP hC, zBounds D hK hP hC, zmLambdaZero D hK hP hC⟩

/-- For SU(2): `ZLimit`, `ZBounds` and `ZmLambdaZero` follow from `KernelFacts SU2`. -/
theorem zGeneric_SU2 (hK : KernelFacts SU2) :
    ZLimit SU2 ∧ ZBounds (Zfun SU2) ∧ ZmLambdaZero SU2 :=
  zGeneric SU2 hK SU2_plaq SU2_plaqConj

/-- The final theorem for SU(2): from `KernelFacts SU2` and `PartH'`. -/
theorem TheoremUV_SU2' (hK : KernelFacts SU2) (hH : PartH' (Zfun SU2)) : TheoremUV (Zfun SU2) :=
  TheoremUV_SU2 (zGeneric_SU2 hK).2.1 hH

end
end UVLean

#print axioms UVLean.zLimit
#print axioms UVLean.zBounds
#print axioms UVLean.zmLambdaZero
#print axioms UVLean.zGeneric
#print axioms UVLean.U1_plaqConj
#print axioms UVLean.SU2_plaqConj
#print axioms UVLean.TheoremUV_SU2'
