/- pointwise slab estimates (items 1–4). -/
import LongTable.DoublingB
import LongTable.Slab
import LongTable.Cyc
import LongTable.SLemma

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

/-- Free slab weight `q_τ(U,Y) q_τ(Y, h V)`. -/
noncomputable def q0 (D : Gauge G) (τ : ℝ) (p : SlabIn L G × (Link L → G)) : ℝ :=
  qf D τ p.1.1 p.1.2.1 * qf D τ p.1.2.1 (gact p.1.2.2 p.2)

theorem q0_nonneg (D : Gauge G) (hK : KernelFacts D) {τ : ℝ} (hτ : 0 < τ) (p : SlabIn L G × (Link L → G)) :
    0 ≤ q0 D τ p :=
  mul_nonneg ((qf_pos D hK hτ _ _).le) ((qf_pos D hK hτ _ _).le)

/-- The exponent `x = λ t (S(U) − S(Y))`. -/
noncomputable def fx (D : Gauge G) (lam t : ℝ) (p : SlabIn L G × (Link L → G)) : ℝ :=
  lam * t * (Sact D p.1.1 - Sact D p.1.2.1)

variable (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ)
include hK in

theorem slabA_eq {t : ℝ} (ht : 0 < t) (p : SlabIn L G × (Link L → G)) :
    slabA D hK hP lam ht p = wf D lam (t + t) p.1.1 * q0 D t p := by
  obtain ⟨⟨U, Y, h⟩, V⟩ := p
  show slabR D hK ht _ _ _ _ ((U, (Y, h)), V) = _
  rw [slabR_apply]; unfold q0; simp only []; ring

theorem slabB_eq {t : ℝ} (ht : 0 < t) (p : SlabIn L G × (Link L → G)) :
    slabB D hK hP lam ht p = wf D lam t p.1.1 * wf D lam t p.1.2.1 * q0 D t p := by
  obtain ⟨⟨U, Y, h⟩, V⟩ := p
  show slabR D hK ht _ _ _ _ ((U, (Y, h)), V) = _
  rw [slabR_apply]; unfold q0; simp only []; ring

/-- Item 1: `R_B = R_A e^x`. -/
theorem slabB_eq_A {t : ℝ} (ht : 0 < t) (p : SlabIn L G × (Link L → G)) :
    slabB D hK hP lam ht p = slabA D hK hP lam ht p * Real.exp (fx D lam t p) := by
  rw [slabB_eq, slabA_eq]
  unfold wf fx Sact
  have : Real.exp (-t * lam * ∑ x : Sites L, D.f (plaq p.1.1 x)) * Real.exp (-t * lam * ∑ x : Sites L, D.f (plaq p.1.2.1 x))
      = Real.exp (-(t + t) * lam * ∑ x : Sites L, D.f (plaq p.1.1 x)) *
        Real.exp (lam * t * (∑ x : Sites L, D.f (plaq p.1.1 x) - ∑ x : Sites L, D.f (plaq p.1.2.1 x))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ = (Real.exp (-t * lam * ∑ x : Sites L, D.f (plaq p.1.1 x)) * Real.exp (-t * lam * ∑ x : Sites L, D.f (plaq p.1.2.1 x))) * q0 D t p := rfl
    _ = _ := by rw [this]; ring

/-- Item 2: `|x| ≤ 4 λ t Σ_e d(U_e⁻¹ Y_e)`. -/
theorem abs_fx_le (sd : SliceData D) (gd : GaussData D sd) {t : ℝ} (hl : 0 ≤ lam) (ht : 0 < t)
    (p : SlabIn L G × (Link L → G)) : |fx D lam t p| ≤ 4 * lam * t * dl gd p := by
  unfold fx dl
  rw [abs_mul, abs_of_nonneg (mul_nonneg hl ht.le)]
  have := Sact_lip D sd gd.d gd.dd_le p.1.1 p.1.2.1
  calc lam * t * |Sact D p.1.1 - Sact D p.1.2.1| ≤ lam * t * (4 * ∑ e : Link L, gd.d ((p.1.1 e)⁻¹ * p.1.2.1 e)) :=
        mul_le_mul_of_nonneg_left this (mul_nonneg hl ht.le)
    _ = _ := by ring

/-- Item 3: numerator, per slab (`A`): `R_A e^{w} ≤ CG^{4L²} q0_{4t}`. -/
theorem slab_num (hK : KernelFacts D) (sd : SliceData D) (gd : GaussData D sd) {t : ℝ} (hl : 0 ≤ lam) (ht : 0 < t) (ht0 : t ≤ gd.t0)
    (p : SlabIn L G × (Link L → G)) (wU wY : (Link L → G) → ℝ) (h0U : 0 ≤ wU p.1.1) (h1U : wU p.1.1 ≤ 1)
    (h0Y : 0 ≤ wY p.1.2.1) (h1Y : wY p.1.2.1 ≤ 1) :
    wU p.1.1 * wY p.1.2.1 * q0 D t p * Real.exp (w2 gd t p) ≤ gd.CG ^ (4 * L ^ 2) * q0 D (4 * t) p := by
  obtain ⟨⟨U, Y, h⟩, V⟩ := p
  have e : Real.exp (w2 gd t (((U, Y, h)), V)) =
      Real.exp (∑ e : Link L, gd.d ((U e)⁻¹ * Y e) ^ 2 / (8 * t)) *
      Real.exp (∑ e : Link L, gd.d ((Y e)⁻¹ * gact h V e) ^ 2 / (8 * t)) := by
    rw [← Real.exp_add, ← Finset.sum_add_distrib]; rfl
  have g1 := qf_gauss D hK sd gd ht ht0 U Y
  have g2 := qf_gauss D hK sd gd ht ht0 Y (gact h V)
  have n1 : 0 ≤ qf D t U Y * Real.exp (∑ e : Link L, gd.d ((U e)⁻¹ * Y e) ^ 2 / (8 * t)) :=
    mul_nonneg ((qf_pos D hK ht _ _).le) (Real.exp_pos _).le
  have n2 : 0 ≤ qf D t Y (gact h V) * Real.exp (∑ e : Link L, gd.d ((Y e)⁻¹ * gact h V e) ^ 2 / (8 * t)) :=
    mul_nonneg ((qf_pos D hK ht _ _).le) (Real.exp_pos _).le
  have hw : wU U * wY Y ≤ 1 := by nlinarith [mul_nonneg h0U h0Y]
  have hw0 : 0 ≤ wU U * wY Y := mul_nonneg h0U h0Y
  have key : (qf D t U Y * Real.exp (∑ e : Link L, gd.d ((U e)⁻¹ * Y e) ^ 2 / (8 * t))) *
      (qf D t Y (gact h V) * Real.exp (∑ e : Link L, gd.d ((Y e)⁻¹ * gact h V e) ^ 2 / (8 * t)))
      ≤ (gd.CG ^ (2 * L ^ 2) * qf D (4 * t) U Y) * (gd.CG ^ (2 * L ^ 2) * qf D (4 * t) Y (gact h V)) :=
    mul_le_mul g1 g2 n2 (mul_nonneg (pow_nonneg (by linarith [gd.one_le]) _) ((qf_pos D hK (by linarith) _ _).le))
  have hq0 : 0 ≤ q0 D (4 * t) (((U, Y, h)), V) := q0_nonneg D hK (by linarith) _
  show wU U * wY Y * (qf D t U Y * qf D t Y (gact h V)) * Real.exp (w2 gd t ((U, Y, h), V)) ≤
    gd.CG ^ (4 * L ^ 2) * (qf D (4 * t) U Y * qf D (4 * t) Y (gact h V))
  rw [e]
  have e2 : gd.CG ^ (4 * L ^ 2) = gd.CG ^ (2 * L ^ 2) * gd.CG ^ (2 * L ^ 2) := by rw [← pow_add]; congr 1; ring
  calc wU U * wY Y * (qf D t U Y * qf D t Y (gact h V)) * (Real.exp _ * Real.exp _)
      = (wU U * wY Y) * ((qf D t U Y * Real.exp (∑ e : Link L, gd.d ((U e)⁻¹ * Y e) ^ 2 / (8 * t))) *
      (qf D t Y (gact h V) * Real.exp (∑ e : Link L, gd.d ((Y e)⁻¹ * gact h V e) ^ 2 / (8 * t)))) := by ring
    _ ≤ 1 * ((gd.CG ^ (2 * L ^ 2) * qf D (4 * t) U Y) * (gd.CG ^ (2 * L ^ 2) * qf D (4 * t) Y (gact h V))) :=
        mul_le_mul hw key (mul_nonneg n1 n2) zero_le_one
    _ = _ := by rw [e2]; ring

theorem cont_q0 (D : Gauge G) (hK : KernelFacts D) {τ : ℝ} (hτ : 0 < τ) : Continuous (q0 (L := L) D τ) := by
  have hq := cont_qf (L := L) D hK hτ
  have h1 : Continuous (fun p : SlabIn L G × (Link L → G) => qf D τ p.1.1 p.1.2.1) :=
    hq.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst)))
  have h2 : Continuous (fun p : SlabIn L G × (Link L → G) => qf D τ p.1.2.1 (gact p.1.2.2 p.2)) :=
    hq.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_gact_pair.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))
  exact h1.mul h2

/-- Items 4: denominator, per slab. -/
theorem slabA_ge (hP : PlaqFacts D) {lam t : ℝ} (hl : 0 ≤ lam) (ht : 0 < t) (hK : KernelFacts D) (p : SlabIn L G × (Link L → G)) :
    Real.exp (-4 * (t + t) * lam * (L : ℝ) ^ 2) * q0 D t p ≤ slabA D hK hP lam ht p := by
  rw [slabA_eq]
  exact mul_le_mul_of_nonneg_right (le_wf D hP hl (by linarith) _) (q0_nonneg D hK ht p)

theorem slabB_ge (hP : PlaqFacts D) {lam t : ℝ} (hl : 0 ≤ lam) (ht : 0 < t) (hK : KernelFacts D) (p : SlabIn L G × (Link L → G)) :
    Real.exp (-4 * (t + t) * lam * (L : ℝ) ^ 2) * q0 D t p ≤ slabB D hK hP lam ht p := by
  rw [slabB_eq]
  have h1 := le_wf D hP hl ht p.1.1
  have h2 := le_wf D hP hl ht p.1.2.1
  have e : Real.exp (-4 * (t + t) * lam * (L : ℝ) ^ 2) =
      Real.exp (-4 * t * lam * (L : ℝ) ^ 2) * Real.exp (-4 * t * lam * (L : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.exp_pos _).le (wf_pos _ _ _ _).le) (q0_nonneg D hK ht p)

theorem cprod_congr {A V : Type*} {f g : A × V → ℝ} (h : ∀ p, f p = g p) (π : A → V) (n : ℕ) (w : Fin (n + 1) → A) :
    cprod f π n w = cprod g π n w := by
  unfold cprod; exact Finset.prod_congr rfl fun s _ => h _

/-- `∫ ∏ q0_τ = Z_free(T')`, where `T' = (n+1)(τ+τ)`. -/
theorem int_cprod_q0 (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (n : ℕ) {τ T' : ℝ} (hτ : 0 < τ)
    (hT' : 0 < T') (h2 : τ + τ = T' / ((n + 1 : ℕ) : ℝ)) :
    ∫ w : Fin (n + 1) → SlabIn L G, cprod (q0 D τ) (fun a => a.1) n w ∂(Measure.pi fun _ => slabMeasure L G)
      = Zfree D T' L := by
  have := int_rhoA (L := L) D hK hP 0 hC n hT' hτ h2
  rw [Zm_zero (L := L) D hK hP hC T' hT' (n + 1)] at this
  show _ = ∫ U, xf D T' U U ∂(μL L G)
  rw [← this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  rw [rho_eq_cprod]
  refine cprod_congr (fun p => ?_) _ _ _
  rw [slabA_eq, wf_zero, one_mul]

instance borelSlab : BorelSpace (SlabIn L G) := inferInstance

/-- Integrability of a continuous function on the (compact) slab-chain space. -/
theorem integrable_cont_chain (n : ℕ) {F : (Fin (n + 1) → SlabIn L G) → ℝ} (hF : Continuous F) :
    Integrable F (Measure.pi fun _ : Fin (n + 1) => slabMeasure L G) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem csum_abs_le {A V : Type*} {f g : A × V → ℝ} (h : ∀ p, |f p| ≤ g p) (π : A → V) (n : ℕ) (w : Fin (n + 1) → A) :
    |csum f π n w| ≤ csum g π n w :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => h _)

/-- Item 6: `DD ≤ κ √W` (pointwise on chains). -/
theorem DD_le_sqrtW (sd : SliceData D) (gd : GaussData D sd) {lam t : ℝ} (hl : 0 ≤ lam) (ht : 0 < t) (n : ℕ)
    (w : Fin (n + 1) → SlabIn L G) :
    csum (fun p => 4 * lam * t * dl gd p) (fun a => a.1) n w ≤
      (4 * lam * t * Real.sqrt ((((n + 1) * (2 * L ^ 2) : ℕ) : ℝ) * (8 * t))) *
        Real.sqrt (csum (w2 gd t) (fun a => a.1) n w) := by
  set d : Fin (n + 1) × Link L → ℝ := fun q => gd.d (((w q.1).1 q.2)⁻¹ * (w q.1).2.1 q.2) with hd
  have e1 : csum (fun p => 4 * lam * t * dl gd p) (fun a => a.1) n w = 4 * lam * t * ∑ q : Fin (n + 1) × Link L, d q := by
    unfold csum dl
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have hW : (∑ q : Fin (n + 1) × Link L, d q ^ 2) ≤ 8 * t * csum (w2 gd t) (fun a => a.1) n w := by
    unfold csum w2
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have h8 : (0 : ℝ) < 8 * t := by linarith
    have : 8 * t * (gd.d (((w s).1 e)⁻¹ * (w s).2.1 e) ^ 2 / (8 * t) +
        gd.d (((w s).2.1 e)⁻¹ * gact (w s).2.2 (w (s + 1)).1 e) ^ 2 / (8 * t)) =
        gd.d (((w s).1 e)⁻¹ * (w s).2.1 e) ^ 2 + gd.d (((w s).2.1 e)⁻¹ * gact (w s).2.2 (w (s + 1)).1 e) ^ 2 := by
      field_simp
    simp only [hd]
    rw [this]
    nlinarith [sq_nonneg (gd.d (((w s).2.1 e)⁻¹ * gact (w s).2.2 (w (s + 1)).1 e))]
  rw [e1]
  have := SL.sum_le_sqrt (Finset.univ : Finset (Fin (n + 1) × Link L)) d (c := 4 * lam * t) (by positivity) ht hW
  have hc : ((Finset.univ : Finset (Fin (n + 1) × Link L)).card : ℝ) = (((n + 1) * (2 * L ^ 2) : ℕ) : ℝ) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_link]
  rw [hc] at this
  exact this

/-- Item 3, chain level: numerator. -/
theorem num_chain (hK : KernelFacts D) (hP : PlaqFacts D) (sd : SliceData D) (gd : GaussData D sd) {lam t : ℝ}
    (hl : 0 ≤ lam) (ht : 0 < t) (ht0 : t ≤ gd.t0) (n : ℕ) (w : Fin (n + 1) → SlabIn L G) :
    cprod (slabA D hK hP lam ht) (fun a => a.1) n w * Real.exp (csum (w2 gd t) (fun a => a.1) n w) ≤
      (gd.CG ^ (4 * L ^ 2)) ^ (n + 1) * cprod (q0 D (4 * t)) (fun a => a.1) n w ∧
    cprod (slabB D hK hP lam ht) (fun a => a.1) n w * Real.exp (csum (w2 gd t) (fun a => a.1) n w) ≤
      (gd.CG ^ (4 * L ^ 2)) ^ (n + 1) * cprod (q0 D (4 * t)) (fun a => a.1) n w := by
  have hCG : 0 ≤ gd.CG ^ (4 * L ^ 2) := pow_nonneg (by linarith [gd.one_le]) _
  have hA0 : ∀ p : SlabIn L G × (Link L → G), 0 ≤ slabA D hK hP lam ht p := fun p => by
    rw [slabA_eq]; exact mul_nonneg (wf_pos D lam (t + t) _).le (q0_nonneg D hK ht p)
  have hB0 : ∀ p : SlabIn L G × (Link L → G), 0 ≤ slabB D hK hP lam ht p := fun p => by
    rw [slabB_eq]; exact mul_nonneg (mul_nonneg (wf_pos D lam t _).le (wf_pos D lam t _).le) (q0_nonneg D hK ht p)
  have e : ∀ f : SlabIn L G × (Link L → G) → ℝ,
      cprod f (fun a => a.1) n w * Real.exp (csum (w2 gd t) (fun a => a.1) n w) =
        cprod (fun p => f p * Real.exp (w2 gd t p)) (fun a => a.1) n w := fun f => by
    rw [cprod_mul, cprod_exp]
  have hq4 : ∀ p : SlabIn L G × (Link L → G), 0 ≤ q0 D (4 * t) p := fun p => q0_nonneg D hK (by linarith) p
  constructor
  · rw [e]
    refine (cprod_le (fun p => mul_nonneg (hA0 p) (Real.exp_pos _).le) (g := fun p => gd.CG ^ (4 * L ^ 2) * q0 D (4 * t) p)
      (fun p => ?_) _ n w).trans ?_
    · have := slab_num D hK sd gd (lam := lam) hl ht ht0 p (wf D lam (t + t)) (fun _ => 1)
        (wf_pos D lam (t + t) _).le (wf_le_one D hP hl (by linarith) _) zero_le_one le_rfl
      calc _ = wf D lam (t + t) p.1.1 * 1 * q0 D t p * Real.exp (w2 gd t p) := by rw [slabA_eq]; ring
        _ ≤ _ := this
    · rw [cprod_const_mul]
  · rw [e]
    refine (cprod_le (fun p => mul_nonneg (hB0 p) (Real.exp_pos _).le) (g := fun p => gd.CG ^ (4 * L ^ 2) * q0 D (4 * t) p)
      (fun p => ?_) _ n w).trans ?_
    · have := slab_num D hK sd gd (lam := lam) hl ht ht0 p (wf D lam t) (wf D lam t)
        (wf_pos D lam t _).le (wf_le_one D hP hl ht _) (wf_pos D lam t _).le (wf_le_one D hP hl ht _)
      calc _ = wf D lam t p.1.1 * wf D lam t p.1.2.1 * q0 D t p * Real.exp (w2 gd t p) := by rw [slabB_eq]
        _ ≤ _ := this
    · rw [cprod_const_mul]

/-- Item 4, chain level: denominator. -/
theorem den_chain (hK : KernelFacts D) (hP : PlaqFacts D) {lam t : ℝ} (hl : 0 ≤ lam) (ht : 0 < t) (n : ℕ)
    (w : Fin (n + 1) → SlabIn L G) :
    (Real.exp (-4 * (t + t) * lam * (L : ℝ) ^ 2)) ^ (n + 1) * cprod (q0 D t) (fun a => a.1) n w ≤
      cprod (slabA D hK hP lam ht) (fun a => a.1) n w ∧
    (Real.exp (-4 * (t + t) * lam * (L : ℝ) ^ 2)) ^ (n + 1) * cprod (q0 D t) (fun a => a.1) n w ≤
      cprod (slabB D hK hP lam ht) (fun a => a.1) n w := by
  constructor
  · rw [← cprod_const_mul]
    exact cprod_le (fun p => mul_nonneg (Real.exp_pos _).le (q0_nonneg D hK ht p)) (fun p => slabA_ge D hP hl ht hK p) _ n w
  · rw [← cprod_const_mul]
    exact cprod_le (fun p => mul_nonneg (Real.exp_pos _).le (q0_nonneg D hK ht p)) (fun p => slabB_ge D hP hl ht hK p) _ n w

theorem slabA_nonneg (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ p : SlabIn L G × (Link L → G), 0 ≤ slabA D hK hP lam ht p := fun p => by
  rw [slabA_eq]; exact mul_nonneg (wf_pos D lam (t + t) _).le (q0_nonneg D hK ht p)

theorem slabB_nonneg (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ p : SlabIn L G × (Link L → G), 0 ≤ slabB D hK hP lam ht p := fun p => by
  rw [slabB_eq]; exact mul_nonneg (mul_nonneg (wf_pos D lam t _).le (wf_pos D lam t _).le) (q0_nonneg D hK ht p)

theorem csum_nonneg_w2 (D : Gauge G) {sd : SliceData D} (gd : GaussData D sd) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (w : Fin (n + 1) → SlabIn L G) : 0 ≤ csum (w2 gd t) (fun a => a.1) n w := by
  unfold csum w2
  refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun e _ => ?_
  have : 0 < 8 * t := by linarith
  positivity

/-- **The doubling bound with explicit constants**. -/
theorem doubling_core (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (sd : SliceData D)
    (gd : GaussData D sd) {T lam : ℝ} (hT : 0 < T) (hl : 0 ≤ lam) (n : ℕ)
    (hmt : T / 2 ≤ gd.t0 * ((n : ℝ) + 1)) {a b : ℝ} (ha : 0 < a) (haT : ∀ g, a ≤ D.p T g)
    (hb : ∀ g, D.p (4 * T) g ≤ b) :
    |Real.log (Zm D lam T L (2 * n + 1 + 1)) - Real.log (Zm D lam T L (n + 1))| ≤
      (4 * lam * (T / (2 * ((n : ℝ) + 1)))) *
        Real.sqrt ((((n + 1) * (2 * L ^ 2) : ℕ) : ℝ) * (8 * (T / (2 * ((n : ℝ) + 1))))) *
      Real.sqrt ((L : ℝ) ^ 2 * (4 * ((n : ℝ) + 1) * Real.log gd.CG + 4 * (lam * T) + 2 * (Real.log b - Real.log a))) := by
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set t : ℝ := T / (2 * ((n : ℝ) + 1)) with ht_def
  have ht : 0 < t := by positivity
  have ht0 : t ≤ gd.t0 := by
    rw [ht_def, div_le_iff₀ (by positivity)]; nlinarith [hmt]
  have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hcast2 : (((2 * n + 1 + 1 : ℕ)) : ℝ) = 2 * ((n : ℝ) + 1) := by push_cast; ring
  have h2tA : t + t = T / (((n + 1 : ℕ)) : ℝ) := by rw [hcast, ht_def]; field_simp; ring
  have h2tB : t = T / (((2 * n + 1 + 1 : ℕ)) : ℝ) := by rw [hcast2]
  have hCG1 : 1 ≤ gd.CG := gd.one_le
  have hCGpos : 0 < gd.CG := by linarith
  -- free integrals
  obtain ⟨⟨a4, ha4, ha4g⟩, -⟩ := exists_pmin_pmax D hK (show 0 < 4 * T by linarith)
  obtain ⟨-, ⟨bT, hbT, hbTg⟩⟩ := exists_pmin_pmax D hK hT
  have hb0 : 0 < b := lt_of_lt_of_le (hK.pos _ (by linarith) 1) (hb 1)
  have hZf4 : Zfree D (4 * T) L ≤ b ^ (2 * L ^ 2) := (Zfree_bounds D hK (show 0 < 4 * T by linarith) ha4.le ha4g hb).2
  have hZf1 : a ^ (2 * L ^ 2) ≤ Zfree D T L := (Zfree_bounds D hK hT ha.le haT hbTg).1
  set P : Measure (Fin (n + 1) → SlabIn L G) := Measure.pi fun _ => slabMeasure L G with hP_def
  have hq4t : 0 < 4 * t := by linarith
  have h4 : 4 * t + 4 * t = (4 * T) / (((n + 1 : ℕ)) : ℝ) := by rw [hcast, ht_def]; field_simp; ring
  have I4 : ∫ w, cprod (q0 D (4 * t)) (fun a => a.1) n w ∂P = Zfree D (4 * T) L :=
    int_cprod_q0 D hK hP hC n hq4t (by linarith) h4
  have I1 : ∫ w, cprod (q0 D t) (fun a => a.1) n w ∂P = Zfree D T L :=
    int_cprod_q0 D hK hP hC n ht hT h2tA
  -- continuity
  have cslA := (slabA (L := L) D hK hP lam ht).continuous
  have cslB := (slabB (L := L) D hK hP lam ht).continuous
  have cfst : Continuous (fun a : SlabIn L G => a.1) := continuous_fst
  have cρA : Continuous (fun w : Fin (n + 1) → SlabIn L G => cprod (slabA D hK hP lam ht) (fun a => a.1) n w) :=
    cont_cprod cslA cfst n
  have cρB : Continuous (fun w : Fin (n + 1) → SlabIn L G => cprod (slabB D hK hP lam ht) (fun a => a.1) n w) :=
    cont_cprod cslB cfst n
  have cfx : Continuous (fx (L := L) D lam t) := by
    unfold fx
    exact continuous_const.mul ((cont_Sact D hP).comp (continuous_fst.comp continuous_fst) |>.sub
      ((cont_Sact D hP).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))))
  have cX := cont_csum cfx cfst n
  have cdl' : Continuous (fun p : SlabIn L G × (Link L → G) => 4 * lam * t * dl gd p) := continuous_const.mul (cont_dl gd)
  have cDD := cont_csum cdl' cfst n
  have cW := cont_csum (cont_w2 gd t) cfst n
  have cq1 := cont_cprod (cont_q0 D hK ht) cfst n
  have cq4 := cont_cprod (cont_q0 D hK hq4t) cfst n
  have iC : ∀ {F : (Fin (n + 1) → SlabIn L G) → ℝ}, Continuous F → Integrable F P := fun hF =>
    integrable_cont_chain n hF
  have hZA : ∫ w, cprod (slabA D hK hP lam ht) (fun a => a.1) n w ∂P = Zm D lam T L (n + 1) := by
    rw [← int_rhoA D hK hP lam hC n hT ht h2tA]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => (rho_eq_cprod _ _ _ _).symm)
  have hZB : ∫ w, cprod (slabB D hK hP lam ht) (fun a => a.1) n w ∂P = Zm D lam T L (2 * n + 1 + 1) := by
    rw [← int_rhoB D hK hP lam hC n hT ht h2tB]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => (rho_eq_cprod _ _ _ _).symm)
  have hZApos : 0 < Zm D lam T L (n + 1) := Zm_pos D hK hP lam T hT (n + 1)
  have hZBpos : 0 < Zm D lam T L (2 * n + 1 + 1) := Zm_pos D hK hP lam T hT (2 * n + 1 + 1)
  set cc : ℝ := Real.exp (-4 * (t + t) * lam * (L : ℝ) ^ 2) with hcc
  set κ : ℝ := (4 * lam * t) * Real.sqrt ((((n + 1) * (2 * L ^ 2) : ℕ) : ℝ) * (8 * t)) with hκ
  set N : ℝ := (gd.CG ^ (4 * L ^ 2)) ^ (n + 1) * b ^ (2 * L ^ 2) with hN
  set Dn : ℝ := cc ^ (n + 1) * a ^ (2 * L ^ 2) with hDn
  have hDn0 : 0 < Dn := by rw [hDn]; positivity
  have hcCG : 0 ≤ (gd.CG ^ (4 * L ^ 2)) ^ (n + 1) := by positivity
  have hmain := SL.abs_doubling (μ := P)
    (ρA := fun w => cprod (slabA D hK hP lam ht) (fun a => a.1) n w)
    (ρB := fun w => cprod (slabB D hK hP lam ht) (fun a => a.1) n w)
    (X := csum (fx D lam t) (fun a => a.1) n)
    (DD := csum (fun p => 4 * lam * t * dl gd p) (fun a => a.1) n)
    (W := csum (w2 gd t) (fun a => a.1) n) (κ := κ) (N := N) (Dn := Dn)
    (fun w => cprod_nonneg (slabA_nonneg D hK hP lam ht) _ n w)
    (fun w => cprod_nonneg (slabB_nonneg D hK hP lam ht) _ n w)
    (fun w => by
      show cprod (slabB D hK hP lam ht) _ n w = cprod (slabA D hK hP lam ht) _ n w * Real.exp (csum (fx D lam t) _ n w)
      rw [← cprod_exp, ← cprod_mul]
      exact cprod_congr (slabB_eq_A D hK hP lam ht) _ n w)
    (fun w => csum_abs_le (fun p => abs_fx_le D lam sd gd hl ht p) _ n w)
    (iC cρA) (iC cρB) (iC (cρA.mul cDD)) (iC (cρB.mul cDD)) cX.aestronglyMeasurable
    (by rw [hZA]; exact hZApos) (by rw [hZB]; exact hZBpos)
    (fun w => csum_nonneg_w2 D gd ht n w) cW.aestronglyMeasurable (by positivity)
    (fun w => DD_le_sqrtW D sd gd hl ht n w)
    (iC (cρA.mul cW)) (iC (cρB.mul cW))
    (iC (cρA.mul (Real.continuous_exp.comp cW))) (iC (cρB.mul (Real.continuous_exp.comp cW)))
    (by
      calc _ ≤ ∫ w, (gd.CG ^ (4 * L ^ 2)) ^ (n + 1) * cprod (q0 D (4 * t)) (fun a => a.1) n w ∂P :=
            integral_mono (iC (cρA.mul (Real.continuous_exp.comp cW))) (iC (continuous_const.mul cq4))
              (fun w => (num_chain D hK hP sd gd hl ht ht0 n w).1)
        _ = _ := by rw [integral_const_mul, I4]
        _ ≤ N := mul_le_mul_of_nonneg_left hZf4 hcCG)
    (by
      calc _ ≤ ∫ w, (gd.CG ^ (4 * L ^ 2)) ^ (n + 1) * cprod (q0 D (4 * t)) (fun a => a.1) n w ∂P :=
            integral_mono (iC (cρB.mul (Real.continuous_exp.comp cW))) (iC (continuous_const.mul cq4))
              (fun w => (num_chain D hK hP sd gd hl ht ht0 n w).2)
        _ = _ := by rw [integral_const_mul, I4]
        _ ≤ N := mul_le_mul_of_nonneg_left hZf4 hcCG)
    (by
      calc Dn ≤ cc ^ (n + 1) * Zfree D T L := mul_le_mul_of_nonneg_left hZf1 (by positivity)
        _ = ∫ w, cc ^ (n + 1) * cprod (q0 D t) (fun a => a.1) n w ∂P := by rw [integral_const_mul, I1]
        _ ≤ _ := integral_mono (iC (continuous_const.mul cq1)) (iC cρA)
              (fun w => (den_chain D hK hP hl ht n w).1))
    (by
      calc Dn ≤ cc ^ (n + 1) * Zfree D T L := mul_le_mul_of_nonneg_left hZf1 (by positivity)
        _ = ∫ w, cc ^ (n + 1) * cprod (q0 D t) (fun a => a.1) n w ∂P := by rw [integral_const_mul, I1]
        _ ≤ _ := integral_mono (iC (continuous_const.mul cq1)) (iC cρB)
              (fun w => (den_chain D hK hP hl ht n w).2))
    hDn0
  rw [hZA, hZB] at hmain
  have hlog : Real.log (N / Dn) = (L : ℝ) ^ 2 * (4 * ((n : ℝ) + 1) * Real.log gd.CG + 4 * (lam * T) +
      2 * (Real.log b - Real.log a)) := by
    have hNpos : 0 < N := by rw [hN]; positivity
    rw [Real.log_div hNpos.ne' hDn0.ne', hN, hDn, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, hcc,
      Real.log_exp]
    have hT2 : (t + t) * ((n : ℝ) + 1) = T := by rw [ht_def]; field_simp; ring
    simp only [Real.log_pow]
    push_cast
    linear_combination (4 * lam * (L : ℝ) ^ 2) * hT2
  rw [hlog] at hmain
  exact hmain

end
end UVLean
