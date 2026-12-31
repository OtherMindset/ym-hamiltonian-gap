/- Session C, job C4a (part 2): the one-link bridge. Total mass, one-time marginal, and the
   exponential moment of the squared distance to both endpoints. -/
import LongTable.Rp4

open MeasureTheory Set

namespace UVLean.Rp

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} (hK : KernelFacts D)

/-- `U, W₁, …, W_j, V`. -/
def bpath {α : Type*} {j : ℕ} (U V : α) (W : Fin j → α) : Fin (j + 2) → α :=
  Fin.cons U (Fin.snoc W V)

noncomputable def chain (D : Gauge G) (σ : ℝ) {j : ℕ} (U V : G) (W : Fin j → G) : ℝ :=
  ∏ a : Fin (j + 1), D.p σ ((bpath U V W a.castSucc)⁻¹ * bpath U V W a.succ)

theorem cont_bpath {X α : Type*} [TopologicalSpace X] [TopologicalSpace α] {j : ℕ} (U V : X → α)
    (W : X → Fin j → α) (hU : Continuous U) (hV : Continuous V) (hW : Continuous W) (a : Fin (j + 2)) :
    Continuous (fun x => bpath (U x) (V x) (W x) a) := by
  unfold bpath
  cases a using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hU
  | succ b =>
    simp only [Fin.cons_succ]
    cases b using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hV
    | cast c =>
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply c).comp hW

include hK in
theorem cont_chain {X : Type*} [TopologicalSpace X] {σ : ℝ} (hσ : 0 < σ) {j : ℕ} (U V : X → G)
    (W : X → Fin j → G) (hU : Continuous U) (hV : Continuous V) (hW : Continuous W) :
    Continuous (fun x => chain D σ (U x) (V x) (W x)) := by
  unfold chain
  refine continuous_finsetProd _ fun a _ => ?_
  exact (cont_p hK hσ).comp ((cont_bpath U V W hU hV hW _).inv.mul (cont_bpath U V W hU hV hW _))

include hK in
theorem chain_pos {σ : ℝ} (hσ : 0 < σ) {j : ℕ} (U V : G) (W : Fin j → G) : 0 < chain D σ U V W :=
  Finset.prod_pos fun _ _ => hK.pos σ hσ _

theorem chain_cons (σ : ℝ) {j : ℕ} (U V w : G) (W : Fin j → G) :
    chain D σ U V (Fin.cons w W : Fin (j + 1) → G) = D.p σ (U⁻¹ * w) * chain D σ w V W := by
  have e : ∀ a : Fin (j + 2), bpath U V (Fin.cons w W : Fin (j + 1) → G) a.succ = bpath w V W a := by
    intro a
    unfold bpath
    rw [Fin.cons_succ, ← Fin.cons_snoc_eq_snoc_cons]
  unfold chain
  rw [Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [e, ← Fin.succ_castSucc, e]

theorem integral_contG {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem pi_cons {j : ℕ} {F : (Fin (j + 1) → G) → ℝ} (hF : Continuous F) :
    ∫ W, F W ∂(Measure.pi fun _ : Fin (j + 1) => haarP G)
      = ∫ w, ∫ W, F (Fin.cons w W) ∂(Measure.pi fun _ : Fin j => haarP G) ∂(haarP G) := by
  have hm := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (j + 1) => G)
    (fun _ => haarP G) 0).symm
  have i1 : Integrable F (Measure.pi fun _ : Fin (j + 1) => haarP G) := integral_contG _ hF
  rw [← hm.integral_comp' (g := F),
    integral_prod (fun z => F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => G) 0).symm z))
      ((hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 i1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  simp only []
  congr 1
  show Fin.insertNth (α := fun _ : Fin (j + 1) => G) 0 w W
    = Fin.cons (α := fun _ : Fin (j + 1) => G) w W
  rw [Fin.insertNth_zero']

include hK in
theorem semigroup' {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (U x : G) :
    ∫ w, D.p s (U⁻¹ * w) * D.p t (w⁻¹ * x) ∂(haarP G) = D.p (s + t) (U⁻¹ * x) := by
  rw [← integral_mul_left_eq_self (fun w => D.p s (U⁻¹ * w) * D.p t (w⁻¹ * x)) U,
    ← hK.semigroup s t hs ht (U⁻¹ * x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  simp only [inv_mul_cancel_left, mul_inv_rev, mul_assoc]

include hK in
theorem chain_mass {σ : ℝ} (hσ : 0 < σ) (j : ℕ) (U V : G) :
    ∫ W, chain D σ U V W ∂(Measure.pi fun _ : Fin j => haarP G) = D.p (((j : ℝ) + 1) * σ) (U⁻¹ * V) := by
  induction j generalizing U with
  | zero =>
    have e : ∀ W : Fin 0 → G, chain D σ U V W = D.p σ (U⁻¹ * V) := by
      intro W
      unfold chain
      rw [Fin.prod_univ_one]
      rfl
    simp [e]
  | succ j ih =>
    have cc : Continuous (fun W : Fin (j + 1) → G => chain D σ U V W) :=
      cont_chain hK hσ (fun _ => U) (fun _ => V) (fun W => W) continuous_const continuous_const
        continuous_id
    rw [pi_cons cc]
    have e : ∀ w, ∫ W, chain D σ U V (Fin.cons w W : Fin (j + 1) → G) ∂(Measure.pi fun _ : Fin j => haarP G)
        = D.p σ (U⁻¹ * w) * D.p (((j : ℝ) + 1) * σ) (w⁻¹ * V) := by
      intro w
      simp only [chain_cons]
      rw [integral_const_mul, ih]
    simp only [e]
    rw [semigroup' hK hσ (by positivity)]
    congr 1
    push_cast; ring

include hK in
/-- The law of the bridge at an interior time. -/
theorem chain_marg {σ : ℝ} (hσ : 0 < σ) (j : ℕ) (U V : G) (b : Fin j) {F : G → ℝ} (hF : Continuous F) :
    ∫ W, chain D σ U V W * F (W b) ∂(Measure.pi fun _ : Fin j => haarP G)
      = ∫ x, D.p ((((b : ℕ) : ℝ) + 1) * σ) (U⁻¹ * x) * F x * D.p (((j : ℝ) - (b : ℕ)) * σ) (x⁻¹ * V)
          ∂(haarP G) := by
  induction j generalizing U with
  | zero => exact b.elim0
  | succ j ih =>
    have c : Continuous (fun W : Fin (j + 1) → G => chain D σ U V W * F (W b)) :=
      (cont_chain hK hσ (fun _ => U) (fun _ => V) (fun W => W) continuous_const continuous_const
        continuous_id).mul (hF.comp (continuous_apply b))
    rw [pi_cons c]
    cases b using Fin.cases with
    | zero =>
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      have h1 : (((0 : Fin (j + 1)) : ℕ) : ℝ) = 0 := by simp
      simp only [chain_cons, Fin.cons_zero, h1, zero_add, one_mul, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [integral_mul_const, integral_const_mul, chain_mass hK hσ]
      ring
    | succ b =>
      have hb : (b : ℕ) < j := b.2
      have h2 : (0 : ℝ) < ((j : ℝ) - (b : ℕ)) * σ := by
        have : ((b : ℕ) : ℝ) < j := by exact_mod_cast hb
        exact mul_pos (by linarith) hσ
      have h1 : (0 : ℝ) < (((b : ℕ) : ℝ) + 1) * σ := by positivity
      have e : ∀ w, ∫ W, chain D σ U V (Fin.cons w W : Fin (j + 1) → G)
              * F ((Fin.cons w W : Fin (j + 1) → G) b.succ) ∂(Measure.pi fun _ : Fin j => haarP G)
          = ∫ x, D.p σ (U⁻¹ * w) * D.p ((((b : ℕ) : ℝ) + 1) * σ) (w⁻¹ * x) *
              (F x * D.p (((j : ℝ) - (b : ℕ)) * σ) (x⁻¹ * V)) ∂(haarP G) := by
        intro w
        simp only [chain_cons, Fin.cons_succ, mul_assoc]
        rw [integral_const_mul, ih w b, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [mul_assoc]
      simp only [e]
      have cp1 := cont_p hK hσ
      have cp2 := cont_p hK h1
      have cp3 := cont_p hK h2
      have c2 : Continuous (fun z : G × G => D.p σ (U⁻¹ * z.1) *
          D.p ((((b : ℕ) : ℝ) + 1) * σ) (z.1⁻¹ * z.2) *
          (F z.2 * D.p (((j : ℝ) - (b : ℕ)) * σ) (z.2⁻¹ * V))) := by fun_prop
      rw [integral_integral_swap (integral_contG _ c2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only []
      rw [integral_mul_const, semigroup' hK hσ h1]
      have t1 : σ + (((b : ℕ) : ℝ) + 1) * σ = ((((b.succ : Fin (j + 1)) : ℕ) : ℝ) + 1) * σ := by
        rw [Fin.val_succ]; push_cast; ring
      have t2 : ((j : ℝ) - (b : ℕ)) * σ
          = (((j + 1 : ℕ) : ℝ) - ((b.succ : Fin (j + 1)) : ℕ)) * σ := by
        rw [Fin.val_succ]; push_cast; ring
      rw [t1, t2]; ring

/-- The exponential moment of `d(U,X)² + d(V,X)²` under the bridge, at every time. -/
theorem bridge_moment {d : G → ℝ} {D0 : ℕ} (hF : HeatFacts D d D0)
    (gauss : ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g,
      D.p t g * Real.exp (d g ^ 2 / (8 * t)) ≤ C * D.p (4 * t) g)
    (hK : KernelFacts D) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : ℝ, 0 < σ → ∀ j : ℕ, ((j : ℝ) + 1) * σ ≤ 1 / 4 →
      ∀ U V : G, ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 12 → ∀ k : Fin (j + 2),
      ∫ W, chain D σ U V W * Real.exp (q / (((j : ℝ) + 1) * σ) *
          (d (U⁻¹ * bpath U V W k) ^ 2 + d (V⁻¹ * bpath U V W k) ^ 2))
          ∂(Measure.pi fun _ : Fin j => haarP G)
        ≤ A * Real.exp (B * q * d (U⁻¹ * V) ^ 2 / (((j : ℝ) + 1) * σ)) *
            D.p (((j : ℝ) + 1) * σ) (U⁻¹ * V) := by
  obtain ⟨CG, hCG, hg⟩ := gauss
  obtain ⟨Cb, hCb, hb⟩ := hF.half
  obtain ⟨Ce, hCe, he⟩ := hF.two_sided
  set A : ℝ := max 1 (CG * Cb * Ce) with hA
  set B : ℝ := Ce + 1 / 6 with hB
  have hA1 : 1 ≤ A := le_max_left _ _
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  have dsymm : ∀ U V : G, d (V⁻¹ * U) = d (U⁻¹ * V) := by
    intro U V
    rw [← hF.d_inv (U⁻¹ * V), mul_inv_rev, inv_inv]
  have psymm : ∀ t (U V : G), D.p t (V⁻¹ * U) = D.p t (U⁻¹ * V) := by
    intro t U V
    rw [← hK.symm t (U⁻¹ * V), mul_inv_rev, inv_inv]
  -- the fixed exponent `q = 1/12`, interior times, `s ≤ r`
  have core : ∀ s r τ : ℝ, 0 < s → s ≤ r → s + r = τ → τ ≤ 1 / 4 → ∀ U V : G,
      ∫ x, D.p s (U⁻¹ * x) * Real.exp (1 / 12 / τ * (d (U⁻¹ * x) ^ 2 + d (V⁻¹ * x) ^ 2)) *
          D.p r (V⁻¹ * x) ∂(haarP G)
        ≤ A * Real.exp (B * d (U⁻¹ * V) ^ 2 / τ) * D.p τ (U⁻¹ * V) := by
    intro s r τ hs hsr hτ hτ4 U V
    have hτ0 : 0 < τ := by linarith
    have hr : 0 < r := by linarith
    have hs2 : s ≤ τ / 2 := by linarith
    have h4s : 0 < 4 * s := by positivity
    set δ := d (U⁻¹ * V) with hδ
    set K : ℝ := Cb * Ce * D.p τ (U⁻¹ * V) * Real.exp (B * δ ^ 2 / τ) with hKK
    have hK0 : 0 ≤ K := by
      have := (hK.pos τ hτ0 (U⁻¹ * V)).le
      positivity
    have pr : ∀ x, D.p r (V⁻¹ * x) ≤ Cb * (Ce * Real.exp (Ce * δ ^ 2 / τ) * D.p τ (U⁻¹ * V)) := by
      intro x
      have a1 : D.p r (V⁻¹ * x) ≤ D.p r 1 := hF.le_one r hr _
      have a2 : D.p r 1 ≤ D.p (τ / 2) 1 := by
        rcases eq_or_lt_of_le (show τ / 2 ≤ r by linarith) with h | h
        · rw [h]
        · have := hF.anti (τ / 2) (r - τ / 2) (by positivity) (by linarith)
          rwa [add_sub_cancel] at this
      have a3 := hb τ hτ0 hτ4
      have a4 : D.p τ 1 ≤ Ce * Real.exp (Ce * δ ^ 2 / τ) * D.p τ (U⁻¹ * V) := by
        have h := (he τ hτ0 hτ4 (U⁻¹ * V)).1
        rw [div_le_iff₀ hCe, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
        rw [hδ]; linarith [h, show D.p τ (U⁻¹ * V) * Ce * Real.exp (Ce * d (U⁻¹ * V) ^ 2 / τ)
          = Ce * Real.exp (Ce * d (U⁻¹ * V) ^ 2 / τ) * D.p τ (U⁻¹ * V) by ring]
      exact a1.trans (a2.trans (a3.trans (mul_le_mul_of_nonneg_left a4 hCb.le)))
    have pt : ∀ x, D.p s (U⁻¹ * x) * Real.exp (1 / 12 / τ * (d (U⁻¹ * x) ^ 2 + d (V⁻¹ * x) ^ 2)) *
          D.p r (V⁻¹ * x) ≤ K * (CG * D.p (4 * s) (U⁻¹ * x)) := by
      intro x
      set a := d (U⁻¹ * x) with ha
      have ha0 : 0 ≤ a := hF.d_nonneg _
      have tri : d (V⁻¹ * x) ≤ δ + a := by
        have := hF.d_mul (V⁻¹ * U) (U⁻¹ * x)
        rw [mul_assoc, mul_inv_cancel_left, dsymm U V] at this
        exact this
      have tri0 : 0 ≤ d (V⁻¹ * x) := hF.d_nonneg _
      have sq : d (V⁻¹ * x) ^ 2 ≤ 2 * δ ^ 2 + 2 * a ^ 2 := by
        nlinarith [sq_nonneg (δ - a), mul_le_mul tri tri tri0 (tri0.trans tri)]
      have ex : 1 / 12 / τ * (a ^ 2 + d (V⁻¹ * x) ^ 2) ≤ a ^ 2 / (8 * s) + δ ^ 2 / (6 * τ) := by
        have h1 : 1 / 12 / τ * (a ^ 2 + d (V⁻¹ * x) ^ 2) ≤ 1 / 12 / τ * (3 * a ^ 2 + 2 * δ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : a ^ 2 / (4 * τ) ≤ a ^ 2 / (8 * s) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        have h3 : 1 / 12 / τ * (3 * a ^ 2 + 2 * δ ^ 2) = a ^ 2 / (4 * τ) + δ ^ 2 / (6 * τ) := by
          field_simp; ring
        linarith
      have ps := (hK.pos s hs (U⁻¹ * x)).le
      have gg := hg s hs (by linarith) (U⁻¹ * x)
      rw [← ha] at gg
      have ee : Real.exp (δ ^ 2 / (6 * τ)) * Real.exp (Ce * δ ^ 2 / τ) = Real.exp (B * δ ^ 2 / τ) := by
        rw [← Real.exp_add]; congr 1; rw [hB]; field_simp; ring
      calc D.p s (U⁻¹ * x) * Real.exp (1 / 12 / τ * (a ^ 2 + d (V⁻¹ * x) ^ 2)) * D.p r (V⁻¹ * x)
          ≤ D.p s (U⁻¹ * x) * (Real.exp (a ^ 2 / (8 * s)) * Real.exp (δ ^ 2 / (6 * τ))) *
              (Cb * (Ce * Real.exp (Ce * δ ^ 2 / τ) * D.p τ (U⁻¹ * V))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ ps) (pr x) (hK.pos r hr _).le
              (mul_nonneg ps (by positivity))
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 ex
        _ = K * (D.p s (U⁻¹ * x) * Real.exp (a ^ 2 / (8 * s))) := by rw [hKK, ← ee]; ring
        _ ≤ K * (CG * D.p (4 * s) (U⁻¹ * x)) := mul_le_mul_of_nonneg_left gg hK0
    have cps := cont_p hK hs
    have cpr := cont_p hK hr
    have cd := hF.d_cont
    have c1 : Continuous (fun x => D.p s (U⁻¹ * x) *
        Real.exp (1 / 12 / τ * (d (U⁻¹ * x) ^ 2 + d (V⁻¹ * x) ^ 2)) * D.p r (V⁻¹ * x)) := by fun_prop
    have c2 : Continuous (fun x => K * (CG * D.p (4 * s) (U⁻¹ * x))) :=
      continuous_const.mul (continuous_const.mul ((cont_p hK h4s).comp (by fun_prop)))
    refine le_trans (integral_mono (integral_contG _ c1) (integral_contG _ c2) pt) ?_
    have m : ∫ x, D.p (4 * s) (U⁻¹ * x) ∂(haarP G) = 1 := by
      rw [integral_mul_left_eq_self (fun x => D.p (4 * s) x) U⁻¹]
      exact hK.mass _ h4s
    rw [integral_const_mul, integral_const_mul, m, mul_one, hKK]
    have hp := (hK.pos τ hτ0 (U⁻¹ * V)).le
    calc Cb * Ce * D.p τ (U⁻¹ * V) * Real.exp (B * δ ^ 2 / τ) * CG
        = (CG * Cb * Ce) * Real.exp (B * δ ^ 2 / τ) * D.p τ (U⁻¹ * V) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _
  -- the fixed exponent, all times
  have fixed : ∀ σ : ℝ, 0 < σ → ∀ j : ℕ, ((j : ℝ) + 1) * σ ≤ 1 / 4 → ∀ U V : G, ∀ k : Fin (j + 2),
      ∫ W, chain D σ U V W * Real.exp (1 / 12 / (((j : ℝ) + 1) * σ) *
          (d (U⁻¹ * bpath U V W k) ^ 2 + d (V⁻¹ * bpath U V W k) ^ 2))
          ∂(Measure.pi fun _ : Fin j => haarP G)
        ≤ A * Real.exp (B * d (U⁻¹ * V) ^ 2 / (((j : ℝ) + 1) * σ)) *
            D.p (((j : ℝ) + 1) * σ) (U⁻¹ * V) := by
    intro σ hσ j hj U V k
    set τ := ((j : ℝ) + 1) * σ with hτ
    have hτ0 : 0 < τ := by positivity
    set δ := d (U⁻¹ * V) with hδ
    have endp : ∫ W, chain D σ U V W * Real.exp (1 / 12 / τ * δ ^ 2)
          ∂(Measure.pi fun _ : Fin j => haarP G)
        ≤ A * Real.exp (B * δ ^ 2 / τ) * D.p τ (U⁻¹ * V) := by
      rw [integral_mul_const, chain_mass hK hσ, ← hτ, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hK.pos τ hτ0 _).le
      have : 1 / 12 / τ * δ ^ 2 ≤ B * δ ^ 2 / τ := by
        have h1 : 1 / 12 / τ * δ ^ 2 = (1 / 12) * δ ^ 2 / τ := by ring
        rw [h1]
        gcongr
        rw [hB]; linarith
      calc Real.exp (1 / 12 / τ * δ ^ 2) ≤ Real.exp (B * δ ^ 2 / τ) := Real.exp_le_exp.2 this
        _ ≤ A * Real.exp (B * δ ^ 2 / τ) := le_mul_of_one_le_left (Real.exp_pos _).le hA1
    cases k using Fin.cases with
    | zero =>
      have e : ∀ W : Fin j → G, bpath U V W 0 = U := fun W => rfl
      simp only [e, inv_mul_cancel, hF.d_one, dsymm U V, ← hδ]
      simpa using endp
    | succ k =>
      cases k using Fin.lastCases with
      | last =>
        have e : ∀ W : Fin j → G, bpath U V W (Fin.last j).succ = V := by
          intro W; unfold bpath; rw [Fin.cons_succ, Fin.snoc_last]
        simp only [e, inv_mul_cancel, hF.d_one, ← hδ]
        simpa using endp
      | cast b =>
        have e : ∀ W : Fin j → G, bpath U V W b.castSucc.succ = W b := by
          intro W; unfold bpath; rw [Fin.cons_succ, Fin.snoc_castSucc]
        simp only [e]
        have cd := hF.d_cont
        have cF : Continuous (fun x => Real.exp (1 / 12 / τ * (d (U⁻¹ * x) ^ 2 + d (V⁻¹ * x) ^ 2))) := by
          fun_prop
        rw [chain_marg hK hσ j U V b cF]
        have hb' : ((b : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast b.2
        set s := (((b : ℕ) : ℝ) + 1) * σ with hs
        set r := ((j : ℝ) - (b : ℕ)) * σ with hr
        have hs0 : 0 < s := by positivity
        have hr0 : 0 < r := mul_pos (by linarith) hσ
        have hsr : s + r = τ := by rw [hs, hr, hτ]; ring
        have e2 : ∀ x : G, D.p r (x⁻¹ * V) = D.p r (V⁻¹ * x) := fun x => psymm r V x
        simp only [e2]
        rcases le_total s r with h | h
        · exact core s r τ hs0 h hsr hj U V
        · have := core r s τ hr0 h (by rw [add_comm]; exact hsr) hj V U
          rw [dsymm U V, psymm τ U V] at this
          refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) this
          simp only []
          rw [add_comm (d (U⁻¹ * x) ^ 2)]
          ring
  refine ⟨A, hA1, 12 * B, by positivity, ?_⟩
  intro σ hσ j hj U V q hq0 hq k
  have h1 := fixed σ hσ j hj U V k
  set τ := ((j : ℝ) + 1) * σ with hτ
  have hτ0 : 0 < τ := by positivity
  set δ := d (U⁻¹ * V) with hδ
  set M : ℝ := A * Real.exp (B * δ ^ 2 / τ) with hM
  have hM0 : 0 < M := mul_pos (lt_of_lt_of_le one_pos hA1) (Real.exp_pos _)
  set θ := 12 * q with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith
  set Y : (Fin j → G) → ℝ := fun W =>
    d (U⁻¹ * bpath U V W k) ^ 2 + d (V⁻¹ * bpath U V W k) ^ 2 with hY
  have pt : ∀ W, Real.exp (q / τ * Y W)
      ≤ M ^ θ * ((1 - θ) + θ / M * Real.exp (1 / 12 / τ * Y W)) := by
    intro W
    set h := Real.exp (1 / 12 / τ * Y W) with hh
    have h0 : 0 < h := Real.exp_pos _
    have e1 : Real.exp (q / τ * Y W) = h ^ θ := by
      rw [hh, ← Real.exp_mul]; congr 1; rw [hθ]; field_simp
    have e2 : h ^ θ = M ^ θ * (h / M) ^ θ := by
      rw [← Real.mul_rpow hM0.le (div_nonneg h0.le hM0.le), mul_div_cancel₀ _ hM0.ne']
    have b := rpow_one_add_le_one_add_mul_self (s := h / M - 1)
      (by have := div_nonneg h0.le hM0.le; linarith) hθ0 hθ1
    rw [add_sub_cancel] at b
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left (b.trans (le_of_eq ?_)) (Real.rpow_nonneg hM0.le _)
    ring
  have cY : Continuous Y := by
    have cd := hF.d_cont
    have cb := cont_bpath (X := Fin j → G) (fun _ => U) (fun _ => V) id continuous_const
      continuous_const continuous_id k
    simp only [id] at cb
    fun_prop
  have cc := cont_chain hK hσ (X := Fin j → G) (fun _ => U) (fun _ => V) id continuous_const
    continuous_const continuous_id
  simp only [id] at cc
  have c1 : Continuous (fun W => chain D σ U V W * Real.exp (q / τ * Y W)) := by fun_prop
  have c3 : Continuous (fun W => chain D σ U V W * Real.exp (1 / 12 / τ * Y W)) := by fun_prop
  have c2 : Continuous (fun W => M ^ θ * ((1 - θ) * chain D σ U V W
      + θ / M * (chain D σ U V W * Real.exp (1 / 12 / τ * Y W)))) := by fun_prop
  have le : ∫ W, chain D σ U V W * Real.exp (q / τ * Y W) ∂(Measure.pi fun _ : Fin j => haarP G)
      ≤ ∫ W, M ^ θ * ((1 - θ) * chain D σ U V W
          + θ / M * (chain D σ U V W * Real.exp (1 / 12 / τ * Y W)))
          ∂(Measure.pi fun _ : Fin j => haarP G) := by
    refine integral_mono (integral_contG _ c1) (integral_contG _ c2) fun W => ?_
    refine le_trans (mul_le_mul_of_nonneg_left (pt W) (chain_pos hK hσ U V W).le) (le_of_eq ?_)
    ring
  have i1 : Integrable (fun W => (1 - θ) * chain D σ U V W) (Measure.pi fun _ : Fin j => haarP G) :=
    (integral_contG _ cc).const_mul _
  have i2 : Integrable (fun W => θ / M * (chain D σ U V W * Real.exp (1 / 12 / τ * Y W)))
      (Measure.pi fun _ : Fin j => haarP G) := (integral_contG _ c3).const_mul _
  rw [integral_const_mul, integral_add i1 i2, integral_const_mul, integral_const_mul,
    chain_mass hK hσ, ← hτ] at le
  have hp := (hK.pos τ hτ0 (U⁻¹ * V)).le
  have h2 : θ / M * ∫ W, chain D σ U V W * Real.exp (1 / 12 / τ * Y W)
      ∂(Measure.pi fun _ : Fin j => haarP G) ≤ θ * D.p τ (U⁻¹ * V) := by
    refine le_trans (mul_le_mul_of_nonneg_left h1 (div_nonneg hθ0 hM0.le)) (le_of_eq ?_)
    field_simp
  have h3 : M ^ θ ≤ A * Real.exp (12 * B * q * δ ^ 2 / τ) := by
    rw [hM, Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul]
    have a1 : A ^ θ ≤ A := by
      conv_rhs => rw [← Real.rpow_one A]
      exact Real.rpow_le_rpow_of_exponent_le hA1 hθ1
    have a2 : B * δ ^ 2 / τ * θ = 12 * B * q * δ ^ 2 / τ := by rw [hθ]; ring
    rw [a2]
    exact mul_le_mul_of_nonneg_right a1 (Real.exp_pos _).le
  refine le.trans ?_
  calc M ^ θ * ((1 - θ) * D.p τ (U⁻¹ * V) + θ / M * ∫ W, chain D σ U V W *
          Real.exp (1 / 12 / τ * Y W) ∂(Measure.pi fun _ : Fin j => haarP G))
      ≤ M ^ θ * D.p τ (U⁻¹ * V) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hM0.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hp

end UVLean.Rp
