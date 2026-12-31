/- Session C, job C4a (part 3): the one-step upper bound on the symmetric step kernel. -/
import LongTable.Rp12
import LongTable.Rp13
import LongTable.Rp14

open MeasureTheory Set
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-! ### Product of measures with densities -/

theorem pi_withDensity' {ι X : Type*} [Fintype ι] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν] (ρ : ι → X → ℝ) (hc : ∀ i, Continuous (ρ i))
    (h0 : ∀ i x, 0 ≤ ρ i x)
    [∀ i, SigmaFinite (ν.withDensity fun x => ENNReal.ofReal (ρ i x))] :
    Measure.pi (fun i => ν.withDensity fun x => ENNReal.ofReal (ρ i x))
      = (Measure.pi fun _ : ι => ν).withDensity fun x => ENNReal.ofReal (∏ i, ρ i (x i)) := by
  refine (Measure.pi_eq fun s hs => ?_)
  have hbox : MeasurableSet (univ.pi s : Set (ι → X)) := MeasurableSet.univ_pi hs
  have cprod : Continuous (fun x : ι → X => ∏ i, ρ i (x i)) :=
    continuous_finsetProd _ fun i _ => (hc i).comp (continuous_apply i)
  have ip : Integrable (fun x : ι → X => ∏ i, ρ i (x i)) (Measure.pi fun _ : ι => ν) :=
    integral_contG _ cprod
  have e1 : ∀ x : ι → X, (univ.pi s).indicator (fun x => ∏ i, ρ i (x i)) x
      = ∏ i, (s i).indicator (ρ i) (x i) := by
    intro x
    by_cases h : x ∈ univ.pi s
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i (mem_univ _)) _).symm
    · rw [indicator_of_notMem h]
      simp only [mem_univ_pi, not_forall] at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [withDensity_apply _ hbox, ← ofReal_integral_eq_lintegral_ofReal ip.integrableOn
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => h0 i _),
    ← integral_indicator hbox]
  simp_rw [e1]
  rw [integral_fintype_prod_eq_prod (fun i => (s i).indicator (ρ i)),
    ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg fun x => indicator_nonneg (fun _ _ => h0 i _) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (integral_contG ν (hc i)).integrableOn
      (Filter.Eventually.of_forall (h0 i))]

/-! ### The plaquette potential is Lipschitz -/

/-- `√v` of the holonomy `g₀ g₁ g₂⁻¹ g₃⁻¹` is 1-Lipschitz for the distances of the four factors. -/
def LipPlaq (D : Gauge G) (d : G → ℝ) : Prop :=
  ∀ g h : Fin 4 → G,
    |Real.sqrt (D.f (g 0 * g 1 * (g 2)⁻¹ * (g 3)⁻¹)) - Real.sqrt (D.f (h 0 * h 1 * (h 2)⁻¹ * (h 3)⁻¹))|
      ≤ ∑ i, d ((g i)⁻¹ * h i)

theorem lipPlaq_of_norm {A : Type*} [NormedDivisionRing A] (D : Gauge G) (d : G → ℝ) (val : G →* A)
    (hn : ∀ g, ‖val g‖ = 1) (hf : ∀ g, D.f g = ‖val g - 1‖ ^ 2) (hd : ∀ g, ‖val g - 1‖ ≤ d g) :
    LipPlaq D d := by
  have hinv : ∀ g, val g⁻¹ * val g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  have hinv' : ∀ g, val g * val g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have mul2 : ∀ a b c e : G, ‖val (a * b) - val (c * e)‖ ≤ ‖val a - val c‖ + ‖val b - val e‖ := by
    intro a b c e
    have : val (a * b) - val (c * e) = (val a - val c) * val b + val c * (val b - val e) := by
      rw [map_mul, map_mul, sub_mul, mul_sub]; abel
    rw [this]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, hn, hn, mul_one, one_mul]
  have inv2 : ∀ a b : G, ‖val a⁻¹ - val b⁻¹‖ = ‖val a - val b‖ := by
    intro a b
    have : val a⁻¹ - val b⁻¹ = val a⁻¹ * (val b - val a) * val b⁻¹ := by
      rw [mul_sub, sub_mul, mul_assoc, hinv', mul_one, hinv, one_mul]
    rw [this, norm_mul, norm_mul, hn, hn, one_mul, mul_one, norm_sub_rev]
  have dist : ∀ a b : G, ‖val a - val b‖ ≤ d (a⁻¹ * b) := by
    intro a b
    refine le_trans (le_of_eq ?_) (hd (a⁻¹ * b))
    have : val (a⁻¹ * b) - 1 = val a⁻¹ * (val b - val a) := by rw [map_mul, mul_sub, hinv]
    rw [this, norm_mul, hn, one_mul, norm_sub_rev]
  intro g h
  have sq : ∀ x, Real.sqrt (D.f x) = ‖val x - 1‖ := fun x => by
    rw [hf, Real.sqrt_sq (norm_nonneg _)]
  rw [sq, sq]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right, Fin.sum_univ_four]
  refine (mul2 _ _ _ _).trans ?_
  rw [inv2]
  refine add_le_add ((mul2 _ _ _ _).trans ?_) (dist _ _)
  rw [inv2]
  refine add_le_add ((mul2 _ _ _ _).trans ?_) (dist _ _)
  exact add_le_add (dist _ _) (dist _ _)

/-! ### The links of a plaquette -/

section Links
variable {L : ℕ}

def plink (x : Sites L) : Fin 4 → UVLean.Link L :=
  ![(x, 0), (shift 0 x, 1), (shift 1 x, 0), (x, 1)]

theorem shift_nq (hL : 2 ≤ L) (μ : Fin 2) (x : Sites L) : shift μ x ≠ x := by
  have : Fact (1 < L) := ⟨by omega⟩
  unfold shift
  split_ifs <;> simp [Prod.ext_iff]

theorem plink_inj (hL : 2 ≤ L) (x : Sites L) : Function.Injective (plink x) := by
  have h0 := shift_nq hL 0 x
  have h1 := shift_nq hL 1 x
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [plink, Prod.ext_iff, eq_comm]

/-- The plaquettes that contain a given link. -/
def nbr (e : UVLean.Link L) : Finset (Sites L) :=
  if e.2 = 0 then {e.1, (e.1.1, e.1.2 - 1)} else {e.1, (e.1.1 - 1, e.1.2)}

theorem nbr_card (e : UVLean.Link L) : (nbr e).card ≤ 2 := by
  unfold nbr; split_ifs <;> exact Finset.card_le_two

theorem plink_mem (x : Sites L) (i : Fin 4) : x ∈ nbr (plink x i) := by
  fin_cases i <;> simp [plink, nbr, shift]

theorem sum_links [NeZero L] (w : UVLean.Link L → ℝ) :
    ∑ x : Sites L, ∑ i : Fin 4, w (plink x i) = 2 * ∑ e : UVLean.Link L, w e := by
  have s : ∀ (μ ν : Fin 2), ∑ x : Sites L, w (shift μ x, ν) = ∑ x : Sites L, w (x, ν) := by
    intro μ ν
    have : ∀ x : Sites L, shift μ x = Equiv.addRight (if μ = 0 then ((1, 0) : Sites L) else (0, 1)) x := by
      intro x; unfold shift; split_ifs <;> simp [Prod.ext_iff]
    simp only [this]
    exact Equiv.sum_comp (Equiv.addRight _) (fun y => w (y, ν))
  have e : ∑ e : UVLean.Link L, w e = ∑ x : Sites L, w (x, 0) + ∑ x : Sites L, w (x, 1) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Fin.sum_univ_two _
  simp only [Fin.sum_univ_four, plink, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Finset.sum_add_distrib]
  rw [s 0 1, s 1 0, e]; ring

end Links

/-! ### The one-step bound -/

/-- Swapping the sub-step index and the link index preserves product Haar measure. -/
theorem mp_transpose (κ ι : Type) [Fintype κ] [Fintype ι] :
    MeasurePreserving (fun x : ι → κ → G => fun (a : κ) (e : ι) => x e a)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => haarP G)
      (Measure.pi fun _ : κ => Measure.pi fun _ : ι => haarP G) := by
  have h1 := (mp_curry (G := G) ι κ).symm
  have h2 := mp_reindex (G := G) (Equiv.prodComm κ ι)
  have h3 := mp_curry (G := G) κ ι
  exact h3.comp (h2.comp h1)

theorem step4a_gen {D : Gauge G} {d : G → ℝ} {D0 : ℕ} (hK : KernelFacts D) (hP : PlaqFacts D)
    (hF : HeatFacts D d D0)
    (gauss : ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g,
      D.p t g * Real.exp (d g ^ 2 / (8 * t)) ≤ C * D.p (4 * t) g)
    (hlip : LipPlaq D d) : Step4a D hK hP d := by
  obtain ⟨A, hA, B, hB, br⟩ := bridge_moment hF gauss hK
  obtain ⟨Ce, hCe, he⟩ := hF.two_sided
  refine ⟨min (1 / 7) (1 / (8 * (B + 1))), lt_min (by norm_num) (by positivity),
    max 1 (Ce * A), le_max_left _ _, ?_⟩
  intro c hc hc0 τ hτ hτ4 j L _ hL ht U V
  have hc7 : c ≤ 1 / 7 := hc0.trans (min_le_left _ _)
  have hcB : c ≤ 1 / (8 * (B + 1)) := hc0.trans (min_le_right _ _)
  have hq0 : 0 ≤ 4 * c ^ 2 := by positivity
  have hq : 4 * c ^ 2 ≤ 1 / 12 := by
    have : c ^ 2 ≤ (1 / 7) ^ 2 := pow_le_pow_left₀ hc.le hc7 2
    nlinarith
  have hcB2 : 4 * B * c ^ 2 ≤ 1 / 16 := by
    have h1 : c * (8 * (B + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hcB
    have h2 : (c * (8 * (B + 1))) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      simpa using this
    have h3 : B ≤ (B + 1) ^ 2 := by nlinarith
    have h4 : B * c ^ 2 ≤ (B + 1) ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    nlinarith
  set σ : ℝ := τ / ((j : ℝ) + 1) with hσdef
  have hτσ : ((j : ℝ) + 1) * σ = τ := by rw [hσdef]; field_simp
  have hτ' : ((j : ℝ) + 1) * σ ≤ 1 / 4 := by rw [hτσ]; exact hτ4
  set lam := c ^ 2 / τ ^ 2 with hlam
  set δ : UVLean.Link L → ℝ := fun e => d ((U e)⁻¹ * V e) with hδ
  set pτ : UVLean.Link L → ℝ := fun e => D.p τ ((U e)⁻¹ * V e) with hpτ
  have pτ0 : ∀ e, 0 < pτ e := fun e => hK.pos τ hτ _
  set ρ : UVLean.Link L → (Fin j → G) → ℝ := fun e w => chain D σ (U e) (V e) w / pτ e with hρ
  set ν : Measure (Fin j → G) := Measure.pi fun _ : Fin j => haarP G with hν
  have cch : ∀ e : UVLean.Link L, Continuous (fun w : Fin j → G => chain D σ (U e) (V e) w) := fun e =>
    cont_chain hK ht (fun _ => U e) (fun _ => V e) (fun w => w) continuous_const continuous_const
      continuous_id
  have cρ : ∀ e, Continuous (ρ e) := fun e => (cch e).div_const _
  have ρ0 : ∀ e w, 0 ≤ ρ e w := fun e w => div_nonneg (chain_pos hK ht _ _ _).le (pτ0 e).le
  set μ : UVLean.Link L → Measure (Fin j → G) := fun e =>
    ν.withDensity fun w => ENNReal.ofReal (ρ e w) with hμ
  have mass : ∀ e, ∫ w, ρ e w ∂ν = 1 := by
    intro e
    simp only [hρ, hν]
    rw [integral_div, chain_mass hK ht, hτσ]
    exact div_self (pτ0 e).ne'
  have μP : ∀ e, IsProbabilityMeasure (μ e) := by
    intro e
    constructor
    rw [hμ]
    simp only []
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integral_contG ν (cρ e))
        (Filter.Eventually.of_forall (ρ0 e)), mass, ENNReal.ofReal_one]
  have intμ : ∀ e (g : (Fin j → G) → ℝ), ∫ w, g w ∂(μ e) = ∫ w, ρ e w * g w ∂ν := by
    intro e g
    rw [hμ]
    simp only []
    rw [integral_withDensity_eq_integral_toReal_smul (cρ e).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (ρ0 e _), smul_eq_mul]
  set π : Measure (UVLean.Link L → Fin j → G) := Measure.pi μ with hπ
  have πP : IsProbabilityMeasure π := by rw [hπ]; infer_instance
  set base : Measure (UVLean.Link L → Fin j → G) := Measure.pi fun _ => ν with hbase
  have cprod : Continuous (fun x : UVLean.Link L → Fin j → G => ∏ e, ρ e (x e)) :=
    continuous_finsetProd _ fun e _ => (cρ e).comp (continuous_apply e)
  have intπ : ∀ g : (UVLean.Link L → Fin j → G) → ℝ,
      ∫ x, g x ∂π = ∫ x, (∏ e, ρ e (x e)) * g x ∂base := by
    intro g
    have e := pi_withDensity' ν ρ cρ ρ0
    rw [hπ, show (Measure.pi μ) = base.withDensity fun x => ENNReal.ofReal (∏ e, ρ e (x e)) from e,
      integral_withDensity_eq_integral_toReal_smul cprod.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ => ρ0 e _), smul_eq_mul]
  -- the path of a configuration of bridges
  set X : Fin (j + 2) → (UVLean.Link L → Fin j → G) → UVLean.Link L → G :=
    fun a x e => bpath (U e) (V e) (x e) a with hX
  have cX : ∀ a e, Continuous (fun x => X a x e) := fun a e =>
    cont_bpath (fun _ => U e) (fun _ => V e) (fun x : UVLean.Link L → Fin j → G => x e)
      continuous_const continuous_const (continuous_apply e) a
  set v : Sites L → (UVLean.Link L → G) → ℝ := fun p W => D.f (plaq W p) with hv
  have cv : ∀ p a, Continuous (fun x => v p (X a x)) := by
    intro p a
    have cf := hP.cont
    have h1 := cX a (p, 0)
    have h2 := cX a (shift 0 p, 1)
    have h3 := cX a (shift 1 p, 0)
    have h4 := cX a (p, 1)
    simp only [hv, plaq]
    fun_prop
  set t : Fin (j + 1) × Bool → Fin (j + 2) := fun ab => if ab.2 then ab.1.succ else ab.1.castSucc with htd
  set w : Fin (j + 1) × Bool → ℝ := fun _ => 1 / (2 * ((j : ℝ) + 1)) with hw
  have wsum : ∑ ab, w ab = 1 := by
    simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast; field_simp
  set φ : Sites L → (UVLean.Link L → Fin j → G) → ℝ :=
    fun p x => c ^ 2 / τ * ∑ ab, w ab * v p (X (t ab) x) with hφ
  have cφ : ∀ p, Continuous (φ p) := by
    intro p
    simp only [hφ]
    exact continuous_const.mul (continuous_finsetSum _ fun ab _ => continuous_const.mul (cv p (t ab)))
  -- the kernel as an expectation under the bridges
  have kernel : (kStepSym (L := L) D hK hP lam ht j).ev (U, V)
      = (∏ e, pτ e) * ∫ x, ∏ p, Real.exp (-φ p x) ∂π := by
    rw [kStepSym_path]
    have T := mp_transpose (G := G) (Fin j) (UVLean.Link L)
    have cpp : Continuous (fun W : Fin j → UVLean.Link L → G => pathProd D hK hP lam ht j U V W) :=
      cont_pathProd D hK hP lam ht j (fun _ => U) (fun _ => V) (fun W => W) continuous_const
        continuous_const continuous_id
    have tr : ∫ W, pathProd D hK hP lam ht j U V W ∂(Measure.pi fun _ : Fin j => μL L G)
        = ∫ x, pathProd D hK hP lam ht j U V (fun a e => x e a) ∂base := by
      have hm := T.map_eq
      rw [show (Measure.pi fun _ : Fin j => μL L G)
          = (Measure.pi fun _ : Fin j => Measure.pi fun _ : UVLean.Link L => haarP G) from rfl, ← hm,
        integral_map T.measurable.aemeasurable cpp.aestronglyMeasurable]
    rw [tr, intπ, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only []
    have pa : ∀ a, UVLean.Rp.path U V (fun a e => x e a) a = X a x := by
      intro a
      funext e
      simp only [hX]
      unfold UVLean.Rp.path bpath
      cases a using Fin.cases with
      | zero => simp only [Fin.cons_zero]
      | succ b =>
        simp only [Fin.cons_succ]
        cases b using Fin.lastCases with
        | last => simp only [Fin.snoc_last]
        | cast k => simp only [Fin.snoc_castSucc]
    have qq : ∏ a : Fin (j + 1), qf D σ (X a.castSucc x) (X a.succ x)
        = (∏ e, pτ e) * ∏ e, ρ e (x e) := by
      unfold qf
      rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      simp only [hρ]
      rw [mul_div_cancel₀ _ (pτ0 e).ne']
      rfl
    have ww : ∏ a : Fin (j + 1), wf D lam (σ / 2) (X a.castSucc x) * wf D lam (σ / 2) (X a.succ x)
        = ∏ p, Real.exp (-φ p x) := by
      unfold wf
      simp only [← Real.exp_add]
      rw [← Real.exp_sum, ← Real.exp_sum]
      congr 1
      have e1 : ∀ p, φ p x = σ / 2 * lam * ∑ a : Fin (j + 1),
          (v p (X a.castSucc x) + v p (X a.succ x)) := by
        intro p
        simp only [hφ]
        have k : σ / 2 * lam = c ^ 2 / τ * (1 / (2 * ((j : ℝ) + 1))) := by
          rw [hlam, hσdef]; field_simp
        rw [k, mul_assoc]
        congr 1
        rw [Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_bool]
        simp only [htd, hw, if_true, Bool.false_eq_true, if_false]
        ring
      simp only [e1]
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_comm]
      simp only [hv, Finset.sum_add_distrib]
      simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    have split : pathProd D hK hP lam ht j U V (fun a e => x e a)
        = (∏ a : Fin (j + 1), qf D σ (X a.castSucc x) (X a.succ x)) *
          ∏ a : Fin (j + 1), wf D lam (σ / 2) (X a.castSucc x) * wf D lam (σ / 2) (X a.succ x) := by
      unfold pathProd
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [ev_kSym, pa, pa]
      simp only []
      ring
    rw [split, qq, ww]
    ring
  -- Finner
  set f : Sites L → (UVLean.Link L → Fin j → G) → ℝ≥0∞ := fun p x => ENNReal.ofReal (Real.exp (-φ p x))
    with hf
  have fm : ∀ p, Measurable (f p) := fun p => (cφ p).neg.rexp.measurable.ennreal_ofReal
  have fdeg : ∀ e : UVLean.Link L, ∃ N : Finset (Sites L), N.card ≤ 2 ∧
      ∀ p ∉ N, ∀ x y, f p (Function.update x e y) = f p x := by
    intro e
    refine ⟨nbr e, nbr_card e, fun p hp x y => ?_⟩
    have ne : ∀ i, plink p i ≠ e := fun i h => hp (h ▸ plink_mem p i)
    have key : ∀ a i, X a (Function.update x e y) (plink p i) = X a x (plink p i) := by
      intro a i
      simp only [hX, Function.update_of_ne (ne i)]
    have vk : ∀ a, v p (X a (Function.update x e y)) = v p (X a x) := by
      intro a
      have k0 := key a 0
      have k1 := key a 1
      have k2 := key a 2
      have k3 := key a 3
      simp only [plink, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at k0 k1 k2 k3
      simp only [hv, plaq, k0, k1, k2, k3]
    simp only [hf, hφ, vk]
  -- the second moment of one factor
  set Z : Sites L → ℝ := fun p => A ^ 2 * Real.exp (-(c ^ 2 / (4 * τ)) * (D.f (plaq U p) + D.f (plaq V p))
    + 2 * B * c ^ 2 / τ * ∑ i : Fin 4, δ (plink p i) ^ 2) with hZ
  have Zsq : ∀ p, Z p ^ 2 = A ^ 4 * Real.exp (-(c ^ 2 / (2 * τ)) * (D.f (plaq U p) + D.f (plaq V p))
      + 4 * B * c ^ 2 / τ * ∑ i : Fin 4, δ (plink p i) ^ 2) := by
    intro p
    simp only [hZ]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1
    · ring
    · congr 1; push_cast; ring
  have Z0 : ∀ p, 0 ≤ Z p := by
    intro p
    have : 0 ≤ A := by linarith
    simp only [hZ]; positivity
  have one : ∀ p (k : Fin (j + 2)), ∫ x, Real.exp (-(2 * c ^ 2 / τ) * v p (X k x)) ∂π ≤ Z p ^ 2 := by
    intro p k
    set Y : UVLean.Link L → (Fin j → G) → ℝ := fun e y =>
      d ((U e)⁻¹ * bpath (U e) (V e) y k) ^ 2 + d ((V e)⁻¹ * bpath (U e) (V e) y k) ^ 2 with hY
    set g : UVLean.Link L → (Fin j → G) → ℝ := fun e y => Real.exp (4 * c ^ 2 / τ * Y e y) with hg
    have cg : ∀ e, Continuous (g e) := by
      intro e
      have cd := hF.d_cont
      have cb := cont_bpath (fun _ => U e) (fun _ => V e) (fun y : Fin j → G => y)
        continuous_const continuous_const continuous_id k
      simp only [hg, hY]
      fun_prop
    set K : ℝ := Real.exp (-(c ^ 2 / (2 * τ)) * (D.f (plaq U p) + D.f (plaq V p))) with hKd
    have pt : ∀ x, Real.exp (-(2 * c ^ 2 / τ) * v p (X k x)) ≤ K * ∏ i : Fin 4, g (plink p i) (x (plink p i)) := by
      intro x
      set S : ℝ := ∑ i, Y (plink p i) (x (plink p i)) with hS
      have half : ∀ W : UVLean.Link L → G,
          D.f (plaq W p) / 2 - 4 * ∑ i, d ((W (plink p i))⁻¹ * X k x (plink p i)) ^ 2 ≤ v p (X k x) := by
        intro W
        have l := hlip (fun i => W (plink p i)) (fun i => X k x (plink p i))
        have e1 : ∀ Q : UVLean.Link L → G, Q (plink p 0) * Q (plink p 1) * (Q (plink p 2))⁻¹ *
            (Q (plink p 3))⁻¹ = plaq Q p := fun Q => rfl
        simp only [e1] at l
        set a := Real.sqrt (D.f (plaq W p)) with ha
        set b := Real.sqrt (D.f (plaq (X k x) p)) with hb
        set s := ∑ i, d ((W (plink p i))⁻¹ * X k x (plink p i)) with hs
        have hab : a ≤ b + s := by have := (abs_le.1 l).2; linarith
        have a0 : 0 ≤ a := Real.sqrt_nonneg _
        have a2 : a ^ 2 = D.f (plaq W p) := Real.sq_sqrt (hP.nonneg _)
        have b2 : b ^ 2 = v p (X k x) := Real.sq_sqrt (hP.nonneg _)
        have s2 : s ^ 2 ≤ 4 * ∑ i, d ((W (plink p i))⁻¹ * X k x (plink p i)) ^ 2 := by
          have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
            (f := fun i => d ((W (plink p i))⁻¹ * X k x (plink p i)))
          simpa using this
        nlinarith [mul_le_mul hab hab a0 (a0.trans hab), sq_nonneg (b - s)]
      have hU := half U
      have hV := half V
      have SS : S = ∑ i, d ((U (plink p i))⁻¹ * X k x (plink p i)) ^ 2
          + ∑ i, d ((V (plink p i))⁻¹ * X k x (plink p i)) ^ 2 := by
        rw [hS, ← Finset.sum_add_distrib]
      have low : (D.f (plaq U p) + D.f (plaq V p)) / 4 - 2 * S ≤ v p (X k x) := by
        rw [SS]; linarith
      have e2 : ∏ i : Fin 4, g (plink p i) (x (plink p i)) = Real.exp (4 * c ^ 2 / τ * S) := by
        simp only [hg]
        rw [← Real.exp_sum, hS, Finset.mul_sum]
      rw [e2, hKd, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left low (show 0 ≤ 2 * c ^ 2 / τ by positivity)
      have e3 : 2 * c ^ 2 / τ * ((D.f (plaq U p) + D.f (plaq V p)) / 4 - 2 * S)
          = c ^ 2 / (2 * τ) * (D.f (plaq U p) + D.f (plaq V p)) - 4 * c ^ 2 / τ * S := by ring
      linarith
    have mom : ∀ e, ∫ y, g e y ∂(μ e) ≤ A * Real.exp (4 * B * c ^ 2 / τ * δ e ^ 2) := by
      intro e
      have h := br σ ht j hτ' (U e) (V e) (4 * c ^ 2) hq0 hq k
      rw [hτσ] at h
      have e1 : ∀ y, ρ e y * g e y
          = (chain D σ (U e) (V e) y * Real.exp (4 * c ^ 2 / τ * Y e y)) / pτ e := by
        intro y; simp only [hρ, hg]; ring
      rw [intμ]
      simp only [e1]
      rw [integral_div, div_le_iff₀ (pτ0 e)]
      refine h.trans (le_of_eq ?_)
      have e4 : B * (4 * c ^ 2) * d ((U e)⁻¹ * V e) ^ 2 / τ = 4 * B * c ^ 2 / τ * δ e ^ 2 := by
        simp only [hδ]; ring
      rw [e4]
    have indep : ∫ x, ∏ i : Fin 4, g (plink p i) (x (plink p i)) ∂π
        = ∏ i : Fin 4, ∫ y, g (plink p i) y ∂(μ (plink p i)) := by
      set I : Finset (UVLean.Link L) := Finset.univ.image (plink p) with hI
      set h : UVLean.Link L → (Fin j → G) → ℝ := fun e y => if e ∈ I then g e y else 1 with hh
      have inj : ∀ a ∈ (Finset.univ : Finset (Fin 4)), ∀ b ∈ (Finset.univ : Finset (Fin 4)),
          plink p a = plink p b → a = b := fun a _ b _ h => plink_inj hL p h
      have e1 : ∀ x : UVLean.Link L → Fin j → G,
          ∏ i : Fin 4, g (plink p i) (x (plink p i)) = ∏ e, h e (x e) := by
        intro x
        simp only [hh]
        rw [Finset.prod_ite_mem, Finset.univ_inter, hI, Finset.prod_image inj]
      simp only [e1]
      rw [hπ, integral_fintype_prod_eq_prod h]
      have e2 : ∀ e, ∫ y, h e y ∂(μ e) = if e ∈ I then ∫ y, g e y ∂(μ e) else 1 := by
        intro e
        have := μP e
        by_cases hm : e ∈ I
        · simp only [hh, hm, if_true]
        · simp only [hh, hm, if_false, integral_const, probReal_univ, one_smul]
      simp only [e2]
      rw [Finset.prod_ite_mem, Finset.univ_inter, hI, Finset.prod_image inj]
    have cl : Continuous (fun x => Real.exp (-(2 * c ^ 2 / τ) * v p (X k x))) :=
      (continuous_const.mul (cv p k)).rexp
    have cr : Continuous (fun x : UVLean.Link L → Fin j → G =>
        K * ∏ i : Fin 4, g (plink p i) (x (plink p i))) :=
      continuous_const.mul (continuous_finsetProd _ fun i _ => (cg _).comp (continuous_apply _))
    refine (integral_mono (integral_contG _ cl) (integral_contG _ cr) pt).trans ?_
    rw [integral_const_mul, indep, Zsq]
    have prodle : ∏ i : Fin 4, ∫ y, g (plink p i) y ∂(μ (plink p i))
        ≤ ∏ i : Fin 4, A * Real.exp (4 * B * c ^ 2 / τ * δ (plink p i) ^ 2) :=
      Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun y => (Real.exp_pos _).le)
        (fun i _ => mom _)
    refine (mul_le_mul_of_nonneg_left prodle (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum, Real.exp_add]
    ring
  have second : ∀ p, ∫ x, Real.exp (-φ p x) ^ 2 ∂π ≤ Z p ^ 2 := by
    intro p
    have jen : ∀ x, Real.exp (-φ p x) ^ 2
        ≤ ∑ ab, w ab * Real.exp (-(2 * c ^ 2 / τ) * v p (X (t ab) x)) := by
      intro x
      have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := w)
        (p := fun ab => -(2 * c ^ 2 / τ) * v p (X (t ab) x))
        (fun ab _ => by simp only [hw]; positivity) wsum (fun _ _ => mem_univ _)
      simp only [smul_eq_mul] at h
      refine le_trans (le_of_eq ?_) h
      rw [← Real.exp_nat_mul]
      congr 1
      have e1 : ∑ ab, w ab * (-(2 * c ^ 2 / τ) * v p (X (t ab) x))
          = -(2 * c ^ 2 / τ) * ∑ ab, w ab * v p (X (t ab) x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e1]
      simp only [hφ]
      push_cast; ring
    have cl : Continuous (fun x => Real.exp (-φ p x) ^ 2) := (cφ p).neg.rexp.pow 2
    have ci : ∀ ab, Continuous (fun x => w ab * Real.exp (-(2 * c ^ 2 / τ) * v p (X (t ab) x))) :=
      fun ab => continuous_const.mul (continuous_const.mul (cv p (t ab))).rexp
    refine (integral_mono (integral_contG _ cl)
      (integral_contG _ (continuous_finsetSum _ fun ab _ => ci ab)) jen).trans ?_
    rw [integral_finsetSum _ fun ab _ => integral_contG _ (ci ab)]
    calc ∑ ab, ∫ x, w ab * Real.exp (-(2 * c ^ 2 / τ) * v p (X (t ab) x)) ∂π
        ≤ ∑ ab, w ab * Z p ^ 2 := by
          refine Finset.sum_le_sum fun ab _ => ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (one p (t ab)) (by simp only [hw]; positivity)
      _ = Z p ^ 2 := by rw [← Finset.sum_mul, wsum, one_mul]
  have E : ∫ x, ∏ p, Real.exp (-φ p x) ∂π ≤ ∏ p, Z p := by
    have := μP
    have fin := finner μ f fm fdeg
    rw [← hπ] at fin
    have cpr : Continuous (fun x => ∏ p, Real.exp (-φ p x)) :=
      continuous_finsetProd _ fun p _ => (cφ p).neg.rexp
    have l1 : ∫⁻ x, ∏ p, f p x ∂π = ENNReal.ofReal (∫ x, ∏ p, Real.exp (-φ p x) ∂π) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integral_contG _ cpr)
        (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    have l2 : ∀ p, (∫⁻ x, f p x ^ (2 : ℝ) ∂π) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal (Z p) := by
      intro p
      have c2 : Continuous (fun x => Real.exp (-φ p x) ^ 2) := (cφ p).neg.rexp.pow 2
      have e1 : ∫⁻ x, f p x ^ (2 : ℝ) ∂π = ENNReal.ofReal (∫ x, Real.exp (-φ p x) ^ 2 ∂π) := by
        rw [ofReal_integral_eq_lintegral_ofReal (integral_contG _ c2)
          (Filter.Eventually.of_forall fun x => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        simp only [hf]
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.exp_pos _).le]
      rw [e1]
      refine le_trans (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (second p)) (by norm_num))
        (le_of_eq ?_)
      rw [ENNReal.ofReal_pow (Z0 p), ← ENNReal.rpow_two, sq_rpow_half]
    have := le_trans (l1 ▸ fin) (Finset.prod_le_prod fun p _ => l2 p)
    rw [← ENNReal.ofReal_prod_of_nonneg fun p _ => Z0 p] at this
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun p _ => Z0 p)).1 this
  -- assembly
  have cardS : Fintype.card (Sites L) = L ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have cardL : Fintype.card (UVLean.Link L) = 2 * L ^ 2 := by
    rw [Fintype.card_prod, cardS, Fintype.card_fin, mul_comm]
  have pre : ∏ e, pτ e ≤ (Ce * D.p τ 1) ^ (2 * L ^ 2) * Real.exp (-(1 / (8 * τ)) * ∑ e, δ e ^ 2) := by
    have h1 : ∀ e, pτ e ≤ (Ce * D.p τ 1) * Real.exp (-(1 / (8 * τ)) * δ e ^ 2) := by
      intro e
      refine (he τ hτ hτ4 _).2.trans (le_of_eq ?_)
      congr 2
      simp only [hδ]; ring
    refine (Finset.prod_le_prod₀ (fun e _ => (pτ0 e).le) (fun e _ => h1 e)).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, cardL, ← Real.exp_sum,
      ← Finset.mul_sum]
  have Zprod : ∏ p, Z p = A ^ (2 * L ^ 2) * Real.exp (-(c ^ 2 / (4 * τ)) *
      (∑ p : Sites L, (D.f (plaq U p) + D.f (plaq V p)))
        + 4 * B * c ^ 2 / τ * ∑ e, δ e ^ 2) := by
    simp only [hZ]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, cardS, ← pow_mul, ← Real.exp_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_links (fun e => δ e ^ 2)]
    congr 2
    ring
  have I0 : 0 ≤ ∫ x, ∏ p, Real.exp (-φ p x) ∂π :=
    integral_nonneg fun x => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have p1 : 0 < D.p τ 1 := hK.pos τ hτ 1
  have A0 : 0 ≤ A := by linarith
  rw [kernel]
  refine (mul_le_mul pre E I0 (mul_nonneg (pow_nonneg (mul_nonneg hCe.le p1.le) _)
    (Real.exp_pos _).le)).trans ?_
  rw [Zprod]
  have Cle : (Ce * D.p τ 1) ^ (2 * L ^ 2) * A ^ (2 * L ^ 2) ≤ (max 1 (Ce * A) * D.p τ 1) ^ (2 * L ^ 2) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (mul_nonneg hCe.le p1.le) A0) ?_ _
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) p1.le
  have S0 : 0 ≤ ∑ e, δ e ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have expo : -(1 / (8 * τ)) * ∑ e, δ e ^ 2 + (-(c ^ 2 / (4 * τ)) *
        (∑ p : Sites L, (D.f (plaq U p) + D.f (plaq V p))) + 4 * B * c ^ 2 / τ * ∑ e, δ e ^ 2)
      ≤ -(1 / (16 * τ)) * ∑ e, δ e ^ 2 - c ^ 2 / (4 * τ) *
        ∑ p : Sites L, (D.f (plaq U p) + D.f (plaq V p)) := by
    have h : 4 * B * c ^ 2 / τ * ∑ e, δ e ^ 2 ≤ 1 / 16 / τ * ∑ e, δ e ^ 2 := by
      gcongr
    have e1 : -(1 / (8 * τ)) * ∑ e, δ e ^ 2 + 1 / 16 / τ * ∑ e, δ e ^ 2
        = -(1 / (16 * τ)) * ∑ e, δ e ^ 2 := by ring
    linarith
  calc (Ce * D.p τ 1) ^ (2 * L ^ 2) * Real.exp (-(1 / (8 * τ)) * ∑ e, δ e ^ 2) *
        (A ^ (2 * L ^ 2) * Real.exp (-(c ^ 2 / (4 * τ)) * (∑ p : Sites L, (D.f (plaq U p) + D.f (plaq V p)))
          + 4 * B * c ^ 2 / τ * ∑ e, δ e ^ 2))
      = ((Ce * D.p τ 1) ^ (2 * L ^ 2) * A ^ (2 * L ^ 2)) * Real.exp (-(1 / (8 * τ)) * ∑ e, δ e ^ 2 +
          (-(c ^ 2 / (4 * τ)) * (∑ p : Sites L, (D.f (plaq U p) + D.f (plaq V p)))
            + 4 * B * c ^ 2 / τ * ∑ e, δ e ^ 2)) := by
        rw [Real.exp_add (-(1 / (8 * τ)) * ∑ e, δ e ^ 2)]; ring
    _ ≤ _ := mul_le_mul Cle (Real.exp_le_exp.2 expo) (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) p1.le) _)

end UVLean.Rp

namespace UVLean.Rp
open UVLean.Gauss

theorem lipPlaq_U1 : LipPlaq U1 dist1 := by
  refine lipPlaq_of_norm (A := ℂ) U1 dist1 Circle.coeHom (fun z => Circle.norm_coe z) (fun z => ?_)
    (fun z => norm_sub_one_le_dist1 z)
  show 2 - 2 * (z : ℂ).re = ‖(z : ℂ) - 1‖ ^ 2
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  linear_combination -h

/-- `S3 → ℍ` as a homomorphism. -/
noncomputable def valHom : S3 →* Quaternion ℝ where
  toFun := S3.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem lipPlaq_SU2 : LipPlaq SU2 dist2 := by
  refine lipPlaq_of_norm (A := Quaternion ℝ) SU2 dist2 valHom (fun g => S3.norm_val g) (fun g => ?_)
    (fun g => norm_sub_one_le_dist2 g)
  show 2 - 2 * (S3.val g).re = ‖S3.val g - 1‖ ^ 2
  have h := S3.norm_val g
  have h2 : Quaternion.normSq (S3.val g) = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, h, one_mul]
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
  rw [Quaternion.normSq_def'] at h2 ⊢
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, sub_zero]
  linear_combination -h2

/-- **4a for U(1).** -/
theorem step4a_U1 : Step4a U1 U1k.kernelFacts_U1 U1_plaq dist1 :=
  step4a_gen U1k.kernelFacts_U1 U1_plaq heatFacts_U1
    ⟨2, two_pos, fun t ht _ g => gauss_U1 t ht g⟩ lipPlaq_U1

/-- **4a for SU(2).** -/
theorem step4a_SU2 : Step4a SU2 kernel_SU2 SU2_plaq dist2 := by
  obtain ⟨C, h⟩ := GaussSU2_true
  refine step4a_gen kernel_SU2 SU2_plaq heatFacts_SU2 ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun t ht ht4 g => ?_⟩ lipPlaq_SU2
  exact (h t ht ht4 g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (kernel_SU2.pos _ (by linarith) g).le)

end UVLean.Rp
