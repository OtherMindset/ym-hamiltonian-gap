/- Job Eb1: from the measure to one time step. -/
import LongTable.Sym0
import LongTable.Eb2c
import LongTable.SLModule8
import LongTable.Assembly
import LongTable.QuadBound

open MeasureTheory Set UVLean.Chain
open scoped ENNReal

namespace UVLean.Eb

/-! ### the iterated kernel as one integral -/

section ker
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- the path `U, W₀, …, W_{n−1}, V` -/
def path {n : ℕ} (U : X) (W : Fin n → X) (V : X) : ℕ → X
  | 0 => U
  | k + 1 => if h : k < n then W ⟨k, h⟩ else V

theorem cont_path {n : ℕ} (U V : X) (k : ℕ) : Continuous (fun W : Fin n → X => path U W V k) := by
  cases k with
  | zero => exact continuous_const
  | succ k =>
    show Continuous fun W : Fin n → X => if h : k < n then W ⟨k, h⟩ else V
    split_ifs
    · exact continuous_apply _
    · exact continuous_const

theorem path_snoc {n : ℕ} (U V z : X) (W : Fin n → X) (k : ℕ) (hk : k ≤ n) :
    path U (Fin.snoc (α := fun _ => X) W z) V k = path U W z k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : k < n := by omega
    have h' : k < n + 1 := by omega
    simp only [path, dite_eq_left h, dite_eq_left h']
    exact Fin.snoc_castSucc (α := fun _ => X) z W ⟨k, h⟩

theorem path_snoc_last {n : ℕ} (U V z : X) (W : Fin n → X) :
    path U (Fin.snoc (α := fun _ => X) W z) V (n + 1) = z := by
  simp only [path, dite_eq_left (Nat.lt_succ_self n)]
  exact Fin.snoc_last (α := fun _ => X) z W

theorem path_end {n : ℕ} (U V z : X) (W : Fin n → X) : path U W z n = path U W V n := by
  cases n with
  | zero => rfl
  | succ n => simp only [path, dite_eq_left (Nat.lt_succ_self n)]

theorem path_last {n : ℕ} (U V : X) (W : Fin n → X) : path U W V (n + 1) = V := by
  simp only [path, dite_eq_right (Nat.lt_irrefl n)]

theorem kmul_ev (k : Ker μ) (n : ℕ) : ∀ (b : Ker μ) (U V : X),
    (Ker.kmul k n b).ev (U, V) = ∫ W : Fin n → X,
      (∏ i ∈ Finset.range n, k.ev (path U W V i, path U W V (i + 1)))
        * b.ev (path U W V n, V) ∂(Measure.pi fun _ => μ) := by
  induction n with
  | zero =>
    intro b U V
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ) (fun i => i.elim0), integral_dirac]
    simp [Ker.kmul, path]
  | succ n ih =>
    intro b U V
    show (Ker.kmul k n (k * b)).ev (U, V) = _
    rw [ih]
    have mp := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => X)
      (fun _ => μ) (Fin.last n)).symm
    rw [← mp.integral_comp']
    set F : (Fin (n + 1) → X) → ℝ := fun W =>
      (∏ i ∈ Finset.range (n + 1), k.ev (path U W V i, path U W V (i + 1)))
        * b.ev (path U W V (n + 1), V) with hF
    have cF : Continuous F := by
      refine Continuous.mul (continuous_finsetProd _ fun i _ => ?_) ?_
      · exact k.continuous_ev.comp ((cont_path U V i).prodMk (cont_path U V (i + 1)))
      · exact b.continuous_ev.comp ((cont_path U V (n + 1)).prodMk continuous_const)
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) (Fin.last n)).symm with he
    have es : ∀ p : X × (Fin n → X), e p = Fin.snoc (α := fun _ => X) p.2 p.1 := by
      intro p
      rw [he]
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_last']
    have ce : Continuous fun p : X × (Fin n → X) => F (e p) := by
      refine cF.comp ?_
      have ee : (⇑e) = fun p : X × (Fin n → X) => Fin.snoc (α := fun _ => X) p.2 p.1 := funext es
      show Continuous ⇑e
      rw [ee]
      exact Continuous.finSnoc (A := fun _ => X) continuous_snd continuous_fst
    have int : Integrable (fun p : X × (Fin n → X) => F (e p))
        (μ.prod (Measure.pi fun _ => μ)) :=
      ce.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_prod_symm _ int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    simp only [Ker.ev_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [es, hF]
    rw [Finset.prod_range_succ, path_snoc_last, path_snoc U V z W n le_rfl, path_end U V z W]
    have : ∏ i ∈ Finset.range n, k.ev (path U (Fin.snoc (α := fun _ => X) W z) V i,
          path U (Fin.snoc (α := fun _ => X) W z) V (i + 1))
        = ∏ i ∈ Finset.range n, k.ev (path U W V i, path U W V (i + 1)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [path_snoc U V z W i (by omega), path_snoc U V z W (i + 1) (by omega)]
      congr 1
      refine Prod.ext ?_ ?_
      · cases i with
        | zero => rfl
        | succ i => simp only [path, dite_eq_left (by omega : i < n)]
      · simp only [path, dite_eq_left hi']
    rw [this]
    ring

end ker

/-! ### `1a`, `1b` -/

section step
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L] {D : Gauge G}

/-- the spatial action of one configuration: `Σ_p f(hol_p U)` -/
noncomputable def Vp (D : Gauge G) (U : Link L → G) : ℝ := ∑ x : Sites L, D.f (plaq U x)

/-- **1b.** `k^sym` is the integral over the `S − 1 = j` intermediate configurations. -/
theorem kStepSym_eq (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t)
    (j : ℕ) (U V : Link L → G) :
    (kStepSym (L := L) D hK hP lam ht j).ev (U, V)
      = ∫ W : Fin j → (Link L → G),
          (∏ i ∈ Finset.range (j + 1), qf D t (path U W V i) (path U W V (i + 1)))
            * Real.exp (-t * lam * QuadBound.Sp (j + 1) (fun i => Vp D (path U W V i)))
          ∂(Measure.pi fun _ => μL L G) := by
  unfold kStepSym
  rw [kmul_ev]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  simp only []
  set X := path U W V with hX
  have last : (kSym (L := L) D hK hP lam ht).ev (X j, V)
      = (kSym (L := L) D hK hP lam ht).ev (X j, X (j + 1)) := by
    rw [hX, path_last]
  rw [last, ← Finset.prod_range_succ (fun i => (kSym (L := L) D hK hP lam ht).ev (X i, X (i + 1)))]
  have one : ∀ i, (kSym (L := L) D hK hP lam ht).ev (X i, X (i + 1))
      = qf D t (X i) (X (i + 1))
        * Real.exp (-t * lam * ((Vp D (X i) + Vp D (X (i + 1))) / 2)) := by
    intro i
    rw [ev_kSym]
    unfold wf Vp
    rw [mul_comm (Real.exp _) (qf D t _ _), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [one]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  congr 3
  have h : ∀ (n : ℕ) (g : ℕ → ℝ), ∑ i ∈ Finset.range n, (g i + g (i + 1)) / 2
      = ∑ i ∈ Finset.range (n + 1), g i - (g 0 + g n) / 2 := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ g (n + 1)]
      ring
  rw [h, QuadBound.sp_eq (j + 1) (Nat.succ_pos j)]

/-- **1a.** The half weights telescope around the time circle. -/
theorem w0_eq_prod (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (j : ℕ) {Nt : ℕ} [NeZero Nt] (U : Lat3.Conf (n3 L Nt) G) :
    w0 D hK hP lam hδ j U
      = ∏ t : ZMod Nt, (kStepSym (L := L) D hK hP lam hδ j).ev
          (spat U t, gact (temp U t) (spat U (t + 1))) := by
  have pos : ∀ t : ZMod Nt, 0 < wf D lam (δ / 2) (spat U t) := fun t => Real.exp_pos _
  have rel : ∀ t : ZMod Nt,
      (kStep (L := L) D hK hP lam hδ j).ev (spat U t, gact (temp U t) (spat U (t + 1)))
          * wf D lam (δ / 2) (spat U (t + 1))
        = (kStepSym (L := L) D hK hP lam hδ j).ev (spat U t, gact (temp U t) (spat U (t + 1)))
          * wf D lam (δ / 2) (spat U t) := by
    intro t
    have h := kStep_sym_rel (L := L) D hK hP lam hδ j (spat U t)
      (gact (temp U t) (spat U (t + 1)))
    rw [wf_gact D hC] at h
    rw [h, mul_comm]
  have shift : ∏ t : ZMod Nt, wf D lam (δ / 2) (spat U (t + 1))
      = ∏ t : ZMod Nt, wf D lam (δ / 2) (spat U t) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  have all := Finset.prod_congr rfl (fun t (_ : t ∈ Finset.univ) => rel t)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, shift] at all
  have ne : ∏ t : ZMod Nt, wf D lam (δ / 2) (spat U t) ≠ 0 :=
    (Finset.prod_pos fun t _ => pos t).ne'
  exact mul_right_cancel₀ ne all

/-- Haar invariance: the intermediate configurations can be written `X_i = x_i u_i`
(used in `4b`). -/
theorem shift_integral {n : ℕ} (x : Fin n → (Link L → G))
    (Φ : (Fin n → (Link L → G)) → ℝ) :
    ∫ W, Φ W ∂(Measure.pi fun _ : Fin n => μL L G)
      = ∫ u, Φ (fun i => x i * u i) ∂(Measure.pi fun _ : Fin n => μL L G) := by
  have : (haarP G).IsMulLeftInvariant := by unfold haarP; infer_instance
  have h : ∀ i : Fin n, MeasurePreserving (fun v : Link L → G => x i * v) (μL L G) (μL L G) := by
    intro i
    unfold μL
    exact measurePreserving_pi (fun _ : Link L => haarP G) (fun _ => haarP G)
      (fun e => measurePreserving_mul_left (haarP G) (x i e))
  have mp := measurePreserving_pi (fun _ : Fin n => μL L G) (fun _ => μL L G) h
  have emb : MeasurableEmbedding (fun (u : Fin n → (Link L → G)) i => x i * u i) :=
    (show (Fin n → (Link L → G)) ≃ᵐ (Fin n → (Link L → G)) from
      MeasurableEquiv.mulLeft x).measurableEmbedding
  exact (mp.integral_comp emb Φ).symm

/-- the parameters of the two theories: `λτ² = c²` -/
theorem lam_tau (c l0 : ℝ) (hl : 0 < l0) (j : ℕ) : lam l0 j * tau c l0 j ^ 2 = c ^ 2 := by
  unfold lam tau
  have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4, div_pow, div_pow, Real.sq_sqrt hl.le]
  field_simp

/-- the exponent of 1b in the handoff's form: `δλ Σ' = (c²/τ) avg′`, when `λτ² = c²`, `τ = Sδ` -/
theorem action_eq {S : ℕ} (hS : 0 < S) {δ τ lam c : ℝ} (hδ : 0 < δ) (hτ : τ = S * δ)
    (hl : lam * τ ^ 2 = c ^ 2) (g : ℕ → ℝ) :
    δ * lam * QuadBound.Sp S g = c ^ 2 / τ * ((1 / (S : ℝ)) * QuadBound.Sp S g) := by
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [← hl, hτ]
  field_simp

/-- the sub-step used by `nuZero` is `δ = τ_p / S`, `p` the level of the theory (`N_t = 2^p M₀`) -/
theorem delta_eq (c l0 : ℝ) {M₀ : ℕ} (hM : 0 < M₀) (p S : ℕ) :
    (M₀ * c / Real.sqrt l0) / (((2 ^ p * M₀) * S : ℕ) : ℝ) = tau c l0 p / S := by
  unfold tau
  have : (M₀ : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast
  field_simp

end step

/-! ### `1c`: the bridge in `u` coordinates -/

section bridge
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G}

/-- `u₀ = 1`, `u_1, …, u_n` given, `u_k = 1` afterwards -/
def uext {n : ℕ} (u : Fin n → G) : ℕ → G
  | 0 => 1
  | k + 1 => if h : k < n then u ⟨k, h⟩ else 1

/-- the increments `g_i = u_{i+1} u_i⁻¹` -/
def gof {n : ℕ} (u : Fin n → G) : Fin n → G := fun i => uext u (i + 1) * (uext u i)⁻¹

/-- `g ↦ (u_1, …, u_n)` -/
def Tu {n : ℕ} (g : Fin n → G) : Fin n → G := fun i => U g (i + 1)

theorem uext_Tu {n : ℕ} (g : Fin n → G) (k : ℕ) (hk : k ≤ n) : uext (Tu g) k = U g k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : k < n := by omega
    simp only [uext, dite_eq_left h]
    rfl

theorem gof_Tu {n : ℕ} (g : Fin n → G) : gof (Tu g) = g := by
  funext i
  have hi := i.isLt
  unfold gof
  rw [uext_Tu g _ (by omega), uext_Tu g _ (by omega)]
  show ((if h : (i : ℕ) < n then g ⟨i, h⟩ else 1) * U g i) * (U g i)⁻¹ = g i
  rw [dite_eq_left hi, mul_inv_cancel_right]

theorem meas_uext {n : ℕ} (k : ℕ) : Measurable (fun u : Fin n → G => uext u k) := by
  cases k with
  | zero => exact measurable_const
  | succ k =>
    show Measurable fun u : Fin n → G => if h : k < n then u ⟨k, h⟩ else 1
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const

theorem meas_gof {n : ℕ} : Measurable (gof (G := G) (n := n)) :=
  measurable_pi_iff.2 fun _ => (meas_uext _).mul (meas_uext _).inv

theorem meas_Tu {n : ℕ} : Measurable (Tu (G := G) (n := n)) :=
  measurable_pi_iff.2 fun _ => meas_U _

theorem Tu_snoc {n : ℕ} (g : Fin n → G) (a : G) :
    Tu (Fin.snoc (α := fun _ => G) g a) = Fin.snoc (α := fun _ => G) (Tu g) (a * U g n) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    show (if h : n < n + 1 then _ else 1) * _ = _
    simp only [Fin.val_last]
    rw [dite_eq_left (Nat.lt_succ_self n), U_snoc g a le_rfl]
    congr 1
    exact Fin.snoc_last (α := fun _ => G) a g
  | cast i =>
    rw [Fin.snoc_castSucc]
    exact U_snoc g a i.isLt

theorem mp_Tu (n : ℕ) : MeasurePreserving (Tu (G := G) (n := n))
    (Measure.pi fun _ => haarP G) (Measure.pi fun _ => haarP G) := by
  induction n with
  | zero =>
    have e : Tu (G := G) (n := 0) = id := by
      funext g i; exact i.elim0
    rw [e]; exact MeasurePreserving.id _
  | succ n ih =>
    have mp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => G)
      (fun _ => haarP G) (Fin.last n)
    have skew : MeasurePreserving (fun p : (Fin n → G) × G => (Tu p.1, p.2 * U p.1 n))
        ((Measure.pi fun _ => haarP G).prod (haarP G))
        ((Measure.pi fun _ => haarP G).prod (haarP G)) := by
      refine MeasurePreserving.skew_product (g := fun x a => a * U x n) ih ?_
        (ae_of_all _ fun x => (measurePreserving_mul_right (haarP G) (U x n)).map_eq)
      exact measurable_snd.mul ((meas_U n).comp measurable_fst)
    have sw1 := Measure.measurePreserving_swap (μ := haarP G)
      (ν := Measure.pi fun _ : Fin n => haarP G)
    have sw2 := Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin n => haarP G)
      (ν := haarP G)
    have h := (mp.symm _).comp (sw2.comp (skew.comp (sw1.comp mp)))
    have es : ∀ p : G × (Fin n → G),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => G) (Fin.last n)).symm p
          = Fin.snoc (α := fun _ => G) p.2 p.1 := by
      intro p
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_last']
    convert h using 1
    funext g
    have back : g = Fin.snoc (α := fun _ => G) (Fin.init g) (g (Fin.last n)) :=
      (Fin.snoc_init_self g).symm
    have fwd : MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => G) (Fin.last n) g
        = (g (Fin.last n), Fin.init g) := by
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth_last]
    simp only [Function.comp_apply, fwd, Prod.swap_prod_mk, es]
    rw [← Tu_snoc, ← back]

/-- the free walk has density `∏ p_δ(g_i)` with respect to Haar measure -/
theorem lint_fw (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∀ f : (Fin n → G) → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂(fw D δ n) = ∫⁻ x, (∏ i, pE D δ (x i)) * f x ∂(Measure.pi fun _ => haarP G) := by
  induction n with
  | zero =>
    intro f _
    have : fw D δ 0 = Measure.pi (fun _ : Fin 0 => haarP G) := by
      unfold fw
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [this]
    simp
  | succ n ih =>
    intro f hf
    have mp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => G)
      (fun _ => haarP G) (Fin.last n)
    have es : ∀ p : G × (Fin n → G),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => G) (Fin.last n)).symm p
          = Fin.snoc (α := fun _ => G) p.2 p.1 := by
      intro p
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_last']
    have msn : Measurable fun p : G × (Fin n → G) => Fin.snoc (α := fun _ => G) p.2 p.1 := by
      have e : (fun p : G × (Fin n → G) => Fin.snoc (α := fun _ => G) p.2 p.1)
          = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => G) (Fin.last n)).symm :=
        funext fun p => (es p).symm
      rw [e]; exact MeasurableEquiv.measurable _
    have md : Measurable fun x : Fin (n + 1) → G => (∏ i, pE D δ (x i)) * f x :=
      (Finset.measurable_prod _ fun i _ => (meas_pE hK hδ).comp (measurable_pi_apply i)).mul hf
    have md' : Measurable fun x : Fin n → G => ∏ i, pE D δ (x i) :=
      Finset.measurable_prod _ fun i _ => (meas_pE hK hδ).comp (measurable_pi_apply i)
    have mc := (md.comp (MeasurableEquiv.measurable
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => G) (Fin.last n)).symm)).aemeasurable
      (μ := (haarP G).prod (Measure.pi fun _ : Fin n => haarP G))
    rw [lint_snoc hK hδ hf, ← (mp.symm _).lintegral_comp md]
    refine Eq.trans ?_ (lintegral_prod _ mc).symm
    simp only [Function.comp_apply]
    have inner : Measurable fun a : G => ∫⁻ g, f (Fin.snoc (α := fun _ => G) g a) ∂(fw D δ n) := by
      have := nu_prob hK hδ
      have : IsProbabilityMeasure (fw D δ n) := by unfold fw; infer_instance
      have mu : Measurable (Function.uncurry fun (a : G) (g : Fin n → G) =>
          f (Fin.snoc (α := fun _ => G) g a)) := hf.comp msn
      exact mu.lintegral_prod_right
    rw [lint_nu hK hδ inner]
    refine lintegral_congr fun a => ?_
    have ms : Measurable fun g : Fin n → G => f (Fin.snoc (α := fun _ => G) g a) :=
      hf.comp (msn.comp (measurable_const.prodMk measurable_id))
    rw [ih _ ms, ← lintegral_const_mul]
    · refine lintegral_congr fun g => ?_
      have : ∏ i, pE D δ (Fin.snoc (α := fun _ => G) g a i) = pE D δ a * ∏ i, pE D δ (g i) := by
        rw [Fin.prod_univ_castSucc, mul_comm]
        congr 1
        · rw [Fin.snoc_last]
        · exact Finset.prod_congr rfl fun i _ => by rw [Fin.snoc_castSucc]
      rw [es, this, mul_assoc]
    · exact md'.mul ms

/-- **1c.** The bridge `brE` of job Eb2 is the measure on `(u_1, …, u_n)` with density
`∏_i p_δ(u_i⁻¹ u_{i+1}) / p_{(n+1)δ}(1)`, `u_0 = u_{n+1} = 1`. -/
theorem brE_eq_u (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (φ : (Fin n → G) → ℝ≥0∞)
    (hφ : Measurable φ) :
    brE D δ n φ = (∫⁻ u, φ (gof u)
        * ∏ i ∈ Finset.range (n + 1), pE D δ ((uext u i)⁻¹ * uext u (i + 1))
        ∂(Measure.pi fun _ : Fin n => haarP G)) / pE D ((n + 1) * δ) 1 := by
  unfold brE
  congr 1
  have mU : Measurable fun x : Fin n → G => pE D δ (U x n) := (meas_pE hK hδ).comp (meas_U n)
  rw [lint_fw hK hδ n (fun x => φ x * pE D δ (U x n)) (hφ.mul mU)]
  set H : (Fin n → G) → ℝ≥0∞ := fun u =>
    (∏ i, pE D δ (gof u i)) * (φ (gof u) * pE D δ (uext u n)) with hH
  have mH : Measurable H := by
    refine (Finset.measurable_prod _ fun i _ => ?_).mul ?_
    · exact (meas_pE hK hδ).comp ((measurable_pi_apply i).comp meas_gof)
    · exact (hφ.comp meas_gof).mul ((meas_pE hK hδ).comp (meas_uext n))
  have e1 : ∀ x : Fin n → G, (∏ i, pE D δ (x i)) * (φ x * pE D δ (U x n)) = H (Tu x) := by
    intro x
    simp only [hH, gof_Tu, uext_Tu x n le_rfl]
  rw [lintegral_congr e1, (mp_Tu n).lintegral_comp mH]
  refine lintegral_congr fun u => ?_
  have last : pE D δ (uext u n) = pE D δ ((uext u n)⁻¹ * uext u (n + 1)) := by
    have : uext u (n + 1) = 1 := by simp [uext]
    rw [this, mul_one, pE_inv hK]
  have prod : (∏ i, pE D δ (gof u i))
      = ∏ i ∈ Finset.range n, pE D δ ((uext u i)⁻¹ * uext u (i + 1)) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => pE D δ ((uext u i)⁻¹ * uext u (i + 1)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pE_conj hK δ (gof u i) (uext u i)⁻¹]
    congr 1
    unfold gof
    group
  simp only [hH]
  rw [prod, last, Finset.prod_range_succ]
  ring

/-- the normalisation: `∫ ∏ p_δ(u_i⁻¹u_{i+1}) du = p_τ(1)`, `τ = (n+1)δ` -/
theorem bridge_mass (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∫⁻ u, ∏ i ∈ Finset.range (n + 1), pE D δ ((uext u i)⁻¹ * uext u (i + 1))
        ∂(Measure.pi fun _ : Fin n => haarP G) = pE D ((n + 1) * δ) 1 := by
  have h := brE_eq_u hK hδ n (fun _ => 1) measurable_const
  rw [brE_one hK hδ] at h
  simp only [one_mul] at h
  have t : (0 : ℝ) < (n + 1) * δ := by positivity
  have := (ENNReal.eq_div_iff (pE_ne_zero hK t 1) (pE_ne_top _ _)).1 h
  rw [mul_one] at this
  exact this.symm

end bridge

/-! ### both groups: the hypotheses hold -/

section groups
variable {L : ℕ} [NeZero L] {Nt : ℕ} [NeZero Nt]

theorem one_a_U1 (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) (U : Lat3.Conf (n3 L Nt) Circle) :
    w0 U1 U1k.kernelFacts_U1 U1_plaq lam hδ j U
      = ∏ t : ZMod Nt, (kStepSym (L := L) U1 U1k.kernelFacts_U1 U1_plaq lam hδ j).ev
          (spat U t, gact (temp U t) (spat U (t + 1))) :=
  w0_eq_prod U1k.kernelFacts_U1 U1_plaq U1_plaqConj lam hδ j U

theorem one_a_SU2 (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) (U : Lat3.Conf (n3 L Nt) S3) :
    w0 SU2 SU2k.kernelFacts_SU2 SU2_plaq lam hδ j U
      = ∏ t : ZMod Nt, (kStepSym (L := L) SU2 SU2k.kernelFacts_SU2 SU2_plaq lam hδ j).ev
          (spat U t, gact (temp U t) (spat U (t + 1))) :=
  w0_eq_prod SU2k.kernelFacts_SU2 SU2_plaq SU2_plaqConj lam hδ j U

end groups

end UVLean.Eb
