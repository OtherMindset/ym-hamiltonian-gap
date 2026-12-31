/- Session C, job C8a: the space with the noise (`U`, `V = dec N₀ U · ζ`) and the three statements about
`upTo t \ ev t`. No `sorry`. -/
import LongTable.Rp27

open MeasureTheory Set
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt UVLean.Stmt2

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-! ### The good sets -/

variable (Lg : Lat3.LieData G)

/-- The good plaquette values at threshold `q g`. -/
def gset (q g : ℝ) : Set G := {h | Lg.dist1 h < 1 / 4 ∧ ‖Lat3.Fhol Lg h‖ ≤ q * g}

theorem mem_Dgood_iff (n : Lat3.Tor) (q g : ℝ) (U : Lat3.Conf n G) :
    U ∈ Lat3.Dgood Lg n q g ↔ ∀ z I, Lat3.hol U z I ∈ gset Lg q g := Iff.rfl

theorem norm_Fhol_conj (g h : G) : ‖Lat3.Fhol Lg (h * g * h⁻¹)‖ = ‖Lat3.Fhol Lg g‖ := by
  unfold Lat3.Fhol
  rw [Lg.dist1_conj]
  split_ifs with hg
  · rw [Lg.Log_conj g h hg, LinearIsometryEquiv.norm_map]
  · rfl

theorem norm_Fhol_inv (g : G) : ‖Lat3.Fhol Lg g⁻¹‖ = ‖Lat3.Fhol Lg g‖ := by
  unfold Lat3.Fhol
  rw [Lg.dist1_inv]
  split_ifs with hg
  · rw [Lg.Log_inv g hg, norm_neg]
  · rfl

theorem meas_Fhol : Measurable (Lat3.Fhol Lg) := by
  classical
  unfold Lat3.Fhol
  exact Measurable.ite (measurableSet_lt Lg.dist1_cont.measurable measurable_const) Lg.Log_meas
    measurable_const

theorem invariant_gset (q g : ℝ) : Invariant (gset Lg q g) where
  meas := (measurableSet_lt Lg.dist1_cont.measurable measurable_const).inter
    (measurableSet_le (meas_Fhol Lg).norm measurable_const)
  conj a h := by simp only [gset, mem_setOf_eq, Lg.dist1_conj, norm_Fhol_conj]
  inv a := by simp only [gset, mem_setOf_eq, Lg.dist1_inv, norm_Fhol_inv]

/-- `‖Log ·‖` does not see conjugation or inversion, for every group element (on the chart this follows
from the axioms of `LieData`; off the chart it is a property of the chosen `Log`). -/
structure LogSym : Prop where
  conj : ∀ g h : G, ‖Lg.Log (h * g * h⁻¹)‖ = ‖Lg.Log g‖
  inv : ∀ g : G, ‖Lg.Log g⁻¹‖ = ‖Lg.Log g‖

theorem invariant_logball (hL : LogSym Lg) (r : ℝ) : Invariant {g : G | ‖Lg.Log g‖ ≤ r} where
  meas := measurableSet_le Lg.Log_meas.norm measurable_const
  conj g h := by simp only [mem_setOf_eq, hL.conj]
  inv g := by simp only [mem_setOf_eq, hL.inv]

theorem logSym_U1 : LogSym Lat3.lieU1 where
  conj g h := by rw [mul_comm h g, mul_assoc, mul_inv_cancel, mul_one]
  inv g := by
    show ‖Complex.arg ((g⁻¹ : Circle) : ℂ)‖ = ‖Complex.arg (g : ℂ)‖
    rw [Circle.coe_inv_eq_conj, Complex.arg_conj]
    split_ifs with h
    · rw [h]
    · exact norm_neg _

theorem logSym_SU2 : LogSym Lat3.lieSU2 where
  conj g h := by
    show ‖Lat3.LieSU2.logq (h * g * h⁻¹)‖ = ‖Lat3.LieSU2.logq g‖
    rw [Lat3.LieSU2.logq_conj, Lat3.LieSU2.norm_cj]
  inv g := by
    show ‖Lat3.LieSU2.logq g⁻¹‖ = ‖Lat3.LieSU2.logq g‖
    rw [Lat3.LieSU2.logq_inv, norm_neg]

/-! ### The tail: block sizes and observables -/

section Chain
variable {tl : Tail} {mc : Fin 3 → ℕ} [∀ i, NeZero (mc i)] {j0 : ℕ}

/-- The block of level `s` seen from level `j0`. -/
def bsize (tl : Tail) (j0 s : ℕ) : ℕ := ∏ a ∈ Finset.Ico s j0, tl.N a

theorem bsize_succ {s : ℕ} (h : s < j0) : bsize tl j0 s = tl.N s * bsize tl j0 (s + 1) :=
  Finset.prod_eq_prod_Ico_succ_bot h _

theorem bsize_top : bsize tl j0 j0 = 1 := by simp [bsize]

theorem m_size (hc : ∀ i, tl.m j0 i = ctor mc i) (s : ℕ) (hs : s ≤ j0) :
    ∀ i, tl.m s i = bsize tl j0 s * ctor mc i := by
  induction hs using Nat.decreasingInduction with
  | self => intro i; rw [bsize_top, one_mul, hc]
  | of_succ k hk ih => intro i; rw [tl.h k i, ih i, bsize_succ hk, mul_assoc]

variable {Ω : Type*} [MeasurableSpace Ω]
  {Θ : (i : Fin 3) → ZMod (ctor mc i) → Ω → Ω} {sub : (i : Fin 3) → ZMod (ctor mc i) → MeasurableSpace Ω}

theorem obs_chain (hc : ∀ i, tl.m j0 i = ctor mc i)
    (X : (s : ℕ) → Ω → Lat3.Conf (tl.m s) G)
    (hX : ∀ s ω, X (s + 1) ω = Lat3.dec (tl.N s) (tl.h s) (X s ω))
    (h0 : Obs Θ sub (bsize tl j0 0) (X 0)) (s : ℕ) (hs : s ≤ j0) : Obs Θ sub (bsize tl j0 s) (X s) := by
  induction s with
  | zero => exact h0
  | succ s ih =>
    have h := ih (Nat.le_of_succ_le hs)
    rw [bsize_succ hs] at h
    rw [funext (hX s)]
    exact h.dec (tl.h s) (m_size hc (s + 1) hs)

end Chain

/-! ### The space with the noise -/

section SpaceB
variable {L Nt : ℕ} [NeZero L] [NeZero Nt] {mc : Fin 3 → ℕ} [∀ i, NeZero (mc i)]
  {n1 : Lat3.Tor} [∀ i, NeZero (n1 i)] {N0 M0 : ℕ} (hN : ∀ i, n3 L Nt i = N0 * n1 i)
  (hM0 : ∀ i, n1 i = M0 * ctor mc i)

include hN hM0 in
theorem fine_size : ∀ i, n3 L Nt i = (N0 * M0) * ctor mc i := fun i => by
  rw [hN i, hM0 i, mul_assoc]

def thB (N0 M0 : ℕ) (i : Fin 3) (k : ZMod (ctor mc i))
    (x : Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G) : Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G :=
  (thA (N0 * M0) i k x.1, Th (n := n1) i (emb1 (n := ctor mc) (n' := n1) M0 i k) x.2)

def reB (i : Fin 3) (k : ZMod (ctor mc i)) (x : Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G) :=
  (reA (G := G) (fine_size hN hM0) i k x.1,
    (fun l : {l // (linkPos (n := n1) i (emb1 (n := ctor mc) (n' := n1) M0 i k) (M0 * mc i)
      (half_size hM0 i)).closed l} => x.2 l.1))

def subB (i : Fin 3) (k : ZMod (ctor mc i)) : MeasurableSpace (Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G) :=
  MeasurableSpace.comap (reB hN hM0 i k) inferInstance

theorem meas_reB (i : Fin 3) (k : ZMod (ctor mc i)) : Measurable (reB (G := G) hN hM0 i k) :=
  ((meas_restr _ _ _ _).comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun l => (measurable_pi_apply l.1).comp measurable_snd)

theorem obsB_U : Obs (thB (G := G) (mc := mc) (L := L) (Nt := Nt) (n1 := n1) N0 M0) (subB hN hM0) (N0 * M0)
    (fun x => x.1) where
  size := fine_size hN hM0
  meas l := (measurable_pi_apply l).comp measurable_fst
  equiv _ _ _ := rfl
  side i k _ l hl := by
    have h1 : Measurable[subB (G := G) hN hM0 i k] (reB hN hM0 i k) := comap_measurable _
    exact (measurable_pi_apply (⟨l, hl⟩ :
      {l // (linkPos (n := n3 L Nt) i (emb1 (n := ctor mc) (n' := n3 L Nt) (N0 * M0) i k)
        ((N0 * M0) * mc i) (half_size (fine_size hN hM0) i)).closed l})).comp (measurable_fst.comp h1)

theorem obsB_V : Obs (thB (G := G) (mc := mc) (L := L) (Nt := Nt) (n1 := n1) N0 M0) (subB hN hM0) M0
    (fun x => x.2) where
  size := hM0
  meas l := (measurable_pi_apply l).comp measurable_snd
  equiv _ _ _ := rfl
  side i k _ l hl := by
    have h1 : Measurable[subB (G := G) hN hM0 i k] (reB hN hM0 i k) := comap_measurable _
    exact (measurable_pi_apply (⟨l, hl⟩ :
      {l // (linkPos (n := n1) i (emb1 (n := ctor mc) (n' := n1) M0 i k) (M0 * mc i)
        (half_size hM0 i)).closed l})).comp (measurable_snd.comp h1)

theorem obsB_W : Obs (thB (G := G) (mc := mc) (L := L) (Nt := Nt) (n1 := n1) N0 M0) (subB hN hM0) M0
    (fun x => Lat3.dec N0 hN x.1) :=
  (obsB_U hN hM0).dec hN hM0

/-- "All noise links of the block are in `Z`", `ζ_b = (dec N₀ U)_b⁻¹ V_b`, is block-local. -/
theorem local_noise {Z : Set G} (hZ : Invariant Z) :
    Local (thB (G := G) (mc := mc) (L := L) (Nt := Nt) (n1 := n1) N0 M0) (subB hN hM0)
      (fun c => {x | ∀ l : Lat3.Link n1, blockLink M0 c l →
        (Lat3.dec N0 hN x.1 l)⁻¹ * x.2 l ∈ Z}) where
  meas c := by
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => ?_
    exact (((obsB_W hN hM0).meas l).inv.mul ((obsB_V hN hM0).meas l)) hZ.meas
  side i k c hs := by
    simp only [setOf_forall]
    refine @MeasurableSet.iInter _ _ (subB hN hM0 i k) _ _ fun l =>
      @MeasurableSet.iInter _ _ (subB hN hM0 i k) _ _ fun hl => ?_
    have cl := blockLink_closed hM0 i k c hs (half_size hM0 i) l hl
    have mW := (obsB_W (G := G) hN hM0).side i k (half_size hM0 i) l cl
    have mV := (obsB_V (G := G) hN hM0).side i k (half_size hM0 i) l cl
    letI : MeasurableSpace (Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G) := subB hN hM0 i k
    exact (mW.inv.mul mV) hZ.meas
  preimage i k c := by
    set k' := emb1 (n := ctor mc) (n' := n1) M0 i k with hk
    have pt : ∀ (x : Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G) (l : Lat3.Link n1),
        (Lat3.dec N0 hN (thB (mc := mc) N0 M0 i k x).1 l)⁻¹ * (thB (mc := mc) N0 M0 i k x).2 l ∈ Z ↔
          (Lat3.dec N0 hN x.1 ((linkRefl i k').σ l))⁻¹ * x.2 ((linkRefl i k').σ l) ∈ Z := by
      intro x l
      have e : Lat3.dec N0 hN (thB (mc := mc) N0 M0 i k x).1 = Th i k' (Lat3.dec N0 hN x.1) :=
        (obsB_W hN hM0).equiv i k x
      rw [e]
      show (invIf ((linkRefl i k').flip l) (Lat3.dec N0 hN x.1 ((linkRefl i k').σ l)))⁻¹
        * invIf ((linkRefl i k').flip l) (x.2 ((linkRefl i k').σ l)) ∈ Z ↔ _
      generalize Lat3.dec N0 hN x.1 ((linkRefl i k').σ l) = a
      generalize x.2 ((linkRefl i k').σ l) = b
      cases (linkRefl i k').flip l
      · rfl
      · simp only [invIf, if_true, inv_inv]
        have e : a * b⁻¹ = a * (a⁻¹ * b)⁻¹ * a⁻¹ := by group
        rw [e, hZ.conj, hZ.inv]
    ext x
    simp only [mem_preimage, mem_setOf_eq, pt]
    constructor
    · intro H l hl
      have b : blockLink M0 c ((linkRefl i k').σ l) := (blockLink_refl hM0 i k c l).2 hl
      have := H _ b
      rwa [(linkRefl i k').invol l] at this
    · intro H l hl
      refine H _ ((blockLink_refl hM0 i k (rfl_ i k c) l).2 ?_)
      rwa [rfl_rfl]

variable (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
  (hfi : ∀ g, D.f g⁻¹ = D.f g) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ)
  (s : Fin 3 → ℝ) (g : ℝ) (hs : ∀ μ, 0 < s μ * g ^ 2)

/-- The density of `V` given `U`. -/
noncomputable def densB (x : Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ b : Lat3.Link n1, nf D s g (Lat3.dec N0 hN x.1) x.2 b)

/-- The law of `(U, V)`. -/
noncomputable def PB : Measure (Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G) :=
  ((P0 (L := L) (Nt := Nt) D hK hP lam hτ j).prod (Lat3.eta n1 G)).withDensity (densB hN D s g)

/-- `(U, ζ) ↦ (U, dec N₀ U · ζ)`. -/
def Phi (x : Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G) : Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G :=
  (x.1, fun b => Lat3.dec N0 hN x.1 b * x.2 b)

theorem meas_Phi : Measurable (Phi (G := G) hN) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun b =>
    ((measurable_pi_apply b).comp ((Lat3.dec_continuous N0 hN).measurable.comp measurable_fst)).mul
      ((measurable_pi_apply b).comp measurable_snd))

include hK hs in
theorem meas_densB : Measurable (densB (G := G) hN D s g) := by
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun b _ => ?_)
  unfold nf
  exact (cont_heat hK (hs _)).measurable.comp
    ((((measurable_pi_apply b).comp ((Lat3.dec_continuous N0 hN).measurable.comp measurable_fst)).inv).mul
      ((measurable_pi_apply b).comp measurable_snd))

include hC hs in
theorem map_Phi :
    Measure.map (Phi hN) ((P0 (L := L) (Nt := Nt) D hK hP lam hτ j).prod (noiseLaw D n1 s g))
      = PB hN D hK hP lam hτ j s g := by
  haveI := P0_prob (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  haveI := noise_prob hK n1 s g hs
  haveI : IsProbabilityMeasure (noiseLaw D n1 s g) := by unfold noiseLaw; infer_instance
  haveI : IsProbabilityMeasure (Lat3.eta n1 G) := by unfold Lat3.eta; infer_instance
  have inv : (Lat3.eta n1 G).IsMulLeftInvariant := by
    unfold Lat3.eta
    exact inferInstanceAs (Measure.IsMulLeftInvariant (Measure.pi fun _ : Lat3.Link n1 => haarP G))
  refine Measure.ext fun A hA => ?_
  have md := meas_densB hN D hK s g hs
  have mi : Measurable (A.indicator (densB (G := G) hN D s g)) := md.indicator hA
  rw [Measure.map_apply (meas_Phi hN) hA, Measure.prod_apply (meas_Phi hN hA), PB,
    withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_prod _ mi.aemeasurable]
  refine lintegral_congr fun U => ?_
  set W := Lat3.dec N0 hN U with hW
  have sA : MeasurableSet {V : Lat3.Conf n1 G | (U, V) ∈ A} := measurable_prodMk_left hA
  have m0 : Measurable (fun ζ : Lat3.Conf n1 G =>
      ENNReal.ofReal (∏ b : Lat3.Link n1, D.p (s b.2 * g ^ 2) (ζ b))) :=
    (continuous_finsetProd _ fun b _ => (cont_heat hK (hs _)).comp
      (continuous_apply b)).measurable.ennreal_ofReal
  have e1 : Prod.mk U ⁻¹' (Phi (G := G) hN ⁻¹' A) = (fun ζ => W * ζ) ⁻¹' {V | (U, V) ∈ A} := rfl
  have mm : Measurable (fun ζ : Lat3.Conf n1 G => W * ζ) := measurable_const_mul W
  rw [e1, noiseLaw_eq hK n1 s g hs, withDensity_apply _ (mm sA), ← lintegral_indicator (mm sA)]
  rw [← lintegral_mul_left_eq_self (μ := Lat3.eta n1 G)
    (fun V => A.indicator (densB (G := G) hN D s g) (U, V)) W]
  refine lintegral_congr fun ζ => ?_
  have d : densB hN D s g (U, W * ζ)
      = ENNReal.ofReal (∏ b : Lat3.Link n1, D.p (s b.2 * g ^ 2) (ζ b)) := by
    unfold densB
    refine congrArg _ (Finset.prod_congr rfl fun b _ => ?_)
    unfold nf
    show D.p _ ((W b)⁻¹ * (W b * ζ b)) = _
    rw [inv_mul_cancel_left]
  by_cases h : (U, W * ζ) ∈ A
  · rw [indicator_of_mem h, d, indicator_of_mem (show ζ ∈ (fun ζ => W * ζ) ⁻¹' {V | (U, V) ∈ A} from h)]
  · rw [indicator_of_notMem h,
      indicator_of_notMem (show ζ ∉ (fun ζ => W * ζ) ⁻¹' {V | (U, V) ∈ A} from h)]

include hC hs in
theorem PB_prob : IsProbabilityMeasure (PB (G := G) (L := L) (Nt := Nt) hN D hK hP lam hτ j s g) := by
  haveI := P0_prob (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  haveI : IsProbabilityMeasure (noiseLaw D n1 s g) := by
    haveI := noise_prob hK n1 s g hs; unfold noiseLaw; infer_instance
  rw [← map_Phi hN D hK hP hC lam hτ j s g hs]
  exact ⟨by rw [Measure.map_apply (meas_Phi hN) MeasurableSet.univ, preimage_univ, measure_univ]⟩

include hC hfi hs hM0 in
theorem thB_mp (i : Fin 3) (k : ZMod (ctor mc i)) :
    MeasurePreserving (thB (G := G) (mc := mc) (L := L) (Nt := Nt) (n1 := n1) N0 M0 i k)
      (PB hN D hK hP lam hτ j s g) (PB hN D hK hP lam hτ j s g) := by
  haveI := P0_prob (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  haveI : IsProbabilityMeasure (Lat3.eta n1 G) := by unfold Lat3.eta; infer_instance
  set k' := emb1 (n := ctor mc) (n' := n1) M0 i k with hk
  have m1 := nu0_mp (L := L) (Nt := Nt) (G := G) D hK hP hC hfi lam hτ j i
    (emb1 (n := ctor mc) (n' := n3 L Nt) (N0 * M0) i k) _ (half_size (fine_size hN hM0) i)
  have m2 : MeasurePreserving (Th (n := n1) i k') (Lat3.eta n1 G) (Lat3.eta n1 G) :=
    (linkRefl (n := n1) i k').mp (G := G)
  refine mp_withDensity (m1.prod m2) _ (meas_densB hN D hK s g hs) fun x => ?_
  unfold densB
  refine congrArg _ ?_
  have e : Lat3.dec N0 hN (Prod.map (Th i (emb1 (n := ctor mc) (n' := n3 L Nt) (N0 * M0) i k))
      (Th i k') x).1 = Th i k' (Lat3.dec N0 hN x.1) := (obsB_W hN hM0).equiv i k x
  rw [e]
  show (∏ b, nf D s g (Th i k' (Lat3.dec N0 hN x.1)) (Th i k' x.2) b) = _
  simp only [nf_Th hK]
  exact Equiv.prod_comp ((linkRefl (n := n1) i k').invol.toPerm _)
    (fun b => nf D s g (Lat3.dec N0 hN x.1) x.2 b)

include hC hfi hs in
/-- The chessboard estimate for every block-local family under the law of `(U, V)`. -/
theorem chessB (E : Cell mc → Set (Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G))
    (hE : Local (thB (mc := mc) N0 M0) (subB hN hM0) E) (c : Cell mc) :
    (PB hN D hK hP lam hτ j s g).real (E c)
      ≤ (PB hN D hK hP lam hτ j s g).real (⋂ c, E c) ^ (1 / (Fintype.card (Cell mc) : ℝ)) := by
  haveI := PB_prob (L := L) (Nt := Nt) (G := G) hN D hK hP hC lam hτ j s g hs
  haveI := P0_prob (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  haveI : IsProbabilityMeasure (noiseLaw D n1 s g) := by
    haveI := noise_prob hK n1 s g hs; unfold noiseLaw; infer_instance
  have H : Chessboard mc (PB (G := G) hN D hK hP lam hτ j s g) E :=
    { Θ := fun i k => thB N0 M0 i k
      preserving := fun i k => thB_mp hN hM0 D hK hP hC hfi lam hτ j s g hs i k
      involutive := fun i k x => Prod.ext (Refl.Θ_Θ _ x.1) (Refl.Θ_Θ _ x.2)
      sub := fun i k => subB hN hM0 i k
      sub_le := fun i k => (meas_reB _ _ _ _).comap_le
      meas := hE.meas
      meas_side := hE.side
      preimage := hE.preimage
      positive := fun i k F hF hb => by
        obtain ⟨B, hB⟩ := hb
        obtain ⟨f, -, hf⟩ := hF.exists_eq_measurable_comp
        have mF : Measurable F := hF.mono (meas_reB _ _ _ _).comap_le le_rfl
        have mT : Measurable (thB (G := G) (mc := mc) (L := L) (Nt := Nt) (n1 := n1) N0 M0 i k) :=
          (thB_mp hN hM0 D hK hP hC hfi lam hτ j s g hs i k).measurable
        have hB' : ∀ x, ‖F x‖ ≤ B := fun x => by rw [Real.norm_eq_abs]; exact hB x
        set H : Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G → ℝ :=
          fun x => F x * F (thB N0 M0 i k x) with hH
        have mH : Measurable H := mF.mul (mF.comp mT)
        have bH : ∀ x, ‖H x‖ ≤ B * B := fun x => by
          rw [hH, norm_mul]
          exact mul_le_mul (hB' _) (hB' _) (norm_nonneg _) ((norm_nonneg _).trans (hB' x))
        have iH : Integrable (fun y => H (Phi hN y))
            ((P0 (L := L) (Nt := Nt) D hK hP lam hτ j).prod (noiseLaw D n1 s g)) :=
          Integrable.of_bound (mH.comp (meas_Phi hN)).aestronglyMeasurable (B * B)
            (Filter.Eventually.of_forall fun y => bH _)
        rw [← map_Phi hN D hK hP hC lam hτ j s g hs,
          integral_map (meas_Phi hN).aemeasurable mH.aestronglyMeasurable, integral_prod _ iH]
        have key := rp_noise D hK hP hC hfi L Nt N0 n1 hN lam τ hτ j s g hs i
          (emb1 (n := ctor mc) (n' := n1) M0 i k) (M0 * mc i) (half_size hM0 i)
          (fun U V => F (U, V)) mF ⟨B, fun U V => hB _⟩
          (fun hn' U U' V V' hU hV => by
            have ek : emb1 (n := n1) (n' := n3 L Nt) N0 i (emb1 (n := ctor mc) (n' := n1) M0 i k)
                = emb1 (n := ctor mc) (n' := n3 L Nt) (N0 * M0) i k := by
              show ((N0 * (emb1 (n := ctor mc) (n' := n1) M0 i k).val : ℕ) : ZMod (n3 L Nt i))
                = (((N0 * M0) * k.val : ℕ) : ZMod (n3 L Nt i))
              rw [emb1_val M0 hM0, mul_assoc]
            have e : reB (G := G) hN hM0 i k (U, V) = reB hN hM0 i k (U', V') := by
              refine Prod.ext (funext fun l => hU l.1 ?_) (funext fun l => hV l.1 l.2)
              rw [ek]
              exact ⟨l.2.1.trans_eq (mul_assoc _ _ _),
                fun hf => (l.2.2 hf).trans_eq (mul_assoc _ _ _)⟩
            show F (U, V) = F (U', V')
            rw [hf]
            exact congrArg f e)
        unfold P0
        rw [integral_smul_measure]
        refine smul_nonneg ENNReal.toReal_nonneg ?_
        unfold nu0
        rw [integral_withDensity_eq_integral_toReal_smul
          (f := fun U : Lat3.Conf (n3 L Nt) G => ENNReal.ofReal (w0 (L := L) D hK hP lam hτ j U))
          (ENNReal.measurable_ofReal.comp (cont_w0 D hK hP lam hτ j).measurable)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine key.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
        simp only [smul_eq_mul]
        rw [ENNReal.toReal_ofReal (w0_nonneg D hK hP lam hτ j U), mul_comm]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
        show _ = H (Phi hN (U, ζ))
        have e : Lat3.dec N0 hN (Th (n := n3 L Nt) i (emb1 (n := n1) (n' := n3 L Nt) N0 i
            (emb1 (n := ctor mc) (n' := n1) M0 i k)) U) = _ := rfl
        have ek : emb1 (n := n1) (n' := n3 L Nt) N0 i (emb1 (n := ctor mc) (n' := n1) M0 i k)
            = emb1 (n := ctor mc) (n' := n3 L Nt) (N0 * M0) i k := by
          show ((N0 * (emb1 (n := ctor mc) (n' := n1) M0 i k).val : ℕ) : ZMod (n3 L Nt i))
            = (((N0 * M0) * k.val : ℕ) : ZMod (n3 L Nt i))
          rw [emb1_val M0 hM0, mul_assoc]
        rw [ek]
        rfl }
  exact chessboard H c

end SpaceB

end UVLean.Rp
