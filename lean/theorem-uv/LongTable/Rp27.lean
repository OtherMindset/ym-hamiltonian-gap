/- Session C, job C8a: the chessboard estimate on path space (theory I with its noise, and `ν₀` alone).
No `sorry`. -/
import LongTable.Rp26

open MeasureTheory Set
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt UVLean.Stmt2

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-! ### Generic facts -/

theorem Local.compl {mc : Fin 3 → ℕ} [∀ i, NeZero (mc i)] {Ω : Type*} [MeasurableSpace Ω]
    {Θ : (i : Fin 3) → ZMod (ctor mc i) → Ω → Ω} {sub : (i : Fin 3) → ZMod (ctor mc i) → MeasurableSpace Ω}
    {E : Cell mc → Set Ω} (h : Local Θ sub E) : Local Θ sub (fun c => (E c)ᶜ) where
  meas c := (h.meas c).compl
  side i k c hs := @MeasurableSet.compl Ω _ (sub i k) (h.side i k c hs)
  preimage i k c := by rw [preimage_compl, h.preimage]

/-- A measure-preserving map that leaves a density unchanged preserves the measure with that density. -/
theorem mp_withDensity {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}
    (h : MeasurePreserving T μ μ) (f : α → ℝ≥0∞) (hf : Measurable f) (inv : ∀ x, f (T x) = f x) :
    MeasurePreserving T (μ.withDensity f) (μ.withDensity f) := by
  refine ⟨h.measurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply h.measurable hA, withDensity_apply _ (h.measurable hA), withDensity_apply _ hA,
    ← h.setLIntegral_comp_preimage hA hf]
  exact setLIntegral_congr_fun (h.measurable hA) fun x _ => (inv x).symm

/-- The union bound and the chessboard estimate. -/
theorem chess_union {mc : Fin 3 → ℕ} [∀ i, NeZero (mc i)] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E' : Cell mc → Set Ω} (h : ∀ c : Cell mc, P.real (E' c)
      ≤ P.real (⋂ c, E' c) ^ (1 / (Fintype.card (Cell mc) : ℝ))) :
    P.real (⋃ c, E' c) ≤ (Fintype.card (Cell mc) : ℝ)
      * P.real (⋂ c, E' c) ^ (1 / (Fintype.card (Cell mc) : ℝ)) := by
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun c _ => h c).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### The one-level bound, abstractly -/

/-- Every cell has a face whose value is outside `S`. -/
def AllBad {n : Lat3.Tor} [∀ i, NeZero (n i)] (mc : Fin 3 → ℕ) [∀ i, NeZero (mc i)] (S : Set G) :
    Set (Lat3.Conf n G) :=
  {V | ∀ c : Cell mc, ∃ z I, blockPlaq 1 c z I ∧ Lat3.hol V z I ∉ S}

section Abstract
variable {mc : Fin 3 → ℕ} [∀ i, NeZero (mc i)] {Ω : Type*} [MeasurableSpace Ω]
  {Θ : (i : Fin 3) → ZMod (ctor mc i) → Ω → Ω} {sub : (i : Fin 3) → ZMod (ctor mc i) → MeasurableSpace Ω}

/-- If `P` has the chessboard property for every block-local family, `A` is "all blocks are in `Gd`",
and `Xt` is an observable of block side `1`, then
`P(A ∩ {some plaquette of Xt outside S}) ≤ # · P(A ∩ {every cell has a face outside S})^{1/#}`. -/
theorem block_bound {P : Measure Ω} [IsProbabilityMeasure P]
    (chess : ∀ E : Cell mc → Set Ω, Local Θ sub E → ∀ c, P.real (E c)
      ≤ P.real (⋂ c, E c) ^ (1 / (Fintype.card (Cell mc) : ℝ)))
    {nt : Lat3.Tor} [∀ i, NeZero (nt i)] {Xt : Ω → Lat3.Conf nt G} (top : Obs Θ sub 1 Xt)
    {S : Set G} (hS : Invariant S) {Gd : Cell mc → Set Ω} (hG : Local Θ sub Gd) (A : Set Ω)
    (hA1 : ∀ ω ∈ A, ∀ c, ω ∈ Gd c) (hA2 : ∀ ω, (∀ c, ω ∈ Gd c) → ω ∈ A) :
    P.real (A ∩ {ω | ∃ z I, Lat3.hol (Xt ω) z I ∉ S})
      ≤ (Fintype.card (Cell mc) : ℝ)
        * P.real (A ∩ {ω | Xt ω ∈ AllBad mc S}) ^ (1 / (Fintype.card (Cell mc) : ℝ)) := by
  set E : Cell mc → Set Ω := fun c =>
    {ω | ∀ z I, blockPlaq 1 c z I → Lat3.hol (Xt ω) z I ∈ S}ᶜ ∩ Gd c with hE
  have loc : Local Θ sub E := (local_good top hS).compl.inter _ _ hG
  have memE : ∀ ω c, ω ∈ E c ↔ (∃ z I, blockPlaq 1 c z I ∧ Lat3.hol (Xt ω) z I ∉ S) ∧ ω ∈ Gd c := by
    intro ω c
    simp only [hE, mem_inter_iff, mem_compl_iff, mem_setOf_eq, not_forall, exists_prop]
  have s1 : A ∩ {ω | ∃ z I, Lat3.hol (Xt ω) z I ∉ S} ⊆ ⋃ c, E c := by
    rintro ω ⟨ha, z, I, hz⟩
    obtain ⟨c, hc⟩ := plaq_in_block (mc := mc) top.size z I
    exact mem_iUnion.2 ⟨c, (memE ω c).2 ⟨⟨z, I, hc, hz⟩, hA1 ω ha c⟩⟩
  have s2 : (⋂ c, E c) ⊆ A ∩ {ω | Xt ω ∈ AllBad mc S} := by
    intro ω h
    rw [mem_iInter] at h
    exact ⟨hA2 ω fun c => ((memE ω c).1 (h c)).2, fun c => ((memE ω c).1 (h c)).1⟩
  refine (measureReal_mono s1).trans ((chess_union (chess E loc)).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg (measureReal_mono s2)
    (by positivity)) (Nat.cast_nonneg _)

end Abstract

/-! ### The two probability spaces -/

section SpaceA
variable {L Nt : ℕ} [NeZero L] [NeZero Nt] {mc : Fin 3 → ℕ} [∀ i, NeZero (mc i)] {Mf : ℕ}
  (hMf : ∀ i, n3 L Nt i = Mf * ctor mc i)

/-- The reflections of the finest torus that belong to the planes of the cells. -/
def thA (Mf : ℕ) (i : Fin 3) (k : ZMod (ctor mc i)) (U : Lat3.Conf (n3 L Nt) G) :
    Lat3.Conf (n3 L Nt) G :=
  Th (n := n3 L Nt) i (emb1 (n := ctor mc) (n' := n3 L Nt) Mf i k) U

/-- The links of the closed side of the finest torus. -/
def reA (i : Fin 3) (k : ZMod (ctor mc i)) (U : Lat3.Conf (n3 L Nt) G) :=
  restr (G := G) i (emb1 (n := ctor mc) (n' := n3 L Nt) Mf i k) (Mf * mc i) (half_size hMf i) U

def subA (i : Fin 3) (k : ZMod (ctor mc i)) : MeasurableSpace (Lat3.Conf (n3 L Nt) G) :=
  MeasurableSpace.comap (reA hMf i k) MeasurableSpace.pi

theorem obsA : Obs (thA (G := G) (L := L) (Nt := Nt) (mc := mc) Mf) (subA hMf) Mf (fun U => U) where
  size := hMf
  meas l := measurable_pi_apply l
  equiv _ _ _ := rfl
  side i k _ l hl := (measurable_pi_apply (⟨l, hl⟩ :
      {l // (linkPos (n := n3 L Nt) i (emb1 (n := ctor mc) (n' := n3 L Nt) Mf i k) (Mf * mc i)
        (half_size hMf i)).closed l})).comp (comap_measurable (reA hMf i k))

variable (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
  (hfi : ∀ g, D.f g⁻¹ = D.f g) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ)

include hC hfi in
theorem nu0_mp (i : Fin 3) (k : ZMod (n3 L Nt i)) (h : ℕ) (hn : n3 L Nt i = 2 * h) :
    MeasurePreserving (Th (n := n3 L Nt) (G := G) i k) (P0 (L := L) (Nt := Nt) D hK hP lam hτ j)
      (P0 (L := L) (Nt := Nt) D hK hP lam hτ j) := by
  have mη : MeasurePreserving (Th (n := n3 L Nt) i k) (Lat3.eta (n3 L Nt) G) (Lat3.eta (n3 L Nt) G) :=
    (linkRefl (n := n3 L Nt) i k).mp (G := G)
  have key : MeasurePreserving (Th (n := n3 L Nt) i k) (nu0 (L := L) (G := G) D hK hP lam hτ j Nt)
      (nu0 (L := L) D hK hP lam hτ j Nt) := by
    unfold nu0
    exact mp_withDensity mη _ (ENNReal.measurable_ofReal.comp (cont_w0 D hK hP lam hτ j).measurable)
      fun U => by rw [w0_refl D hK hP hC hfi lam hτ j i k h hn]
  exact key.smul_measure _

include hC hfi in
/-- The chessboard estimate for every block-local family under `ν₀`. -/
theorem chessA (E : Cell mc → Set (Lat3.Conf (n3 L Nt) G))
    (hE : Local (thA (L := L) (Nt := Nt) Mf) (subA hMf) E) (c : Cell mc) :
    (P0 (L := L) (Nt := Nt) D hK hP lam hτ j).real (E c)
      ≤ (P0 (L := L) (Nt := Nt) D hK hP lam hτ j).real (⋂ c, E c)
        ^ (1 / (Fintype.card (Cell mc) : ℝ)) := by
  haveI := P0_prob (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  have H : Chessboard mc (P0 (L := L) (Nt := Nt) D hK hP lam hτ j) E :=
    { Θ := fun i k => thA (G := G) Mf i k
      preserving := fun i k => nu0_mp D hK hP hC hfi lam hτ j i _ _ (half_size hMf i)
      involutive := fun i k U => Refl.Θ_Θ _ U
      sub := fun i k => subA hMf i k
      sub_le := fun i k => (meas_restr _ _ _ _).comap_le
      meas := hE.meas
      meas_side := hE.side
      preimage := hE.preimage
      positive := fun i k F hF hb => by
        obtain ⟨B, hB⟩ := hb
        obtain ⟨g, -, hg⟩ := hF.exists_eq_measurable_comp
        have hn := half_size hMf i
        have side : SideFun (n := n3 L Nt) i (emb1 (n := ctor mc) (n' := n3 L Nt) Mf i k) (Mf * mc i) hn F := by
          intro U U' hU
          have e : reA (G := G) hMf i k U = reA hMf i k U' := funext fun l => hU l.1 l.2
          rw [hg]
          exact congrArg g e
        have mF : Measurable F := hF.mono (meas_restr _ _ _ _).comap_le le_rfl
        have key := rp_nu0 D hK hP hC hfi lam hτ j i _ _ hn F mF hB side
        unfold P0
        rw [integral_smul_measure]
        refine smul_nonneg ENNReal.toReal_nonneg ?_
        unfold nu0
        rw [integral_withDensity_eq_integral_toReal_smul
          (f := fun U : Lat3.Conf (n3 L Nt) G => ENNReal.ofReal (w0 (L := L) D hK hP lam hτ j U))
          (g := fun U => F U * F (thA (G := G) Mf i k U))
          (ENNReal.measurable_ofReal.comp (cont_w0 D hK hP lam hτ j).measurable)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine key.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
        simp only [smul_eq_mul]
        rw [ENNReal.toReal_ofReal (w0_nonneg D hK hP lam hτ j U), mul_comm]
        rfl }
  exact chessboard H c

end SpaceA

end UVLean.Rp
