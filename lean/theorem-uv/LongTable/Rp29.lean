/- Session C, job C8a: the three statements about `upTo t \ ev t` for `ν₀ ⊗ noise`. No `sorry`. -/
import LongTable.Rp28

open MeasureTheory Set
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt UVLean.Stmt2

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G) (θ : Bool) {tl : Tail} (hd : Head tl)

theorem mem_upTo (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ) (j0 : ℕ)
    (x : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G) :
    x ∈ upTo Lg θ hd q0 g0 qh g1 q g (j0 + 3) ↔
      x ∈ ev Lg θ hd q0 g0 qh g1 q g 0 ∧ x ∈ ev Lg θ hd q0 g0 qh g1 q g 1 ∧
      x ∈ ev Lg θ hd q0 g0 qh g1 q g 2 ∧ ∀ s < j0, x ∈ ev Lg θ hd q0 g0 qh g1 q g (s + 3) := by
  unfold upTo
  simp only [mem_iInter]
  constructor
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), fun s hs => h (s + 3) (by omega)⟩
  · rintro ⟨h0, h1, h2, h3⟩ t ht
    match t with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | s + 3 => exact h3 s (by omega)

theorem mem_upTo_two (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ)
    (x : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G) :
    x ∈ upTo Lg θ hd q0 g0 qh g1 q g 2 ↔
      x ∈ ev Lg θ hd q0 g0 qh g1 q g 0 ∧ x ∈ ev Lg θ hd q0 g0 qh g1 q g 1 := by
  unfold upTo
  simp only [mem_iInter]
  constructor
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega)⟩
  · rintro ⟨h0, h1⟩ t ht
    match t with
    | 0 => exact h0
    | 1 => exact h1

/-- The arithmetic of a factor `p ∈ [0,1]` that both sides carry. -/
theorem factor_le {c p u y K e : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hK : 0 ≤ K)
    (he : 0 ≤ e) (he1 : e ≤ 1) (h : u ≤ K * y ^ e) : c * (u * p) ≤ K * c * (c * (y * p) / c) ^ e := by
  rw [mul_div_cancel_left₀ _ hc.ne', Real.mul_rpow hy hp]
  have pe : p ≤ p ^ e := by
    rcases hp.eq_or_lt with h0 | h0
    · rw [← h0]; exact Real.rpow_nonneg le_rfl _
    · calc p = p ^ (1 : ℝ) := (Real.rpow_one p).symm
        _ ≤ p ^ e := Real.rpow_le_rpow_of_exponent_ge h0 hp1 he1
  calc c * (u * p) ≤ c * (K * y ^ e * p ^ e) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h pe hp (mul_nonneg hK (Real.rpow_nonneg hy _))) hc.le
    _ = K * c * (y ^ e * p ^ e) := by ring

theorem inv_card_le (mc : Fin 3 → ℕ) [∀ i, NeZero (mc i)] :
    1 / (Fintype.card (Cell mc) : ℝ) ≤ 1 := by
  have : (1 : ℝ) ≤ Fintype.card (Cell mc) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero
  exact (div_le_one (by linarith)).2 this

variable (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
  (hfi : ∀ g, D.f g⁻¹ = D.f g) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ)

include hC in
theorem nu0_eq_smul {L Nt : ℕ} [NeZero L] [NeZero Nt] :
    nu0 (L := L) (G := G) D hK hP lam hτ j Nt
      = (nu0 (L := L) (G := G) D hK hP lam hτ j Nt univ) • P0 (L := L) (Nt := Nt) D hK hP lam hτ j := by
  obtain ⟨h0, h1⟩ := nu0_mass (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  unfold P0
  rw [smul_smul, ENNReal.mul_inv_cancel h0 h1, one_smul]

include hC in
/-- Sets of `ν₀ ⊗ noise` in terms of the normalised `ν₀`. -/
theorem real_Pi {L Nt : ℕ} [NeZero L] [NeZero Nt] {n1 : Lat3.Tor} [∀ i, NeZero (n1 i)] (s : Fin 3 → ℝ)
    (g : ℝ) (hs : ∀ μ, 0 < s μ * g ^ 2) (S : Set (Lat3.Conf (n3 L Nt) G × Lat3.Conf n1 G)) :
    ((nu0 (L := L) D hK hP lam hτ j Nt).prod (noiseLaw D n1 s g)).real S
      = (nu0 (L := L) (G := G) D hK hP lam hτ j Nt univ).toReal
        * ((P0 (L := L) (Nt := Nt) D hK hP lam hτ j).prod (noiseLaw D n1 s g)).real S := by
  haveI := P0_prob (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  haveI : IsProbabilityMeasure (noiseLaw D n1 s g) := by
    haveI := noise_prob hK n1 s g hs; unfold noiseLaw; infer_instance
  conv_lhs => rw [nu0_eq_smul D hK hP hC lam hτ j]
  rw [Measure.prod_smul_left, measureReal_ennreal_smul_apply]

include hC in
theorem nu0_toReal_pos {L Nt : ℕ} [NeZero L] [NeZero Nt] :
    0 < (nu0 (L := L) (G := G) D hK hP lam hτ j Nt univ).toReal := by
  obtain ⟨h0, h1⟩ := nu0_mass (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  exact ENNReal.toReal_pos h0 h1

include hC in
theorem real_Pi_univ {L Nt : ℕ} [NeZero L] [NeZero Nt] {n1 : Lat3.Tor} [∀ i, NeZero (n1 i)]
    (s : Fin 3 → ℝ) (g : ℝ) (hs : ∀ μ, 0 < s μ * g ^ 2) :
    ((nu0 (L := L) (G := G) D hK hP lam hτ j Nt).prod (noiseLaw D n1 s g)).real univ
      = (nu0 (L := L) (G := G) D hK hP lam hτ j Nt univ).toReal := by
  haveI := P0_prob (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  haveI : IsProbabilityMeasure (noiseLaw D n1 s g) := by
    haveI := noise_prob hK n1 s g hs; unfold noiseLaw; infer_instance
  rw [real_Pi D hK hP hC lam hτ j s g hs, probReal_univ, mul_one]

include hC hfi in
/-- **C8a, theory I, level `j0 + 1`** (`t = j0 + 3`), with the noise. -/
theorem onelevel_I (hL : LogSym Lg) (s : Fin 3 → ℝ) (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ)
    (hs : ∀ μ, 0 < s μ * g1 ^ 2) (j0 : ℕ) (mc : Fin 3 → ℕ) [∀ i, NeZero (mc i)]
    (hc : ∀ i, tl.m j0 i = 2 * mc i) :
    let Pi := (nu0 (L := hd.L) (G := G) D hK hP lam hτ j hd.Nt).prod (noiseLaw D (tl.m 0) s g1)
    let up := upTo Lg false hd q0 g0 qh g1 q g (j0 + 3)
    Pi.real (up \ ev Lg false hd q0 g0 qh g1 q g (j0 + 3))
      ≤ (Fintype.card (Cell mc) : ℝ) * Pi.real univ
        * (Pi.real (up ∩ {x | field false hd x j0 ∈ AllBad mc (gset Lg (q (j0 + 1)) (g (j0 + 1)))})
            / Pi.real univ) ^ (1 / (Fintype.card (Cell mc) : ℝ)) := by
  intro Pi up
  set M0 := bsize tl j0 0 with hM0d
  have hM0 : ∀ i, tl.m 0 i = M0 * ctor mc i := m_size hc 0 (Nat.zero_le _)
  have hN := hd.h0
  set Θ := thB (G := G) (mc := mc) (L := hd.L) (Nt := hd.Nt) (n1 := tl.m 0) hd.N0 M0 with hΘ
  set sub := subB (G := G) hN hM0 with hsub
  set PBm := PB (G := G) hN D hK hP lam hτ j s g1 with hPB
  haveI : IsProbabilityMeasure PBm := PB_prob hN D hK hP hC lam hτ j s g1 hs
  set W : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G → Lat3.Conf (tl.m 0) G :=
    fun y => Lat3.dec hd.N0 hN y.1 with hW
  -- the fields as functions of `(U, V)`
  set X : (a : ℕ) → Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G → Lat3.Conf (tl.m a) G :=
    fun a y => Nat.rec (motive := fun a => Lat3.Conf (tl.m a) G) y.2
      (fun b V => Lat3.dec (tl.N b) (tl.h b) V) a with hX
  have obsX : ∀ a, a ≤ j0 → Obs Θ sub (bsize tl j0 a) (X a) :=
    fun a ha => obs_chain hc X (fun _ _ => rfl) (obsB_V hN hM0) a ha
  have top : Obs Θ sub 1 (X j0) := by
    have := obsX j0 le_rfl
    rwa [bsize_top] at this
  set S := gset Lg (q (j0 + 1)) (g (j0 + 1)) with hS
  set Z := {a : G | ‖Lg.Log a‖ ≤ qh * g1} with hZ
  set A : Set (Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G) :=
    {y | (∀ z I, Lat3.hol y.1 z I ∈ gset Lg q0 g0) ∧ (∀ z I, Lat3.hol (W y) z I ∈ gset Lg qh g1)
      ∧ (∀ l, (W y l)⁻¹ * y.2 l ∈ Z)
      ∧ ∀ a : Fin j0, ∀ z I, Lat3.hol (X a y) z I ∈ gset Lg (q (a + 1)) (g (a + 1))} with hA
  set Gd : Cell mc → Set (Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G) := fun c =>
    {y | ∀ z I, blockPlaq (hd.N0 * M0) c z I → Lat3.hol y.1 z I ∈ gset Lg q0 g0}
    ∩ {y | ∀ z I, blockPlaq M0 c z I → Lat3.hol (W y) z I ∈ gset Lg qh g1}
    ∩ {y | ∀ l : Lat3.Link (tl.m 0), blockLink M0 c l → (W y l)⁻¹ * y.2 l ∈ Z}
    ∩ ⋂ a : Fin j0, {y | ∀ z I, blockPlaq (bsize tl j0 a) c z I →
        Lat3.hol (X a y) z I ∈ gset Lg (q (a + 1)) (g (a + 1))} with hGd
  have locG : Local Θ sub Gd :=
    (((local_good (obsB_U hN hM0) (invariant_gset Lg _ _)).inter _ _
      (local_good (obsB_W hN hM0) (invariant_gset Lg _ _))).inter _ _
      (local_noise hN hM0 (invariant_logball Lg hL _))).inter _ _
      (Local.iInter _ _ fun a : Fin j0 => local_good (obsX a a.2.le) (invariant_gset Lg _ _))
  have bound := block_bound (P := PBm) (chessB hN hM0 D hK hP hC hfi lam hτ j s g1 hs) top
    (invariant_gset Lg (q (j0 + 1)) (g (j0 + 1))) locG A
    (fun y hy c => by
      obtain ⟨h1, h2, h3, h4⟩ := hy
      refine ⟨⟨⟨fun z I _ => h1 z I, fun z I _ => h2 z I⟩, fun l _ => h3 l⟩, ?_⟩
      exact mem_iInter.2 fun a z I _ => h4 a z I)
    (fun y hy => by
      refine ⟨fun z I => ?_, fun z I => ?_, fun l => ?_, fun a z I => ?_⟩
      · obtain ⟨c, hc'⟩ := plaq_in_block (mc := mc) (fine_size hN hM0) z I
        exact (hy c).1.1.1 z I hc'
      · obtain ⟨c, hc'⟩ := plaq_in_block (mc := mc) hM0 z I
        exact (hy c).1.1.2 z I hc'
      · obtain ⟨c, hc'⟩ := link_in_block (mc := mc) hM0 l
        exact (hy c).1.2 l hc'
      · obtain ⟨c, hc'⟩ := plaq_in_block (mc := mc) (obsX a a.2.le).size z I
        exact mem_iInter.1 (hy c).2 a z I hc')
  -- back to `(U, ζ)`
  have eW : ∀ x, W (Phi hN x) = Lat3.dec hd.N0 hN x.1 := fun _ => rfl
  have eζ : ∀ x : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G, ∀ l,
      (W (Phi hN x) l)⁻¹ * (Phi hN x).2 l = x.2 l := fun x l => by
    show (Lat3.dec hd.N0 hN x.1 l)⁻¹ * (Lat3.dec hd.N0 hN x.1 l * x.2 l) = x.2 l
    rw [inv_mul_cancel_left]
  have eX : ∀ x a, X a (Phi hN x) = field false hd x a := by
    intro x a
    induction a with
    | zero => rfl
    | succ a ih =>
      show Lat3.dec (tl.N a) (tl.h a) (X a (Phi hN x)) = Lat3.dec (tl.N a) (tl.h a) (field false hd x a)
      rw [ih]
  have eA : Phi hN ⁻¹' A = up := by
    ext x
    rw [mem_preimage, show up = upTo Lg false hd q0 g0 qh g1 q g (j0 + 3) from rfl, mem_upTo]
    constructor
    · rintro ⟨h0, h2, h1, h3⟩
      refine ⟨h0, fun l => ?_, h2, fun a ha => ?_⟩
      · have := h1 l
        rwa [eζ] at this
      · have := h3 ⟨a, ha⟩
        rw [eX] at this
        exact this
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨h0, h2, fun l => ?_, fun a => ?_⟩
      · rw [eζ]; exact h1 l
      · rw [eX]; exact h3 a a.2
  have eTop : Phi hN ⁻¹' (A ∩ {y | ∃ z I, Lat3.hol (X j0 y) z I ∉ S})
      = up \ ev Lg false hd q0 g0 qh g1 q g (j0 + 3) := by
    rw [preimage_inter, eA, Set.sdiff_eq]
    congr 1
    ext x
    simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, eX]
    show _ ↔ ¬ ∀ z I, Lat3.hol (field false hd x j0) z I ∈ S
    simp only [not_forall]
  have eBad : Phi hN ⁻¹' (A ∩ {y | X j0 y ∈ AllBad mc S})
      = up ∩ {x | field false hd x j0 ∈ AllBad mc S} := by
    rw [preimage_inter, eA]
    congr 1
    ext x
    simp only [mem_preimage, mem_setOf_eq, eX]
  have tr : ∀ T : Set (Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G), MeasurableSet T →
      Pi.real (Phi hN ⁻¹' T)
        = (nu0 (L := hd.L) (G := G) D hK hP lam hτ j hd.Nt univ).toReal * PBm.real T := by
    intro T hT
    rw [show Pi = (nu0 (L := hd.L) (G := G) D hK hP lam hτ j hd.Nt).prod (noiseLaw D (tl.m 0) s g1)
      from rfl, real_Pi D hK hP hC lam hτ j s g1 hs, hPB, ← map_Phi hN D hK hP hC lam hτ j s g1 hs,
      map_measureReal_apply (meas_Phi hN) hT]
  have mX : ∀ a, a ≤ j0 → Measurable (X a) := fun a ha => measurable_pi_iff.2 (obsX a ha).meas
  have mW : Measurable W := measurable_pi_iff.2 (obsB_W (mc := mc) hN hM0).meas
  have mD : ∀ (n : Lat3.Tor) [∀ i, NeZero (n i)] (a b : ℝ)
      (F : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G → Lat3.Conf n G), Measurable F →
      MeasurableSet {y | ∀ z I, Lat3.hol (F y) z I ∈ gset Lg a b} := by
    intro n _ a b F mF
    exact (measurableSet_Dgood Lg n a b).preimage mF
  have mA : MeasurableSet A := by
    have m3 : MeasurableSet {y : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G |
        ∀ l, (W y l)⁻¹ * y.2 l ∈ Z} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun l => ((((measurable_pi_apply l).comp mW).inv.mul
        ((measurable_pi_apply l).comp measurable_snd))) (invariant_logball Lg hL _).meas
    have m4 : MeasurableSet {y : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G |
        ∀ a : Fin j0, ∀ z I, Lat3.hol (X a y) z I ∈ gset Lg (q (a + 1)) (g (a + 1))} := by
      rw [setOf_forall]
      exact MeasurableSet.iInter fun a => mD _ _ _ _ (mX a a.2.le)
    exact (mD _ _ _ _ measurable_fst).inter ((mD _ _ _ _ mW).inter (m3.inter m4))
  have mT : MeasurableSet (A ∩ {y | ∃ z I, Lat3.hol (X j0 y) z I ∉ S}) := by
    refine mA.inter ?_
    have e : {y | ∃ z I, Lat3.hol (X j0 y) z I ∉ S}
        = {y | ∀ z I, Lat3.hol (X j0 y) z I ∈ S}ᶜ := by
      ext y; simp only [mem_compl_iff, mem_setOf_eq, not_forall]
    rw [e]
    exact (mD _ _ _ _ (mX j0 le_rfl)).compl
  have mB : MeasurableSet (A ∩ {y | X j0 y ∈ AllBad mc S}) := by
    refine mA.inter (MeasurableSet.preimage ?_ (mX j0 le_rfl))
    unfold AllBad
    simp only [setOf_forall, setOf_exists]
    refine MeasurableSet.iInter fun c => MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun I => ?_
    refine (MeasurableSet.const _).inter ?_
    exact (meas_hol (fun U : Lat3.Conf (tl.m j0) G => U) z I (measurable_pi_apply _)
      (measurable_pi_apply _) (measurable_pi_apply _) (measurable_pi_apply _))
      (invariant_gset Lg _ _).meas.compl
  have c0 := nu0_toReal_pos (L := hd.L) (Nt := hd.Nt) (G := G) D hK hP hC lam hτ j
  have u : Pi.real univ = (nu0 (L := hd.L) (G := G) D hK hP lam hτ j hd.Nt univ).toReal :=
    real_Pi_univ D hK hP hC lam hτ j s g1 hs
  rw [← eTop, ← eBad, tr _ mT, tr _ mB, u, mul_div_cancel_left₀ _ c0.ne',
    mul_comm (Fintype.card (Cell mc) : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left bound c0.le

/-! ### The cases without noise -/

/-- A bound under the normalised `ν₀` gives the bound for `ν₀ ⊗ noise`, for sets `T ×ˢ N`. -/
theorem lift_bound {L Nt : ℕ} [NeZero L] [NeZero Nt] {n1 : Lat3.Tor} [∀ i, NeZero (n1 i)]
    (hC : PlaqConj D) (s : Fin 3 → ℝ) (g : ℝ) (hs : ∀ μ, 0 < s μ * g ^ 2)
    (mc : Fin 3 → ℕ) [∀ i, NeZero (mc i)] (T U : Set (Lat3.Conf (n3 L Nt) G))
    (N : Set (Lat3.Conf n1 G))
    (h : (P0 (L := L) (Nt := Nt) D hK hP lam hτ j).real T ≤ (Fintype.card (Cell mc) : ℝ)
      * (P0 (L := L) (Nt := Nt) D hK hP lam hτ j).real U ^ (1 / (Fintype.card (Cell mc) : ℝ))) :
    let Pi := (nu0 (L := L) (G := G) D hK hP lam hτ j Nt).prod (noiseLaw D n1 s g)
    Pi.real (T ×ˢ N) ≤ (Fintype.card (Cell mc) : ℝ) * Pi.real univ
        * (Pi.real (U ×ˢ N) / Pi.real univ) ^ (1 / (Fintype.card (Cell mc) : ℝ)) := by
  intro Pi
  haveI : IsProbabilityMeasure (noiseLaw D n1 s g) := by
    haveI := noise_prob hK n1 s g hs; unfold noiseLaw; infer_instance
  have c0 := nu0_toReal_pos (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  rw [show Pi = (nu0 (L := L) (G := G) D hK hP lam hτ j Nt).prod (noiseLaw D n1 s g) from rfl,
    real_Pi D hK hP hC lam hτ j s g hs (T ×ˢ N), real_Pi D hK hP hC lam hτ j s g hs (U ×ˢ N),
    real_Pi_univ D hK hP hC lam hτ j s g hs, measureReal_prod_prod, measureReal_prod_prod]
  exact factor_le c0 measureReal_nonneg measureReal_le_one measureReal_nonneg (Nat.cast_nonneg _)
    (by positivity) (inv_card_le mc) h

include hC hfi in
/-- The bound under `ν₀` for an observable `Xt` of the finest configuration on the torus of the cells,
with the good events of finer observables. -/
theorem nu0_block {L Nt : ℕ} [NeZero L] [NeZero Nt] {mc : Fin 3 → ℕ} [∀ i, NeZero (mc i)] {Mf : ℕ}
    (hMf : ∀ i, n3 L Nt i = Mf * ctor mc i) {nt : Lat3.Tor} [∀ i, NeZero (nt i)]
    {Xt : Lat3.Conf (n3 L Nt) G → Lat3.Conf nt G}
    (top : Obs (thA (mc := mc) Mf) (subA hMf) 1 Xt) {S : Set G} (hS : Invariant S)
    {Gd : Cell mc → Set (Lat3.Conf (n3 L Nt) G)} (hG : Local (thA (mc := mc) Mf) (subA hMf) Gd)
    (A : Set (Lat3.Conf (n3 L Nt) G)) (hA1 : ∀ ω ∈ A, ∀ c, ω ∈ Gd c)
    (hA2 : ∀ ω, (∀ c, ω ∈ Gd c) → ω ∈ A) :
    (P0 (L := L) (Nt := Nt) D hK hP lam hτ j).real (A ∩ {ω | ∃ z I, Lat3.hol (Xt ω) z I ∉ S})
      ≤ (Fintype.card (Cell mc) : ℝ)
        * (P0 (L := L) (Nt := Nt) D hK hP lam hτ j).real (A ∩ {ω | Xt ω ∈ AllBad mc S})
          ^ (1 / (Fintype.card (Cell mc) : ℝ)) := by
  haveI := P0_prob (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  exact block_bound (chessA hMf D hK hP hC hfi lam hτ j) top hS hG A hA1 hA2

include hC hfi in
/-- **C8a, theory II, level `j0 + 1`** (`t = j0 + 3`). -/
theorem onelevel_II (s : Fin 3 → ℝ) (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ)
    (hs : ∀ μ, 0 < s μ * g1 ^ 2) (j0 : ℕ) (mc : Fin 3 → ℕ) [∀ i, NeZero (mc i)]
    (hc : ∀ i, tl.m j0 i = 2 * mc i) :
    let Pi := (nu0 (L := hd.L) (G := G) D hK hP lam hτ j hd.Nt).prod (noiseLaw D (tl.m 0) s g1)
    let up := upTo Lg true hd q0 g0 qh g1 q g (j0 + 3)
    Pi.real (up \ ev Lg true hd q0 g0 qh g1 q g (j0 + 3))
      ≤ (Fintype.card (Cell mc) : ℝ) * Pi.real univ
        * (Pi.real (up ∩ {x | field true hd x j0 ∈ AllBad mc (gset Lg (q (j0 + 1)) (g (j0 + 1)))})
            / Pi.real univ) ^ (1 / (Fintype.card (Cell mc) : ℝ)) := by
  intro Pi up
  set M0 := bsize tl j0 0 with hM0d
  have hM0 : ∀ i, tl.m 0 i = M0 * ctor mc i := m_size hc 0 (Nat.zero_le _)
  have hN := hd.h0
  have hMf : ∀ i, n3 hd.L hd.Nt i = (hd.N0 * M0) * ctor mc i := fine_size hN hM0
  set X : (a : ℕ) → Lat3.Conf (n3 hd.L hd.Nt) G → Lat3.Conf (tl.m a) G :=
    fun a U => Nat.rec (motive := fun a => Lat3.Conf (tl.m a) G) (Lat3.dec hd.N0 hN U)
      (fun b V => Lat3.dec (tl.N b) (tl.h b) V) a with hX
  have obsX : ∀ a, a ≤ j0 → Obs (thA (mc := mc) (hd.N0 * M0)) (subA hMf) (bsize tl j0 a) (X a) :=
    fun a ha => obs_chain hc X (fun _ _ => rfl) ((obsA hMf).dec hN hM0) a ha
  have top : Obs (thA (mc := mc) (hd.N0 * M0)) (subA hMf) 1 (X j0) := by
    have := obsX j0 le_rfl
    rwa [bsize_top] at this
  set S := gset Lg (q (j0 + 1)) (g (j0 + 1)) with hS
  set A : Set (Lat3.Conf (n3 hd.L hd.Nt) G) :=
    {U | (∀ z I, Lat3.hol U z I ∈ gset Lg q0 g0)
      ∧ ∀ a : Fin j0, ∀ z I, Lat3.hol (X a U) z I ∈ gset Lg (q (a + 1)) (g (a + 1))} with hA
  set Gd : Cell mc → Set (Lat3.Conf (n3 hd.L hd.Nt) G) := fun c =>
    {U | ∀ z I, blockPlaq (hd.N0 * M0) c z I → Lat3.hol U z I ∈ gset Lg q0 g0}
    ∩ ⋂ a : Fin j0, {U | ∀ z I, blockPlaq (bsize tl j0 a) c z I →
        Lat3.hol (X a U) z I ∈ gset Lg (q (a + 1)) (g (a + 1))} with hGd
  have locG : Local (thA (mc := mc) (hd.N0 * M0)) (subA hMf) Gd :=
    (local_good (obsA hMf) (invariant_gset Lg _ _)).inter _ _
      (Local.iInter _ _ fun a : Fin j0 => local_good (obsX a a.2.le) (invariant_gset Lg _ _))
  have bound := nu0_block D hK hP hC hfi lam hτ j hMf top (invariant_gset Lg (q (j0 + 1)) (g (j0 + 1)))
    locG A
    (fun U hU c => by
      obtain ⟨h1, h2⟩ := hU
      exact ⟨fun z I _ => h1 z I, mem_iInter.2 fun a z I _ => h2 a z I⟩)
    (fun U hU => by
      refine ⟨fun z I => ?_, fun a z I => ?_⟩
      · obtain ⟨c, hc'⟩ := plaq_in_block (mc := mc) hMf z I
        exact (hU c).1 z I hc'
      · obtain ⟨c, hc'⟩ := plaq_in_block (mc := mc) (obsX a a.2.le).size z I
        exact mem_iInter.1 (hU c).2 a z I hc')
  have eX : ∀ (x : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G) a,
      field true hd x a = X a x.1 := by
    intro x a
    induction a with
    | zero => rfl
    | succ a ih =>
      show Lat3.dec (tl.N a) (tl.h a) (field true hd x a) = Lat3.dec (tl.N a) (tl.h a) (X a x.1)
      rw [ih]
  have eA : up = A ×ˢ (univ : Set (Lat3.Conf (tl.m 0) G)) := by
    ext x
    rw [show up = upTo Lg true hd q0 g0 qh g1 q g (j0 + 3) from rfl, mem_upTo, mem_prod]
    simp only [mem_univ, and_true]
    constructor
    · rintro ⟨h0, -, -, h3⟩
      refine ⟨h0, fun a => ?_⟩
      rw [← eX x]
      exact h3 a a.2
    · intro hx
      obtain ⟨h0, h3⟩ := hx
      refine ⟨h0, mem_univ x, mem_univ x, fun a ha => ?_⟩
      show field true hd x a ∈ Lat3.Dgood Lg (tl.m a) (q (a + 1)) (g (a + 1))
      rw [eX x]
      exact h3 ⟨a, ha⟩
  have eTop : up \ ev Lg true hd q0 g0 qh g1 q g (j0 + 3)
      = (A ∩ {U | ∃ z I, Lat3.hol (X j0 U) z I ∉ S}) ×ˢ (univ : Set (Lat3.Conf (tl.m 0) G)) := by
    rw [eA]
    ext x
    have e : x ∈ ev Lg true hd q0 g0 qh g1 q g (j0 + 3) ↔ ∀ z I, Lat3.hol (X j0 x.1) z I ∈ S := by
      show field true hd x j0 ∈ Lat3.Dgood Lg (tl.m j0) (q (j0 + 1)) (g (j0 + 1)) ↔ _
      rw [eX]
      rfl
    simp only [Set.mem_sdiff, mem_prod, mem_inter_iff, mem_univ, and_true, e, mem_setOf_eq, not_forall]
  have eBad : up ∩ {x | field true hd x j0 ∈ AllBad mc S}
      = (A ∩ {U | X j0 U ∈ AllBad mc S}) ×ˢ (univ : Set (Lat3.Conf (tl.m 0) G)) := by
    rw [eA]
    ext x
    simp only [mem_prod, mem_inter_iff, mem_univ, and_true, mem_setOf_eq, eX]
  rw [eTop, eBad]
  exact lift_bound D hK hP lam hτ j hC s g1 hs mc _ _ _ bound

include hC hfi in
/-- **C8a, theory I, level `1` before the noise** (`t = 2`): the noise is integrated out. -/
theorem onelevel_two (s : Fin 3 → ℝ) (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ)
    (hs : ∀ μ, 0 < s μ * g1 ^ 2) (mc : Fin 3 → ℕ) [∀ i, NeZero (mc i)]
    (hc : ∀ i, tl.m 0 i = 2 * mc i) :
    let Pi := (nu0 (L := hd.L) (G := G) D hK hP lam hτ j hd.Nt).prod (noiseLaw D (tl.m 0) s g1)
    let up := upTo Lg false hd q0 g0 qh g1 q g 2
    Pi.real (up \ ev Lg false hd q0 g0 qh g1 q g 2)
      ≤ (Fintype.card (Cell mc) : ℝ) * Pi.real univ
        * (Pi.real (up ∩ {x | Lat3.dec hd.N0 hd.h0 x.1 ∈ AllBad mc (gset Lg qh g1)})
            / Pi.real univ) ^ (1 / (Fintype.card (Cell mc) : ℝ)) := by
  intro Pi up
  have hN := hd.h0
  have hM0 : ∀ i, tl.m 0 i = 1 * ctor mc i := fun i => by rw [one_mul]; exact hc i
  have hMf : ∀ i, n3 hd.L hd.Nt i = (hd.N0 * 1) * ctor mc i := fine_size hN hM0
  have top : Obs (thA (mc := mc) (hd.N0 * 1)) (subA hMf) 1 (fun U => Lat3.dec hd.N0 hN U) :=
    (obsA (G := G) hMf).dec hN hM0
  set A : Set (Lat3.Conf (n3 hd.L hd.Nt) G) := {U | ∀ z I, Lat3.hol U z I ∈ gset Lg q0 g0} with hA
  set Gd : Cell mc → Set (Lat3.Conf (n3 hd.L hd.Nt) G) := fun c =>
    {U | ∀ z I, blockPlaq (hd.N0 * 1) c z I → Lat3.hol U z I ∈ gset Lg q0 g0} with hGd
  have locG : Local (thA (mc := mc) (hd.N0 * 1)) (subA hMf) Gd :=
    local_good (obsA hMf) (invariant_gset Lg _ _)
  have bound := nu0_block D hK hP hC hfi lam hτ j hMf top (invariant_gset Lg qh g1) locG A
    (fun U hU c z I _ => hU z I)
    (fun U hU z I => by
      obtain ⟨c, hc'⟩ := plaq_in_block (mc := mc) hMf z I
      exact hU c z I hc')
  set N : Set (Lat3.Conf (tl.m 0) G) := noiseOK Lg (tl.m 0) qh g1 with hNs
  have eA : up = A ×ˢ N := by
    ext x
    rw [show up = upTo Lg false hd q0 g0 qh g1 q g 2 from rfl, mem_upTo_two, mem_prod]
    rfl
  have eTop : up \ ev Lg false hd q0 g0 qh g1 q g 2
      = (A ∩ {U | ∃ z I, Lat3.hol (Lat3.dec hd.N0 hN U) z I ∉ gset Lg qh g1}) ×ˢ N := by
    rw [eA]
    ext x
    have e : x ∈ ev Lg false hd q0 g0 qh g1 q g 2
        ↔ ∀ z I, Lat3.hol (Lat3.dec hd.N0 hN x.1) z I ∈ gset Lg qh g1 := Iff.rfl
    simp only [Set.mem_sdiff, mem_prod, mem_inter_iff, e, mem_setOf_eq, not_forall]
    tauto
  have eBad : up ∩ {x | Lat3.dec hd.N0 hd.h0 x.1 ∈ AllBad mc (gset Lg qh g1)}
      = (A ∩ {U | Lat3.dec hd.N0 hN U ∈ AllBad mc (gset Lg qh g1)}) ×ˢ N := by
    rw [eA]
    ext x
    simp only [mem_prod, mem_inter_iff, mem_setOf_eq]
    tauto
  rw [eTop, eBad]
  exact lift_bound D hK hP lam hτ j hC s g1 hs mc _ _ _ bound

end UVLean.Rp
