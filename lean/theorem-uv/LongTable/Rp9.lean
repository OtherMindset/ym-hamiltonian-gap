/- Session C, job C3c (assembly) and the statement of C3b + C3c for all three directions. No `sorry`. -/
import LongTable.Rp8

open MeasureTheory

namespace UVLean.Rp
open UVLean.Chain

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

section Inv
variable {L : ℕ} [NeZero L] {h : ℕ} (hn : L = 2 * h)
variable (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ)

theorem path_th2 (i : Fin 2) (k : ZMod L) {j : ℕ} (U V : UVLean.Link L → G)
    (W : Fin j → UVLean.Link L → G) (a : Fin (j + 2)) :
    path (th2 i k U) (th2 i k V) (fun b => th2 i k (W b)) a = th2 i k (path U V W a) := by
  unfold path
  cases a using Fin.cases with
  | zero => simp only [Fin.cons_zero]
  | succ b =>
    simp only [Fin.cons_succ]
    cases b using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast c => simp only [Fin.snoc_castSucc]

include hn in
theorem Bm_th2 (i : Fin 2) (k : ZMod L) (X Y : UVLean.Link L → G) :
    Bm (τ := τ) D i k h (th2 i k X) (th2 i k Y) = Bm (τ := τ) D i k h X Y := by
  unfold Bm
  refine Finset.prod_congr rfl fun e he => ?_
  have hz : Zl i k h e := (Finset.mem_filter.1 he).2
  have e1 : rL i k e = e := by
    unfold rL
    rw [if_neg hz.1, rS_fix i k e.1 hn hz.2]
  have f : decide (e.2 = i) = false := decide_eq_false hz.1
  simp only [th2, e1, f, invIf, Bool.false_eq_true, if_false]

include hn in
theorem kSym_th2 (hC : PlaqConj D) (hfi : ∀ g, D.f g⁻¹ = D.f g) (i : Fin 2) (k : ZMod L)
    (X Y : UVLean.Link L → G) :
    (kSym (L := L) D hK hP lam hτ).ev (th2 i k X, th2 i k Y) = (kSym D hK hP lam hτ).ev (X, Y) := by
  rw [kSym_split hn D hK hP lam hτ hC hfi i k, kSym_split hn D hK hP lam hτ hC hfi i k X Y,
    Bm_th2 hn, th2_th2, th2_th2]
  ring

include hn in
theorem kStepSym_th2 (hC : PlaqConj D) (hfi : ∀ g, D.f g⁻¹ = D.f g) (i : Fin 2) (k : ZMod L)
    (j : ℕ) (U V : UVLean.Link L → G) :
    (kStepSym (L := L) D hK hP lam hτ j).ev (th2 i k U, th2 i k V)
      = (kStepSym D hK hP lam hτ j).ev (U, V) := by
  rw [kStepSym_path, kStepSym_path]
  have hm : MeasurePreserving (fun W : Fin j → UVLean.Link L → G => fun b => th2 i k (W b))
      (Measure.pi fun _ : Fin j => μL L G) (Measure.pi fun _ : Fin j => μL L G) :=
    measurePreserving_pi _ _ fun _ => mp_th2 i k
  have c : Continuous (fun W => pathProd D hK hP lam hτ j (th2 i k U) (th2 i k V) W) :=
    cont_pathProd D hK hP lam hτ j (fun _ => th2 i k U) (fun _ => th2 i k V) id continuous_const
      continuous_const continuous_id
  have e := integral_map (μ := Measure.pi fun _ : Fin j => μL L G) hm.measurable.aemeasurable
    c.aestronglyMeasurable
  rw [hm.map_eq] at e
  rw [e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  show pathProd D hK hP lam hτ j (th2 i k U) (th2 i k V) (fun b => th2 i k (W b)) = _
  unfold pathProd
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [path_th2, path_th2, kSym_th2 hn D hK hP lam hτ hC hfi]

end Inv

/-! ### The spatial planes on the torus `(L, L, N_t)` -/

section Space
variable {L Nt : ℕ} [NeZero L] [NeZero Nt] {h : ℕ} (hn : L = 2 * h)
variable (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ)

/-- What the spatial argument uses about the reflection of direction `i3` of the 3d torus: it is the
2d reflection of direction `i` on every time slice. -/
structure SliceRefl (i3 : Fin 3) (k3 : ZMod (n3 L Nt i3)) (i : Fin 2) (k : ZMod L) (h : ℕ) where
  hn3 : n3 L Nt i3 = 2 * h
  spat_eq : ∀ (U : Lat3.Conf (n3 L Nt) G) t, spat (Th (n := n3 L Nt) i3 k3 U) t = th2 i k (spat U t)
  temp_eq : ∀ (U : Lat3.Conf (n3 L Nt) G) t,
    temp (Th (n := n3 L Nt) i3 k3 U) t = fun x => temp U t (rS i k x)
  pos_spat : ∀ (e : UVLean.Link L) (t : ZMod Nt),
    (linkPos (n := n3 L Nt) i3 k3 h hn3).pos (mk3 L Nt e.1.1 e.1.2 t, e.2.castSucc)
      = (coord i e.1 - k).val
  flip_spat : ∀ (e : UVLean.Link L) (t : ZMod Nt),
    (linkRefl (n := n3 L Nt) i3 k3).flip (mk3 L Nt e.1.1 e.1.2 t, e.2.castSucc) = decide (e.2 = i)
  pos_temp : ∀ (x : Sites L) (t : ZMod Nt),
    (linkPos (n := n3 L Nt) i3 k3 h hn3).pos (mk3 L Nt x.1 x.2 t, 2) = (coord i x - k).val
  flip_temp : ∀ (x : Sites L) (t : ZMod Nt),
    (linkRefl (n := n3 L Nt) i3 k3).flip (mk3 L Nt x.1 x.2 t, 2) = false

variable {i3 : Fin 3} {k3 : ZMod (n3 L Nt i3)} {i : Fin 2} {k : ZMod L}

include hn in
theorem w0_inv_space (hC : PlaqConj D) (hfi : ∀ g, D.f g⁻¹ = D.f g)
    (s : SliceRefl (G := G) (Nt := Nt) i3 k3 i k h) (U : Lat3.Conf (n3 L Nt) G) :
    w0 D hK hP lam hτ j (Th (n := n3 L Nt) i3 k3 U) = w0 D hK hP lam hτ j U := by
  rw [w0_eq_symprod D hK hP hC, w0_eq_symprod D hK hP hC]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [s.spat_eq, s.spat_eq, s.temp_eq, gact_th2, kStepSym_th2 hn D hK hP lam hτ hC hfi]

include hn in
theorem rp_space (hC : PlaqConj D) (hfi : ∀ g, D.f g⁻¹ = D.f g)
    (s : SliceRefl (G := G) (Nt := Nt) i3 k3 i k h) (F : Lat3.Conf (n3 L Nt) G → ℝ)
    (hF : Measurable F) {cF : ℝ} (bF : ∀ U, |F U| ≤ cF) (hs : SideFun (n := n3 L Nt) i3 k3 h s.hn3 F) :
    0 ≤ ∫ U, F U * F (Th (n := n3 L Nt) i3 k3 U) * w0 D hK hP lam hτ j U ∂(Lat3.eta (n3 L Nt) G) := by
  classical
  set r3 := linkRefl (n := n3 L Nt) i3 k3 with hr3
  set p3 := linkPos (n := n3 L Nt) i3 k3 h s.hn3 with hp3
  -- the variables: the links of the 3d torus and the intermediate configurations
  let r : Refl (Lat3.Link (n3 L Nt) ⊕ (ZMod Nt × Fin j × UVLean.Link L)) :=
    { σ := Sum.map r3.σ fun a => (a.1, a.2.1, rL i k a.2.2)
      invol := by
        rintro (l | ⟨t, a, e⟩)
        · exact congrArg Sum.inl (r3.invol l)
        · exact congrArg (fun e => Sum.inr (t, a, e)) (rL_rL i k e)
      flip := Sum.elim r3.flip fun a => decide (a.2.2.2 = i)
      flip_σ := by
        rintro (l | ⟨t, a, e⟩)
        · exact r3.flip_σ l
        · rfl }
  let p : Pos r h :=
    { pos := Sum.elim p3.pos fun a => (coord i a.2.2.1 - k).val
      lt := by
        rintro (l | a)
        · exact p3.lt l
        · show (coord i a.2.2.1 - k).val < 2 * h
          rw [← hn]; exact ZMod.val_lt _
      refl := by
        rintro (l | ⟨t, a, e⟩)
        · exact p3.refl l
        · show (coord i (rL i k e).1 - k).val = if decide (e.2 = i) = true then _ else _
          by_cases hμ : e.2 = i
          · have e1 : (rL i k e).1 = rC i k e.1 := if_pos hμ
            rw [e1, if_pos (decide_eq_true hμ), coord_rC, pos_cell, ← hn]
            rfl
          · have e1 : (rL i k e).1 = rS i k e.1 := if_neg hμ
            rw [e1, if_neg (by simpa using hμ), coord_rS, pos_site, ← hn]
            rfl
      fix := by
        rintro (l | ⟨t, a, e⟩) hf hl
        · exact congrArg Sum.inl (p3.fix l hf hl)
        · have hμ : ¬ e.2 = i := by simpa [r] using hf
          have e1 : rL i k e = e := by
            unfold rL
            rw [if_neg hμ, rS_fix i k e.1 hn hl]
          exact congrArg (fun e => Sum.inr (t, a, e)) e1 }
  let U_ : (Lat3.Link (n3 L Nt) ⊕ (ZMod Nt × Fin j × UVLean.Link L) → G) → Lat3.Conf (n3 L Nt) G :=
    fun X l => X (Sum.inl l)
  let W_ : (Lat3.Link (n3 L Nt) ⊕ (ZMod Nt × Fin j × UVLean.Link L) → G) →
      ZMod Nt → Fin j → UVLean.Link L → G := fun X t a e => X (Sum.inr (t, a, e))
  let Cf : (Lat3.Link (n3 L Nt) ⊕ (ZMod Nt × Fin j × UVLean.Link L) → G) → ZMod Nt →
      Fin (j + 2) → UVLean.Link L → G := fun X t a =>
    path (spat (U_ X) t) (gact (temp (U_ X) t) (spat (U_ X) (t + 1))) (W_ X t) a
  let A : (Lat3.Link (n3 L Nt) ⊕ (ZMod Nt × Fin j × UVLean.Link L) → G) → ℝ := fun X =>
    ∏ t : ZMod Nt, ∏ a : Fin (j + 1), Am (τ := τ) D lam i k h (Cf X t a.castSucc) (Cf X t a.succ)
  let B : (Lat3.Link (n3 L Nt) ⊕ (ZMod Nt × Fin j × UVLean.Link L) → G) → ℝ := fun X =>
    ∏ t : ZMod Nt, ∏ a : Fin (j + 1), Bm (τ := τ) D i k h (Cf X t a.castSucc) (Cf X t a.succ)
  -- reflection of the paths
  have refl_path : ∀ X t a, Cf (r.Θ X) t a = th2 i k (Cf X t a) := by
    intro X t a
    have hU : U_ (r.Θ X) = Th (n := n3 L Nt) i3 k3 (U_ X) := rfl
    have hW : W_ (r.Θ X) t = fun b => th2 i k (W_ X t b) := rfl
    show path (spat (U_ (r.Θ X)) t) (gact (temp (U_ (r.Θ X)) t) (spat (U_ (r.Θ X)) (t + 1)))
      (W_ (r.Θ X) t) a = _
    rw [hU, hW, s.spat_eq, s.spat_eq, s.temp_eq, gact_th2, path_th2]
  -- continuity
  have cU : Continuous U_ := continuous_pi fun l => continuous_apply _
  have cS : ∀ t, Continuous (fun X => spat (U_ X) t) := fun t =>
    continuous_pi fun e => continuous_apply _
  have cT : ∀ t, Continuous (fun X => temp (U_ X) t) := fun t =>
    continuous_pi fun x => continuous_apply _
  have cC : ∀ t a, Continuous (fun X => Cf X t a) := fun t a =>
    cont_path _ _ _ (cS t) (continuous_gact_pair.comp ((cT t).prodMk (cS (t + 1))))
      (continuous_pi fun a => continuous_pi fun e => continuous_apply _) a
  have cp : Continuous (D.p τ) := cont_p_slice D hK hτ
  have cl : ∀ (t a b) (e : UVLean.Link L), Continuous (fun X => D.p τ ((Cf X t a e)⁻¹ * Cf X t b e)) :=
    fun t a b e => cp.comp ((((continuous_apply e).comp (cC t a)).inv).mul
      ((continuous_apply e).comp (cC t b)))
  have cw : ∀ (t a) (x : Sites L),
      Continuous (fun X => Real.exp (-(τ / 2) * lam * D.f (plaq (Cf X t a) x))) := by
    intro t a x
    have c1 : ∀ e : UVLean.Link L, Continuous (fun X => Cf X t a e) := fun e =>
      (continuous_apply e).comp (cC t a)
    have c2 : Continuous (fun X => plaq (Cf X t a) x) := by
      unfold plaq
      exact (((c1 _).mul (c1 _)).mul (c1 _).inv).mul (c1 _).inv
    exact Real.continuous_exp.comp (continuous_const.mul (hP.cont.comp c2))
  have cA : Continuous A := by
    refine continuous_finsetProd _ fun t _ => continuous_finsetProd _ fun a _ => ?_
    exact (continuous_finsetProd _ fun x _ => (cw _ _ x).mul (cw _ _ x)).mul
      (continuous_finsetProd _ fun e _ => cl _ _ _ e)
  have cB : Continuous B :=
    continuous_finsetProd _ fun t _ => continuous_finsetProd _ fun a _ =>
      continuous_finsetProd _ fun e _ => cl _ _ _ e
  -- dependence on the variables
  have dep : ∀ (X Y : _ → G) (t : ZMod Nt) (a : Fin (j + 2)) (e : UVLean.Link L),
      (∀ t, X (Sum.inl (mk3 L Nt e.1.1 e.1.2 t, e.2.castSucc))
        = Y (Sum.inl (mk3 L Nt e.1.1 e.1.2 t, e.2.castSucc))) →
      (∀ t a, X (Sum.inr (t, a, e)) = Y (Sum.inr (t, a, e))) →
      (∀ t, X (Sum.inl (mk3 L Nt e.1.1 e.1.2 t, 2)) = Y (Sum.inl (mk3 L Nt e.1.1 e.1.2 t, 2))) →
      (∀ t, X (Sum.inl (mk3 L Nt (UVLean.shift e.2 e.1).1 (UVLean.shift e.2 e.1).2 t, 2))
        = Y (Sum.inl (mk3 L Nt (UVLean.shift e.2 e.1).1 (UVLean.shift e.2 e.1).2 t, 2))) →
      Cf X t a e = Cf Y t a e := by
    intro X Y t a e h1 h2 h3 h4
    show path _ _ (W_ X t) a e = path _ _ (W_ Y t) a e
    unfold path
    cases a using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact h1 t
    | succ b =>
      simp only [Fin.cons_succ]
      cases b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        show X _ * X _ * (X _)⁻¹ = Y _ * Y _ * (Y _)⁻¹
        rw [h3 t, h1 (t + 1), h4 t]
      | cast c => simp only [Fin.snoc_castSucc]; exact h2 t c
  have depA : OnSide p.split A := by
    intro X Y hXY
    have hc : ∀ v, p.closed v → X v = Y v := fun v hv => hXY v (p.closed_of hv)
    have temp_c : ∀ (x : Sites L) t, (coord i x - k).val ≤ h →
        X (Sum.inl (mk3 L Nt x.1 x.2 t, 2)) = Y (Sum.inl (mk3 L Nt x.1 x.2 t, 2)) := by
      intro x t hx
      refine hc _ ⟨?_, fun hf => ?_⟩
      · show p3.pos _ ≤ h
        rw [s.pos_temp]; exact hx
      · have : r3.flip (mk3 L Nt x.1 x.2 t, 2) = true := hf
        rw [s.flip_temp] at this
        exact absurd this Bool.false_ne_true
    have link_c : ∀ (t a) (e : UVLean.Link L), Cl i k h e → Cf X t a e = Cf Y t a e := by
      intro t a e he
      refine dep X Y t a e (fun t => ?_) (fun t a => ?_)
        (fun t => temp_c _ t (Cl_sites hn i k e he).1) (fun t => temp_c _ t (Cl_sites hn i k e he).2)
      · refine hc _ ⟨?_, fun hf => ?_⟩
        · show p3.pos _ ≤ h
          rw [s.pos_spat]; exact he.1
        · have : r3.flip (mk3 L Nt e.1.1 e.1.2 t, e.2.castSucc) = true := hf
          rw [s.flip_spat] at this
          show p3.pos _ < h
          rw [s.pos_spat]; exact he.2 (of_decide_eq_true this)
      · refine hc _ ⟨he.1, fun hf => ?_⟩
        exact he.2 (of_decide_eq_true hf)
    refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun a _ => ?_
    unfold Am
    congr 1
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hq : Qp i k h x := (Finset.mem_filter.1 hx).2
      obtain ⟨c1, c2, c3, c4⟩ := Cl_plaq hn i k x hq
      have pq : ∀ b, plaq (Cf X t b) x = plaq (Cf Y t b) x := by
        intro b
        unfold plaq
        rw [link_c t b _ c1, link_c t b _ c2, link_c t b _ c3, link_c t b _ c4]
      rw [pq, pq]
    · refine Finset.prod_congr rfl fun e he => ?_
      have hq : Cl i k h e := (Cl_iff i k e).2 (Or.inr (Finset.mem_filter.1 he).2)
      rw [link_c t _ e hq, link_c t _ e hq]
  have depB : OnPlane p.split B := by
    intro X Y hXY
    refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun a _ => ?_
    unfold Bm
    refine Finset.prod_congr rfl fun e he => ?_
    have hz : Zl i k h e := (Finset.mem_filter.1 he).2
    have hsh : coord i (UVLean.shift e.2 e.1) = coord i e.1 := by
      have h1 := hz.1
      revert h1
      obtain ⟨x, μ⟩ := e
      unfold coord UVLean.shift
      fin_cases i <;> fin_cases μ <;> simp
    have temp_z : ∀ (x : Sites L) t, ((coord i x - k).val = 0 ∨ (coord i x - k).val = h) →
        X (Sum.inl (mk3 L Nt x.1 x.2 t, 2)) = Y (Sum.inl (mk3 L Nt x.1 x.2 t, 2)) := by
      intro x t hx
      refine hXY _ ⟨s.flip_temp x t, ?_⟩
      show p3.pos _ = 0 ∨ p3.pos _ = h
      rw [s.pos_temp]; exact hx
    have link_z : ∀ b, Cf X t b e = Cf Y t b e := by
      intro b
      refine dep X Y t b e (fun t => ?_) (fun t a => ?_) (fun t => temp_z _ t hz.2)
        (fun t => temp_z _ t (by rw [hsh]; exact hz.2))
      · refine hXY _ ⟨?_, ?_⟩
        · show r3.flip _ = false
          rw [s.flip_spat]; exact decide_eq_false hz.1
        · show p3.pos _ = 0 ∨ p3.pos _ = h
          rw [s.pos_spat]; exact hz.2
      · exact hXY _ ⟨decide_eq_false hz.1, hz.2⟩
    rw [link_z, link_z]
  have B0 : ∀ X, 0 ≤ B X := fun X =>
    Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun a _ =>
      Finset.prod_nonneg fun e _ => (hK.pos τ hτ _).le
  obtain ⟨cAb, hcA⟩ := isCompact_univ.exists_bound_of_continuousOn (f := A) cA.continuousOn
  obtain ⟨cBb, hcB⟩ := isCompact_univ.exists_bound_of_continuousOn (f := B) cB.continuousOn
  have mF' : Measurable (fun X => F (U_ X)) := hF.comp cU.measurable
  have depF : OnSide p.split (fun X => F (U_ X)) := by
    intro X Y hXY
    refine hs _ _ fun l hl => ?_
    exact hXY _ (p.closed_of (v := Sum.inl l) hl)
  have key := rp_prod (G := G) p.split A B (fun X => F (U_ X)) cA.measurable cB.measurable mF' depB B0
    depA depF (fun X => by rw [← Real.norm_eq_abs]; exact hcA X (Set.mem_univ X))
    (fun X => by rw [← Real.norm_eq_abs]; exact hcB X (Set.mem_univ X)) (fun X => bF _)
  -- back to the integral over the links of the 3d torus
  set H : Lat3.Conf (n3 L Nt) G × (ZMod Nt → Fin j → UVLean.Link L → G) → ℝ := fun q =>
    F q.1 * F (Th (n := n3 L Nt) i3 k3 q.1) * ∏ t : ZMod Nt,
      pathProd D hK hP lam hτ j (spat q.1 t) (gact (temp q.1 t) (spat q.1 (t + 1))) (q.2 t) with hH
  have full : ∀ X, B X * A X * A (r.Θ X) = ∏ t : ZMod Nt,
      pathProd D hK hP lam hτ j (spat (U_ X) t) (gact (temp (U_ X) t) (spat (U_ X) (t + 1)))
        (W_ X t) := by
    intro X
    show _ = ∏ t : ZMod Nt, ∏ a : Fin (j + 1),
      (kSym (L := L) D hK hP lam hτ).ev (Cf X t a.castSucc, Cf X t a.succ)
    simp only [A, B]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [kSym_split hn D hK hP lam hτ hC hfi i k (Cf X t a.castSucc), refl_path, refl_path]
  have mpW : MeasurePreserving
      (fun y : ZMod Nt × Fin j × UVLean.Link L → G => fun t a e => y (t, a, e))
      (Measure.pi fun _ => haarP G) (Measure.pi fun _ : ZMod Nt => Measure.pi fun _ : Fin j => μL L G) := by
    have m1 := mp_curry (G := G) (ZMod Nt) (Fin j × UVLean.Link L)
    have m2 : MeasurePreserving
        (fun z : ZMod Nt → Fin j × UVLean.Link L → G => fun t a e => z t (a, e))
        (Measure.pi fun _ : ZMod Nt => Measure.pi fun _ : Fin j × UVLean.Link L => haarP G)
        (Measure.pi fun _ : ZMod Nt => Measure.pi fun _ : Fin j => μL L G) :=
      measurePreserving_pi _ _ fun _ => mp_curry (G := G) (Fin j) (UVLean.Link L)
    exact m2.comp m1
  have mpM : MeasurePreserving
      (fun X : Lat3.Link (n3 L Nt) ⊕ (ZMod Nt × Fin j × UVLean.Link L) → G => (U_ X, W_ X))
      (Measure.pi fun _ => haarP G) ((Lat3.eta (n3 L Nt) G).prod
        (Measure.pi fun _ : ZMod Nt => Measure.pi fun _ : Fin j => μL L G)) := by
    have m1 := measurePreserving_sumPiEquivProdPi
      (X := fun _ : Lat3.Link (n3 L Nt) ⊕ (ZMod Nt × Fin j × UVLean.Link L) => G) (fun _ => haarP G)
    exact ((MeasurePreserving.id (Lat3.eta (n3 L Nt) G)).prod mpW).comp m1
  have cP : Continuous (fun q : Lat3.Conf (n3 L Nt) G × (ZMod Nt → Fin j → UVLean.Link L → G) =>
      ∏ t : ZMod Nt, pathProd D hK hP lam hτ j (spat q.1 t)
        (gact (temp q.1 t) (spat q.1 (t + 1))) (q.2 t)) := by
    refine continuous_finsetProd _ fun t _ => ?_
    have h1 : ∀ s : ZMod Nt, Continuous (fun q : Lat3.Conf (n3 L Nt) G ×
        (ZMod Nt → Fin j → UVLean.Link L → G) => spat q.1 s) := fun s =>
      continuous_pi fun e => (continuous_apply _).comp continuous_fst
    have h2 : Continuous (fun q : Lat3.Conf (n3 L Nt) G ×
        (ZMod Nt → Fin j → UVLean.Link L → G) => temp q.1 t) :=
      continuous_pi fun e => (continuous_apply _).comp continuous_fst
    exact cont_pathProd D hK hP lam hτ j
      (fun q : Lat3.Conf (n3 L Nt) G × (ZMod Nt → Fin j → UVLean.Link L → G) => spat q.1 t)
      (fun q => gact (temp q.1 t) (spat q.1 (t + 1))) (fun q => q.2 t) (h1 t)
      (continuous_gact_pair.comp (h2.prodMk (h1 (t + 1))))
      ((continuous_apply t).comp continuous_snd)
  haveI : Countable (Lat3.Link (n3 L Nt)) := Finite.to_countable
  haveI : SecondCountableTopology (Lat3.Conf (n3 L Nt) G) :=
    inferInstanceAs (SecondCountableTopology (Lat3.Link (n3 L Nt) → G))
  haveI : BorelSpace (Lat3.Conf (n3 L Nt) G) :=
    inferInstanceAs (BorelSpace (Lat3.Link (n3 L Nt) → G))
  haveI : SecondCountableTopology (ZMod Nt → Fin j → UVLean.Link L → G) := by
    haveI : Countable (UVLean.Link L) := Finite.to_countable
    haveI : SecondCountableTopology (UVLean.Link L → G) := inferInstance
    haveI : SecondCountableTopology (Fin j → UVLean.Link L → G) := inferInstance
    infer_instance
  haveI : BorelSpace (ZMod Nt → Fin j → UVLean.Link L → G) := by
    haveI : Countable (UVLean.Link L) := Finite.to_countable
    haveI : BorelSpace (UVLean.Link L → G) := Pi.borelSpace
    haveI : BorelSpace (Fin j → UVLean.Link L → G) := Pi.borelSpace
    exact Pi.borelSpace
  have mH : Measurable H := by
    refine Measurable.mul (Measurable.mul (hF.comp measurable_fst) ?_) cP.measurable
    exact hF.comp ((r3.mp (G := G)).measurable.comp measurable_fst)
  obtain ⟨cPb, hcP⟩ := isCompact_univ.exists_bound_of_continuousOn cP.continuousOn
  have hcF : 0 ≤ cF := (abs_nonneg _).trans (bF 1)
  have iH : Integrable H ((Lat3.eta (n3 L Nt) G).prod
      (Measure.pi fun _ : ZMod Nt => Measure.pi fun _ : Fin j => μL L G)) := by
    refine Integrable.of_bound mH.aestronglyMeasurable (cF * cF * cPb)
      (Filter.Eventually.of_forall fun q => ?_)
    simp only [hH]
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (bF _) (bF _) (norm_nonneg _) hcF) (hcP q (Set.mem_univ q))
      (norm_nonneg _) (mul_nonneg hcF hcF)
  have e1 : (fun X => F (U_ X) * F (U_ (r.Θ X)) * (B X * A X * A (r.Θ X)))
      = fun X => H (U_ X, W_ X) := by
    funext X
    rw [full X]
    rfl
  rw [e1, ← integral_map mpM.measurable.aemeasurable mH.aestronglyMeasurable, mpM.map_eq,
    integral_prod H iH] at key
  refine key.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
  show ∫ W, H (U, W) ∂(Measure.pi fun _ : ZMod Nt => Measure.pi fun _ : Fin j => μL L G) = _
  simp only [hH]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (fun t (W : Fin j → UVLean.Link L → G) => pathProd D hK hP lam hτ j (spat U t)
      (gact (temp U t) (spat U (t + 1))) W), w0_eq_symprod D hK hP hC]
  congr 1
  exact Finset.prod_congr rfl fun t _ => (kStepSym_path D hK hP lam hτ j _ _).symm

end Space
end UVLean.Rp
