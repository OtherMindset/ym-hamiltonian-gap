/- Session C, job C3c: reflection positivity of `w₀ η` for the spatial planes. The step kernel is
   unfolded into the integral over the intermediate configurations. No `sorry`. -/
import LongTable.Rp7

open MeasureTheory

namespace UVLean.Rp
open UVLean.Chain

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-! ### The step kernel as an integral over paths -/

section Path
variable {L : ℕ} [NeZero L]
variable (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ)

/-- `U, W₁, …, W_j, V`. -/
def path {j : ℕ} (U V : Link L → G) (W : Fin j → Link L → G) : Fin (j + 2) → Link L → G :=
  Fin.cons U (Fin.snoc W V)

theorem path_cons {j : ℕ} (U V w : Link L → G) (W : Fin j → Link L → G) (a : Fin (j + 2)) :
    path U V (Fin.cons w W : Fin (j + 1) → Link L → G) a.succ = path w V W a := by
  unfold path
  rw [Fin.cons_succ, ← Fin.cons_snoc_eq_snoc_cons]

noncomputable def pathProd (j : ℕ) (U V : Link L → G) (W : Fin j → Link L → G) : ℝ :=
  ∏ a : Fin (j + 1), (kSym (L := L) D hK hP lam hτ).ev (path U V W a.castSucc, path U V W a.succ)

theorem cont_path {X : Type*} [TopologicalSpace X] {j : ℕ} (U V : X → Link L → G)
    (W : X → Fin j → Link L → G) (hU : Continuous U) (hV : Continuous V) (hW : Continuous W)
    (a : Fin (j + 2)) : Continuous (fun x => path (U x) (V x) (W x) a) := by
  unfold path
  cases a using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hU
  | succ b =>
    simp only [Fin.cons_succ]
    cases b using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hV
    | cast c =>
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply c).comp hW

theorem cont_pathProd {X : Type*} [TopologicalSpace X] (j : ℕ) (U V : X → Link L → G)
    (W : X → Fin j → Link L → G) (hU : Continuous U) (hV : Continuous V) (hW : Continuous W) :
    Continuous (fun x => pathProd D hK hP lam hτ j (U x) (V x) (W x)) := by
  unfold pathProd
  refine continuous_finsetProd _ fun a _ => ?_
  exact (Ker.continuous_ev _).comp
    ((cont_path U V W hU hV hW _).prodMk (cont_path U V W hU hV hW _))

theorem kStepSym_path (j : ℕ) (U V : Link L → G) :
    (kStepSym (L := L) D hK hP lam hτ j).ev (U, V)
      = ∫ W, pathProd D hK hP lam hτ j U V W ∂(Measure.pi fun _ : Fin j => μL L G) := by
  rw [kStepSym_pw]
  induction j generalizing U with
  | zero =>
    have e : ∀ W : Fin 0 → Link L → G, pathProd D hK hP lam hτ 0 U V W
        = (kSym (L := L) D hK hP lam hτ).ev (U, V) := by
      intro W
      unfold pathProd
      rw [Fin.prod_univ_one]
      rfl
    simp only [e, integral_const, probReal_univ, one_smul]
    rfl
  | succ j ih =>
    show (kSym (L := L) D hK hP lam hτ * pw (kSym (L := L) D hK hP lam hτ) j).ev (U, V) = _
    rw [Ker.ev_mul]
    have hm := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (j + 1) => Link L → G)
      (fun _ => μL L G) 0).symm
    have c : Continuous (fun W : Fin (j + 1) → Link L → G => pathProd D hK hP lam hτ (j + 1) U V W) :=
      cont_pathProd D hK hP lam hτ (j + 1) (fun _ => U) (fun _ => V) id continuous_const
        continuous_const continuous_id
    have i1 : Integrable (fun W => pathProd D hK hP lam hτ (j + 1) U V W)
        (Measure.pi fun _ : Fin (j + 1) => μL L G) :=
      c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← hm.integral_comp' (g := fun W => pathProd D hK hP lam hτ (j + 1) U V W),
      integral_prod (fun z => pathProd D hK hP lam hτ (j + 1) U V
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => Link L → G) 0).symm z))
        ((hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 i1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only []
    rw [ih w, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    simp only []
    have e : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => Link L → G) 0).symm (w, W)
        = Fin.cons (α := fun _ : Fin (j + 1) => Link L → G) w W := by
      show Fin.insertNth (α := fun _ : Fin (j + 1) => Link L → G) 0 w W
        = Fin.cons (α := fun _ : Fin (j + 1) => Link L → G) w W
      rw [Fin.insertNth_zero']
    rw [e]
    unfold pathProd
    rw [Fin.prod_univ_succ (n := j + 1)]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Fin.succ_castSucc, path_cons, path_cons]

end Path

/-! ### The two-dimensional reflection -/

section Plane
variable {L : ℕ} [NeZero L]

/-- Reflection of sites: coordinate `i ↦ 2k - ·`. -/
def rS (i : Fin 2) (k : ZMod L) (x : Sites L) : Sites L :=
  if i = 0 then (2 * k - x.1, x.2) else (x.1, 2 * k - x.2)

/-- Reflection of cells: coordinate `i ↦ 2k - 1 - ·`. -/
def rC (i : Fin 2) (k : ZMod L) (x : Sites L) : Sites L :=
  if i = 0 then (2 * k - 1 - x.1, x.2) else (x.1, 2 * k - 1 - x.2)

def coord (i : Fin 2) (x : Sites L) : ZMod L := if i = 0 then x.1 else x.2

def rL (i : Fin 2) (k : ZMod L) (e : UVLean.Link L) : UVLean.Link L :=
  (if e.2 = i then rC i k e.1 else rS i k e.1, e.2)

/-- `Θ` on spatial configurations. -/
def th2 (i : Fin 2) (k : ZMod L) (C : UVLean.Link L → G) : UVLean.Link L → G :=
  fun e => invIf (decide (e.2 = i)) (C (rL i k e))

theorem rS_rS (i : Fin 2) (k : ZMod L) (x : Sites L) : rS i k (rS i k x) = x := by
  unfold rS; split_ifs <;> simp

theorem rC_rC (i : Fin 2) (k : ZMod L) (x : Sites L) : rC i k (rC i k x) = x := by
  unfold rC; split_ifs <;> simp

theorem rL_rL (i : Fin 2) (k : ZMod L) (e : UVLean.Link L) : rL i k (rL i k e) = e := by
  obtain ⟨x, μ⟩ := e
  unfold rL
  split_ifs <;> simp [rS_rS, rC_rC]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [T2Space G] [SecondCountableTopology G] in
theorem th2_th2 (i : Fin 2) (k : ZMod L) (C : UVLean.Link L → G) : th2 i k (th2 i k C) = C := by
  funext e
  show invIf (decide (e.2 = i)) (invIf (decide (e.2 = i)) (C (rL i k (rL i k e)))) = C e
  rw [invIf_invIf, rL_rL]

theorem mp_th2 (i : Fin 2) (k : ZMod L) :
    MeasurePreserving (th2 (G := G) i k) (μL L G) (μL L G) := by
  unfold μL
  exact (mp_invPi (G := G) fun e : UVLean.Link L => decide (e.2 = i)).comp
    (mp_reindex (Function.Involutive.toPerm (rL i k) (rL_rL i k)))

theorem cont_th2 (i : Fin 2) (k : ZMod L) : Continuous (th2 (G := G) i k) := by
  refine continuous_pi fun e => ?_
  show Continuous (fun C : UVLean.Link L → G => invIf (decide (e.2 = i)) (C (rL i k e)))
  cases decide (e.2 = i)
  · exact continuous_apply _
  · exact (continuous_apply _).inv

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [T2Space G] [SecondCountableTopology G] in
/-- `Θ` commutes with the gauge action. -/
theorem gact_th2 (i : Fin 2) (k : ZMod L) (g : Sites L → G) (C : UVLean.Link L → G) :
    gact (fun x => g (rS i k x)) (th2 i k C) = th2 i k (gact g C) := by
  funext ⟨⟨x, y⟩, μ⟩
  have e1 : ∀ a b : ZMod L, 2 * k - (a + 1) = 2 * k - 1 - a ∧ 2 * k - 1 - a + 1 = 2 * k - a :=
    fun a _ => ⟨by ring, by ring⟩
  fin_cases i <;> fin_cases μ <;>
    simp [gact, th2, rL, rS, rC, UVLean.shift, invIf, mul_assoc, (e1 x y).1, (e1 x y).2,
      (e1 y x).1, (e1 y x).2]

/-- The plaquette of the reflected configuration is conjugate to the inverse of the reflected one. -/
theorem f_plaq_th2 (D : Gauge G) (hC : PlaqConj D) (hfi : ∀ g, D.f g⁻¹ = D.f g) (i : Fin 2)
    (k : ZMod L) (C : UVLean.Link L → G) (x : Sites L) :
    D.f (plaq (th2 i k C) x) = D.f (plaq C (rC i k x)) := by
  obtain ⟨x, y⟩ := x
  have e1 : ∀ a : ZMod L, 2 * k - (a + 1) = 2 * k - 1 - a := fun a => by ring
  have e2 : ∀ a : ZMod L, 2 * k - a = 2 * k - 1 - a + 1 := fun a => by ring
  have e3 : ∀ a : ZMod L, 2 * k - 1 - (a + 1) + 1 = 2 * k - 1 - a := fun a => by ring
  have key : ∀ a b c d : G, D.f (a⁻¹ * d * c * b⁻¹) = D.f (a * b * c⁻¹ * d⁻¹) := by
    intro a b c d
    have h : a⁻¹ * d * c * b⁻¹ = a⁻¹ * (a * b * c⁻¹ * d⁻¹)⁻¹ * (a⁻¹)⁻¹ := by group
    rw [h, hC, hfi]
  have key' : ∀ a b c d : G, D.f (d * c * b⁻¹ * a⁻¹) = D.f (a * b * c⁻¹ * d⁻¹) := by
    intro a b c d
    have h : d * c * b⁻¹ * a⁻¹ = (a * b * c⁻¹ * d⁻¹)⁻¹ := by group
    rw [h, hfi]
  have conj : ∀ a b : G, D.f (a * b) = D.f (b * a) := by
    intro a b
    have h : a * b = a * (b * a) * a⁻¹ := by group
    rw [h, hC]
  fin_cases i
  · have h1 : plaq (th2 (0 : Fin 2) k C) (x, y)
        = (C ((2 * k - 1 - x, y), 0))⁻¹ * C ((2 * k - 1 - x, y), 1)
          * C ((2 * k - 1 - x, y + 1), 0) * (C ((2 * k - 1 - x + 1, y), 1))⁻¹ := by
      simp [plaq, th2, rL, rS, rC, UVLean.shift, invIf, e1, ← e2]
    have h2 : rC (0 : Fin 2) k (x, y) = (2 * k - 1 - x, y) := by simp [rC]
    show D.f (plaq (th2 (0 : Fin 2) k C) (x, y)) = D.f (plaq C (rC (0 : Fin 2) k (x, y)))
    rw [h1, h2, key]
    simp [plaq, UVLean.shift]
  · have h1 : plaq (th2 (1 : Fin 2) k C) (x, y)
        = C ((x, 2 * k - 1 - y + 1), 0) * (C ((x + 1, 2 * k - 1 - y), 1))⁻¹
          * (C ((x, 2 * k - 1 - y), 0))⁻¹ * C ((x, 2 * k - 1 - y), 1) := by
      simp [plaq, th2, rL, rS, rC, UVLean.shift, invIf, e1, ← e2]
    have h2 : rC (1 : Fin 2) k (x, y) = (x, 2 * k - 1 - y) := by simp [rC]
    show D.f (plaq (th2 (1 : Fin 2) k C) (x, y)) = D.f (plaq C (rC (1 : Fin 2) k (x, y)))
    rw [h1, h2]
    have key'' : ∀ a b c d : G, D.f (c * b⁻¹ * a⁻¹ * d) = D.f (a * b * c⁻¹ * d⁻¹) := by
      intro a b c d
      rw [conj, ← key' a b c d]
      simp only [mul_assoc]
    rw [key'']
    simp [plaq, UVLean.shift]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [T2Space G] [SecondCountableTopology G] in
theorem p_th2 (D : Gauge G) (hsymm : ∀ t g, D.p t g⁻¹ = D.p t g)
    (hconj : ∀ t g h, D.p t (h * g * h⁻¹) = D.p t g) (t : ℝ) (i : Fin 2) (k : ZMod L)
    (C C' : UVLean.Link L → G) (e : UVLean.Link L) :
    D.p t ((th2 i k C e)⁻¹ * th2 i k C' e) = D.p t ((C (rL i k e))⁻¹ * C' (rL i k e)) := by
  unfold th2
  cases decide (e.2 = i)
  · rfl
  · simp only [invIf, if_true, inv_inv]
    set a := C (rL i k e)
    set b := C' (rL i k e)
    have h : a * b⁻¹ = a * (a⁻¹ * b)⁻¹ * a⁻¹ := by group
    rw [h, hconj, hsymm]

/-! #### Positions -/

variable {h : ℕ} (hn : L = 2 * h)

theorem coord_rS (i : Fin 2) (k : ZMod L) (x : Sites L) : coord i (rS i k x) = 2 * k - coord i x := by
  unfold coord rS; split_ifs <;> rfl

theorem coord_rC (i : Fin 2) (k : ZMod L) (x : Sites L) :
    coord i (rC i k x) = 2 * k - 1 - coord i x := by
  unfold coord rC; split_ifs <;> rfl

theorem rS_fix (i : Fin 2) (k : ZMod L) (x : Sites L) (hn : L = 2 * h)
    (hx : (coord i x - k).val = 0 ∨ (coord i x - k).val = h) : rS i k x = x := by
  have := pos_fix hn k _ hx
  unfold coord at this
  unfold rS
  split_ifs with hi
  · rw [if_pos hi] at this; rw [this]
  · rw [if_neg hi] at this; rw [this]

/-- A link of the closed side that starts at `k`. -/
def Cl (i : Fin 2) (k : ZMod L) (h : ℕ) (e : UVLean.Link L) : Prop :=
  (coord i e.1 - k).val ≤ h ∧ (e.2 = i → (coord i e.1 - k).val < h)

/-- A plaquette of the side. -/
def Qp (i : Fin 2) (k : ZMod L) (h : ℕ) (x : Sites L) : Prop := (coord i x - k).val < h

def Zl (i : Fin 2) (k : ZMod L) (h : ℕ) (e : UVLean.Link L) : Prop :=
  e.2 ≠ i ∧ ((coord i e.1 - k).val = 0 ∨ (coord i e.1 - k).val = h)

def Ql (i : Fin 2) (k : ZMod L) (h : ℕ) (e : UVLean.Link L) : Prop :=
  (coord i e.1 - k).val < h ∧ (e.2 ≠ i → 0 < (coord i e.1 - k).val)

instance (i : Fin 2) (k : ZMod L) (h : ℕ) : DecidablePred (Qp (L := L) i k h) :=
  fun x => inferInstanceAs (Decidable ((coord i x - k).val < h))
instance (i : Fin 2) (k : ZMod L) (h : ℕ) : DecidablePred (Zl (L := L) i k h) :=
  fun e => inferInstanceAs (Decidable (e.2 ≠ i ∧ _))
instance (i : Fin 2) (k : ZMod L) (h : ℕ) : DecidablePred (Ql (L := L) i k h) :=
  fun e => inferInstanceAs (Decidable (_ ∧ _))

include hn in
theorem Qp_rC (i : Fin 2) (k : ZMod L) (x : Sites L) : Qp i k h (rC i k x) ↔ ¬ Qp i k h x := by
  unfold Qp
  rw [coord_rC, pos_cell]
  have := ZMod.val_lt (coord i x - k)
  omega

include hn in
/-- The links outside the planes and outside the side are the mirror images of those of the side. -/
theorem Ql_rL (i : Fin 2) (k : ZMod L) (e : UVLean.Link L) :
    Ql i k h (rL i k e) ↔ ¬ Zl i k h e ∧ ¬ Ql i k h e := by
  obtain ⟨x, μ⟩ := e
  unfold Ql Zl
  have := ZMod.val_lt (coord i x - k)
  show ((coord i (if μ = i then rC i k x else rS i k x) - k).val < h ∧
      (μ ≠ i → 0 < (coord i (if μ = i then rC i k x else rS i k x) - k).val)) ↔
    ¬ (μ ≠ i ∧ ((coord i x - k).val = 0 ∨ (coord i x - k).val = h)) ∧
      ¬ ((coord i x - k).val < h ∧ (μ ≠ i → 0 < (coord i x - k).val))
  by_cases hμ : μ = i
  · have a : ¬ μ ≠ i := not_not_intro hμ
    rw [if_pos hμ, coord_rC, pos_cell]
    simp only [a, false_implies, and_true, false_and, not_false_eq_true, true_and]
    omega
  · have a : μ ≠ i := hμ
    rw [if_neg hμ, coord_rS, pos_site]
    simp only [a, ne_eq, not_false_eq_true, true_implies, true_and]
    split_ifs <;> omega

theorem Cl_iff (i : Fin 2) (k : ZMod L) (e : UVLean.Link L) : Cl i k h e ↔ Zl i k h e ∨ Ql i k h e := by
  unfold Cl Zl Ql
  by_cases hμ : e.2 = i
  · simp only [hμ, forall_const, ne_eq, not_true_eq_false, false_and, false_or, false_implies,
      and_true]
    omega
  · simp only [hμ, false_implies, and_true, ne_eq, not_false_eq_true, true_and, forall_const]
    omega

include hn in
/-- The four links of a plaquette of the side are closed. -/
theorem Cl_plaq (i : Fin 2) (k : ZMod L) (x : Sites L) (hx : Qp i k h x) :
    Cl i k h (x, 0) ∧ Cl i k h (UVLean.shift 0 x, 1) ∧ Cl i k h (UVLean.shift 1 x, 0) ∧
      Cl i k h (x, 1) := by
  unfold Qp at hx
  have hs : (coord i x + 1 - k).val = (coord i x - k).val + 1 := pos_succ k _ (by omega)
  unfold Cl
  have h0 : coord i (UVLean.shift 0 x) = if i = 0 then coord i x + 1 else coord i x := by
    unfold coord UVLean.shift; fin_cases i <;> simp
  have h1 : coord i (UVLean.shift 1 x) = if i = 0 then coord i x else coord i x + 1 := by
    unfold coord UVLean.shift; fin_cases i <;> simp
  simp only [h0, h1]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hx hs ⊢ <;>
    simp [hs] <;> omega

include hn in
/-- The two ends of a closed link are in the closed side. -/
theorem Cl_sites (i : Fin 2) (k : ZMod L) (e : UVLean.Link L) (he : Cl i k h e) :
    (coord i e.1 - k).val ≤ h ∧ (coord i (UVLean.shift e.2 e.1) - k).val ≤ h := by
  obtain ⟨x, μ⟩ := e
  refine ⟨he.1, ?_⟩
  by_cases hμ : μ = i
  · have hx := he.2 hμ
    have hs : (coord i x + 1 - k).val = (coord i x - k).val + 1 := pos_succ k _ (by
      change (coord i x - k).val < h at hx; omega)
    have : coord i (UVLean.shift μ x) = coord i x + 1 := by
      subst hμ; unfold coord UVLean.shift; fin_cases μ <;> simp
    show (coord i (UVLean.shift μ x) - k).val ≤ h
    rw [this, hs]
    change (coord i x - k).val < h at hx
    omega
  · have : coord i (UVLean.shift μ x) = coord i x := by
      unfold coord UVLean.shift; fin_cases i <;> fin_cases μ <;> simp at hμ ⊢
    show (coord i (UVLean.shift μ x) - k).val ≤ h
    rw [this]; exact he.1

/-! #### The factorisation of the one-sub-step kernel -/

variable (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ)

/-- The part of `k_sym` on the side. -/
noncomputable def Am (i : Fin 2) (k : ZMod L) (h : ℕ) (X Y : UVLean.Link L → G) : ℝ :=
  (∏ x ∈ Finset.univ.filter (Qp i k h),
      Real.exp (-(τ / 2) * lam * D.f (plaq X x)) * Real.exp (-(τ / 2) * lam * D.f (plaq Y x))) *
    ∏ e ∈ Finset.univ.filter (Ql i k h), D.p τ ((X e)⁻¹ * Y e)

/-- The part of `k_sym` in the planes. -/
noncomputable def Bm (i : Fin 2) (k : ZMod L) (h : ℕ) (X Y : UVLean.Link L → G) : ℝ :=
  ∏ e ∈ Finset.univ.filter (Zl i k h), D.p τ ((X e)⁻¹ * Y e)

theorem wf_prod (t : ℝ) (X : UVLean.Link L → G) :
    wf D lam t X = ∏ x : Sites L, Real.exp (-t * lam * D.f (plaq X x)) := by
  unfold wf
  rw [Finset.mul_sum, Real.exp_sum]

include hn hK hτ in
theorem kSym_split (hC : PlaqConj D) (hfi : ∀ g, D.f g⁻¹ = D.f g) (i : Fin 2) (k : ZMod L)
    (X Y : UVLean.Link L → G) :
    (kSym (L := L) D hK hP lam hτ).ev (X, Y)
      = Bm (τ := τ) D i k h X Y * Am (τ := τ) D lam i k h X Y *
        Am (τ := τ) D lam i k h (th2 i k X) (th2 i k Y) := by
  rw [ev_kSym]
  simp only []
  rw [wf_prod, wf_prod]
  have e1 : (∏ x : Sites L, Real.exp (-(τ / 2) * lam * D.f (plaq X x))) * qf D τ X Y *
      (∏ x : Sites L, Real.exp (-(τ / 2) * lam * D.f (plaq Y x)))
      = (∏ x : Sites L, Real.exp (-(τ / 2) * lam * D.f (plaq X x)) *
          Real.exp (-(τ / 2) * lam * D.f (plaq Y x))) * qf D τ X Y := by
    rw [Finset.prod_mul_distrib]; ring
  rw [e1]
  set g : Sites L → ℝ := fun x => Real.exp (-(τ / 2) * lam * D.f (plaq X x)) *
    Real.exp (-(τ / 2) * lam * D.f (plaq Y x)) with hg
  set q : UVLean.Link L → ℝ := fun e => D.p τ ((X e)⁻¹ * Y e) with hq
  have hp : ∏ x : Sites L, g x = (∏ x ∈ Finset.univ.filter (Qp i k h), g x) *
      ∏ x ∈ Finset.univ.filter (Qp i k h),
        Real.exp (-(τ / 2) * lam * D.f (plaq (th2 i k X) x)) *
          Real.exp (-(τ / 2) * lam * D.f (plaq (th2 i k Y) x)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (Qp i k h)]
    congr 1
    refine Finset.prod_nbij' (rC i k) (rC i k) ?_ ?_ (fun a _ => rC_rC i k a)
      (fun a _ => rC_rC i k a) ?_
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        Finset.mem_filter] at ha ⊢
      exact (Qp_rC hn i k a).2 ha
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        Finset.mem_filter] at ha ⊢
      exact fun hc => (Qp_rC hn i k a).1 hc ha
    · intro a _
      rw [f_plaq_th2 D hC hfi, f_plaq_th2 D hC hfi, rC_rC]
  have hl : qf D τ X Y = (∏ e ∈ Finset.univ.filter (Zl i k h), q e) *
      (∏ e ∈ Finset.univ.filter (Ql i k h), q e) *
      ∏ e ∈ Finset.univ.filter (Ql i k h), D.p τ ((th2 i k X e)⁻¹ * th2 i k Y e) := by
    show ∏ e : UVLean.Link L, q e = _
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (Zl i k h), mul_assoc]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun e => ¬ Zl i k h e)
      (Ql i k h), Finset.filter_filter, Finset.filter_filter]
    have e2 : Finset.univ.filter (fun e => ¬ Zl i k h e ∧ Ql i k h e)
        = Finset.univ.filter (Ql i k h) := by
      refine Finset.filter_congr fun e _ => ⟨fun a => a.2, fun a => ⟨fun z => ?_, a⟩⟩
      have := a.2 z.1
      rcases z.2 with b | b
      · omega
      · have := a.1; omega
    rw [e2]
    congr 1
    refine Finset.prod_nbij' (rL i k) (rL i k) ?_ ?_ (fun a _ => rL_rL i k a)
      (fun a _ => rL_rL i k a) ?_
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        Finset.mem_filter] at ha ⊢
      exact (Ql_rL hn i k a).2 ha
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        Finset.mem_filter] at ha ⊢
      exact (Ql_rL hn i k (rL i k a)).1 (by rw [rL_rL]; exact ha)
    · intro a _
      rw [p_th2 D hK.symm hK.conj, rL_rL]
  rw [hp, hl]
  unfold Am Bm
  ring

end Plane

end UVLean.Rp
