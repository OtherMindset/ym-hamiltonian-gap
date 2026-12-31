/- Session C, job C3b and C3c: reflection positivity of `w₀ η` for the time planes and the spatial planes
   of the torus `(L, L, N_t)`. No `sorry`. -/
import LongTable.Rp5
import LongTable.Rp6
import LongTable.Sym0

open MeasureTheory

namespace UVLean.Rp
open UVLean.Chain

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-! ### Positions: the splitting of the variables into planes and two sides -/

/-- `pos v` is the position of the variable `v` in the reflected direction, counted from the plane.
A flipped variable (a link along that direction) goes to `2h-1-pos`, the others to `-pos`. -/
structure Pos {V : Type} (r : Refl V) (h : ℕ) where
  pos : V → ℕ
  lt : ∀ v, pos v < 2 * h
  refl : ∀ v, pos (r.σ v) =
    if r.flip v then 2 * h - 1 - pos v else if pos v = 0 then 0 else 2 * h - pos v
  fix : ∀ v, r.flip v = false → pos v = 0 ∨ pos v = h → r.σ v = v

/-- The closed side. -/
def Pos.closed {V : Type} {r : Refl V} {h : ℕ} (p : Pos r h) (v : V) : Prop :=
  p.pos v ≤ h ∧ (r.flip v = true → p.pos v < h)

def Pos.split {V : Type} {r : Refl V} {h : ℕ} (p : Pos r h) : Split r where
  Z v := r.flip v = false ∧ (p.pos v = 0 ∨ p.pos v = h)
  Q v := p.pos v < h ∧ (r.flip v = false → 0 < p.pos v)
  fixed v hv := ⟨p.fix v hv.1 hv.2, hv.1⟩
  disj v hv hq := by
    have := hq.2 hv.1
    have := hq.1
    rcases hv.2 with h0 | h0 <;> omega
  swap v hv := by
    have hlt := p.lt v
    have h1 := hv.1
    have e := p.refl v
    rw [r.flip_σ]
    cases hf : r.flip v
    · have h2 := hv.2 hf
      rw [hf] at e
      simp only [Bool.false_eq_true, if_false] at e
      rw [if_neg (by omega)] at e
      exact ⟨fun hz => by rcases hz.2 with a | a <;> omega, fun hq => by have := hq.1; omega⟩
    · rw [hf] at e
      simp only [if_true] at e
      exact ⟨fun hz => by simp at hz, fun hq => by have := hq.1; omega⟩
  cover v hz hq := by
    have hlt := p.lt v
    have e := p.refl v
    rw [r.flip_σ]
    cases hf : r.flip v
    · rw [hf] at e hz hq
      simp only [Bool.false_eq_true, if_false] at e
      simp only [true_and, not_or] at hz
      simp only [forall_const, not_and, not_lt] at hq
      rw [if_neg hz.1] at e
      have : h < p.pos v := by
        rcases lt_trichotomy (p.pos v) h with a | a | a
        · have := hq a; omega
        · exact absurd a hz.2
        · exact a
      exact ⟨by omega, fun _ => by omega⟩
    · rw [hf] at e hq
      simp only [if_true] at e
      have : h ≤ p.pos v := by
        by_contra hc
        exact hq ⟨by omega, by simp⟩
      exact ⟨by omega, by simp⟩

theorem Pos.closed_of {V : Type} {r : Refl V} {h : ℕ} (p : Pos r h) {v : V} (hv : p.closed v) :
    p.split.Z v ∨ p.split.Q v := by
  obtain ⟨h1, h2⟩ := hv
  show (r.flip v = false ∧ (p.pos v = 0 ∨ p.pos v = h)) ∨
    (p.pos v < h ∧ (r.flip v = false → 0 < p.pos v))
  cases hf : r.flip v
  · by_cases a : p.pos v = 0 ∨ p.pos v = h
    · exact Or.inl ⟨rfl, a⟩
    · exact Or.inr ⟨by omega, fun _ => by omega⟩
  · exact Or.inr ⟨h2 hf, by simp⟩

/-! ### Arithmetic in `ZMod` -/

theorem val_neg_ite {N : ℕ} [NeZero N] (y : ZMod N) :
    (-y).val = if y.val = 0 then 0 else N - y.val := by
  rw [ZMod.neg_val]
  simp only [ZMod.val_eq_zero]

/-- position of the reflected site -/
theorem pos_site {N : ℕ} [NeZero N] (k x : ZMod N) :
    (2 * k - x - k).val = if (x - k).val = 0 then 0 else N - (x - k).val := by
  rw [show 2 * k - x - k = -(x - k) by ring, val_neg_ite]

/-- position of the reflected cell (or of the start of a reflected link along the direction) -/
theorem pos_cell {N : ℕ} [NeZero N] (k x : ZMod N) :
    (2 * k - 1 - x - k).val = N - 1 - (x - k).val := by
  rw [show 2 * k - 1 - x - k = -(x - k) - 1 by ring, val_neg_sub_one]

theorem pos_fix {N h : ℕ} [NeZero N] (hN : N = 2 * h) (k x : ZMod N)
    (hx : (x - k).val = 0 ∨ (x - k).val = h) : 2 * k - x = x := by
  have h2 : (x - k) + (x - k) = 0 := by
    have e : x - k = (((x - k).val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val _).symm
    rw [e, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    rcases hx with a | a
    · rw [a]; simp
    · rw [a, hN, two_mul]
  linear_combination -h2

theorem pos_succ {N : ℕ} [NeZero N] (k x : ZMod N) (hx : (x - k).val + 1 < N) :
    (x + 1 - k).val = (x - k).val + 1 := by
  have e : x + 1 - k = (((x - k).val + 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]; ring
  rw [e, ZMod.val_natCast_of_lt hx]

/-! ### The reflections of the torus `(L, L, N_t)` -/

section Tor
variable {n : Lat3.Tor} [∀ i, NeZero (n i)]

/-- Reflection of the links in the planes `k`, `k + n_i/2` of direction `i`. -/
def linkRefl (i : Fin 3) (k : ZMod (n i)) : Refl (Lat3.Link n) where
  σ l := (Function.update l.1 i (if l.2 = i then 2 * k - 1 - l.1 i else 2 * k - l.1 i), l.2)
  invol := by
    rintro ⟨z, μ⟩
    refine Prod.ext ?_ rfl
    simp only [Function.update_self, Function.update_idem]
    split_ifs
    · rw [sub_sub_cancel, Function.update_eq_self]
    · rw [sub_sub_cancel, Function.update_eq_self]
  flip l := decide (l.2 = i)
  flip_σ _ := rfl

def linkPos (i : Fin 3) (k : ZMod (n i)) (h : ℕ) (hn : n i = 2 * h) : Pos (linkRefl i k) h where
  pos l := (l.1 i - k).val
  lt l := hn ▸ ZMod.val_lt _
  refl l := by
    simp only [linkRefl, Function.update_self, decide_eq_true_eq]
    split_ifs with hμ h0
    · rw [pos_cell]; omega
    · rw [pos_site, if_pos h0]
    · rw [pos_site, if_neg h0]; omega
  fix l hf hl := by
    have hμ : ¬ l.2 = i := by simpa [linkRefl] using hf
    refine Prod.ext ?_ rfl
    show Function.update l.1 i _ = l.1
    rw [if_neg hμ, pos_fix hn k _ hl, Function.update_eq_self]

/-- `Θ U` for the planes `(i, k)`. -/
abbrev Th (i : Fin 3) (k : ZMod (n i)) (U : Lat3.Conf n G) : Lat3.Conf n G := (linkRefl i k).Θ U

/-- `F` depends only on the links of the closed side that starts at `k`. -/
def SideFun (i : Fin 3) (k : ZMod (n i)) (h : ℕ) (hn : n i = 2 * h) (F : Lat3.Conf n G → ℝ) : Prop :=
  ∀ U U' : Lat3.Conf n G, (∀ l, (linkPos i k h hn).closed l → U l = U' l) → F U = F U'

end Tor

/-! ### The symmetric step kernel -/

section Ker
variable {L : ℕ} [NeZero L]
variable (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ)

theorem kStepSym_pw (j : ℕ) :
    kStepSym (L := L) D hK hP lam hτ j = pw (kSym (L := L) D hK hP lam hτ) j :=
  kmul_self_eq_pw _ j

theorem mp_gact (g : Sites L → G) :
    MeasurePreserving (gact g) (μL L G) (μL L G) := by
  unfold μL
  refine measurePreserving_pi (fun _ : Link L => haarP G) (fun _ : Link L => haarP G)
    (f := fun e x => g e.1 * x * (g (shift e.2 e.1))⁻¹) fun e => ?_
  exact (measurePreserving_mul_right (haarP G) (g (shift e.2 e.1))⁻¹).comp
    (measurePreserving_mul_left (haarP G) (g e.1))

theorem kStepSym_symm (j : ℕ) (U V : Link L → G) :
    (kStepSym (L := L) D hK hP lam hτ j).ev (U, V) = (kStepSym D hK hP lam hτ j).ev (V, U) := by
  set k := kSym (L := L) D hK hP lam hτ with hk
  have hs : star k = k := by
    refine Ker.ext fun p => ?_
    exact kSym_symm D hK hP lam hτ p.2 p.1
  have comm : ∀ n : ℕ, k * pw k n = pw k n * k := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show k * (k * pw k n) = (k * pw k n) * k
      conv_lhs => rw [ih]
      rw [mul_assoc]
  have sp : ∀ n : ℕ, star (pw k n) = pw k n := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      show star (k * pw k n) = k * pw k n
      rw [star_mul, ih, hs, comm]
  rw [kStepSym_pw, ← hk]
  conv_lhs => rw [← sp j]
  rfl

theorem kStepSym_gact (hC : PlaqConj D) (j : ℕ) (g : Sites L → G) (U V : Link L → G) :
    (kStepSym (L := L) D hK hP lam hτ j).ev (gact g U, gact g V)
      = (kStepSym D hK hP lam hτ j).ev (U, V) := by
  rw [kStepSym_pw]
  induction j generalizing U with
  | zero => exact kSym_gact D hK hP hC lam hτ g U V
  | succ j ih =>
    show (kSym (L := L) D hK hP lam hτ * pw (kSym (L := L) D hK hP lam hτ) j).ev (gact g U, gact g V)
      = (kSym (L := L) D hK hP lam hτ * pw (kSym (L := L) D hK hP lam hτ) j).ev (U, V)
    rw [Ker.ev_mul, Ker.ev_mul]
    have hm := mp_gact (G := G) (L := L) g
    have c : Continuous (fun W => (kSym (L := L) D hK hP lam hτ).ev (gact g U, W) *
        (pw (kSym (L := L) D hK hP lam hτ) j).ev (W, gact g V)) :=
      ((Ker.continuous_ev _).comp (by fun_prop)).mul ((Ker.continuous_ev _).comp (by fun_prop))
    have e := integral_map (μ := μL L G) hm.measurable.aemeasurable c.aestronglyMeasurable
    rw [hm.map_eq] at e
    rw [e]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    simp only []
    rw [kSym_gact D hK hP hC, ih]

end Ker

/-! ### Job C3b: the time planes -/

section Time
variable {L Nt : ℕ} [NeZero L] [NeZero Nt]
variable (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam : ℝ) {τ : ℝ}
  (hτ : 0 < τ) (j : ℕ)

theorem update2_mk3 (x y : ZMod L) (t a : ZMod Nt) :
    Function.update (mk3 L Nt x y t) 2 a = mk3 L Nt x y a := by
  funext i
  fin_cases i <;> rfl

theorem spat_time (k : ZMod Nt) (U : Lat3.Conf (n3 L Nt) G) (t : ZMod Nt) :
    spat (Th (n := n3 L Nt) 2 k U) t = spat U (2 * k - t) := by
  funext e
  obtain ⟨x, μ⟩ := e
  have hμ : ¬ (μ.castSucc : Fin 3) = 2 := Fin.ne_of_lt (Fin.castSucc_lt_last μ)
  have site : (linkRefl (n := n3 L Nt) 2 k).σ (mk3 L Nt x.1 x.2 t, μ.castSucc)
      = (mk3 L Nt x.1 x.2 (2 * k - t), μ.castSucc) := by
    refine Prod.ext ?_ rfl
    funext a
    fin_cases a <;> simp [linkRefl, mk3, hμ] <;> rfl
  have fl : (linkRefl (n := n3 L Nt) 2 k).flip (mk3 L Nt x.1 x.2 t, μ.castSucc) = false :=
    decide_eq_false hμ
  show invIf ((linkRefl (n := n3 L Nt) 2 k).flip (mk3 L Nt x.1 x.2 t, μ.castSucc))
    (U ((linkRefl (n := n3 L Nt) 2 k).σ (mk3 L Nt x.1 x.2 t, μ.castSucc)))
    = U (mk3 L Nt x.1 x.2 (2 * k - t), μ.castSucc)
  rw [fl, site]
  rfl

theorem temp_time (k : ZMod Nt) (U : Lat3.Conf (n3 L Nt) G) (t : ZMod Nt) :
    temp (Th (n := n3 L Nt) 2 k U) t = fun x => (temp U (2 * k - 1 - t) x)⁻¹ := by
  funext x
  have site : (linkRefl (n := n3 L Nt) 2 k).σ (mk3 L Nt x.1 x.2 t, 2)
      = (mk3 L Nt x.1 x.2 (2 * k - 1 - t), 2) := by
    refine Prod.ext ?_ rfl
    funext a
    fin_cases a <;> simp [linkRefl, mk3] <;> rfl
  have fl : (linkRefl (n := n3 L Nt) 2 k).flip (mk3 L Nt x.1 x.2 t, 2) = true :=
    decide_eq_true rfl
  show invIf ((linkRefl (n := n3 L Nt) 2 k).flip (mk3 L Nt x.1 x.2 t, 2))
    (U ((linkRefl (n := n3 L Nt) 2 k).σ (mk3 L Nt x.1 x.2 t, 2)))
    = (U (mk3 L Nt x.1 x.2 (2 * k - 1 - t), 2))⁻¹
  rw [fl, site]
  rfl

/-- The factor of one time step. -/
noncomputable def Kt (U : Lat3.Conf (n3 L Nt) G) (t : ZMod Nt) : ℝ :=
  (kStepSym (L := L) D hK hP lam hτ j).ev (spat U t, gact (temp U t) (spat U (t + 1)))

include hC in
theorem Kt_time (k : ZMod Nt) (U : Lat3.Conf (n3 L Nt) G) (t : ZMod Nt) :
    Kt D hK hP lam hτ j (Th (n := n3 L Nt) 2 k U) t = Kt D hK hP lam hτ j U (2 * k - 1 - t) := by
  unfold Kt
  rw [spat_time, spat_time, temp_time]
  set s := 2 * k - 1 - t with hs
  have e1 : 2 * k - t = s + 1 := by rw [hs]; ring
  have e2 : 2 * k - (t + 1) = s := by rw [hs]; ring
  rw [e1, e2, ← kStepSym_gact D hK hP lam hτ hC j (temp U s)]
  have e3 : gact (temp U s) (gact (fun x => (temp U s x)⁻¹) (spat U s)) = spat U s := by
    funext e; simp [gact, mul_assoc]
  rw [e3, kStepSym_symm]

theorem cont_Kt (t : ZMod Nt) : Continuous (fun U : Lat3.Conf (n3 L Nt) G => Kt D hK hP lam hτ j U t) := by
  unfold Kt
  have h1 : ∀ s : ZMod Nt, Continuous (fun U : Lat3.Conf (n3 L Nt) G => spat U s) := fun s =>
    continuous_pi fun e => continuous_apply _
  have h2 : ∀ s : ZMod Nt, Continuous (fun U : Lat3.Conf (n3 L Nt) G => temp U s) := fun s =>
    continuous_pi fun e => continuous_apply _
  exact (kStepSym (L := L) D hK hP lam hτ j).continuous_ev.comp
    ((h1 t).prodMk (continuous_gact_pair.comp ((h2 t).prodMk (h1 (t + 1)))))

/-- Product over the `+` side of the time planes. -/
noncomputable def At (k : ZMod Nt) (h : ℕ) (U : Lat3.Conf (n3 L Nt) G) : ℝ :=
  ∏ t ∈ Finset.univ.filter (fun t : ZMod Nt => (t - k).val < h), Kt D hK hP lam hτ j U t

include hC in
theorem w0_time (k : ZMod Nt) (h : ℕ) (hn : Nt = 2 * h) (U : Lat3.Conf (n3 L Nt) G) :
    w0 D hK hP lam hτ j U = At D hK hP lam hτ j k h U * At D hK hP lam hτ j k h (Th (n := n3 L Nt) 2 k U) := by
  rw [w0_eq_symprod D hK hP hC]
  show ∏ t : ZMod Nt, Kt D hK hP lam hτ j U t = _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : ZMod Nt => (t - k).val < h)]
  unfold At
  congr 1
  have key : ∀ t : ZMod Nt, ((2 * k - 1 - t) - k).val < h ↔ ¬ (t - k).val < h := by
    intro t
    rw [pos_cell]
    have := ZMod.val_lt (t - k)
    omega
  have inv : ∀ t : ZMod Nt, 2 * k - 1 - (2 * k - 1 - t) = t := fun t => by ring
  refine Finset.prod_nbij' (fun t => 2 * k - 1 - t) (fun t => 2 * k - 1 - t) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Finset.mem_filter] at ht ⊢
    by_contra hc
    exact hc ((key t).2 ht)
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Finset.mem_filter] at ht ⊢
    intro hc
    exact (key t).1 hc ht
  · intro t _; exact inv t
  · intro t _; exact inv t
  · intro t _
    rw [Kt_time D hK hP hC, inv]

include hC in
theorem w0_inv_time (k : ZMod Nt) (h : ℕ) (hn : Nt = 2 * h) (U : Lat3.Conf (n3 L Nt) G) :
    w0 D hK hP lam hτ j (Th (n := n3 L Nt) 2 k U) = w0 D hK hP lam hτ j U := by
  rw [w0_time D hK hP hC lam hτ j k h hn, w0_time D hK hP hC lam hτ j k h hn U, mul_comm]
  have e : Th (n := n3 L Nt) 2 k (Th (n := n3 L Nt) 2 k U) = U := Refl.Θ_Θ _ U
  rw [e]

include hC in
theorem rp_time (k : ZMod Nt) (h : ℕ) (hn : Nt = 2 * h) (F : Lat3.Conf (n3 L Nt) G → ℝ)
    (hF : Measurable F) {c : ℝ} (bF : ∀ U, |F U| ≤ c) (hs : SideFun (n := n3 L Nt) 2 k h hn F) :
    0 ≤ ∫ U, F U * F (Th (n := n3 L Nt) 2 k U) * w0 D hK hP lam hτ j U ∂(Lat3.eta (n3 L Nt) G) := by
  set p := linkPos (n := n3 L Nt) 2 k h hn with hp
  have cA : Continuous (At D hK hP lam hτ j (L := L) k h) :=
    continuous_finsetProd _ fun t _ => cont_Kt D hK hP lam hτ j t
  obtain ⟨cAb, hcA⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := At D hK hP lam hτ j (L := L) k h) cA.continuousOn
  have closed_spat : ∀ (U U' : Lat3.Conf (n3 L Nt) G), (∀ l, p.closed l → U l = U' l) →
      ∀ t : ZMod Nt, (t - k).val ≤ h → spat U t = spat U' t := by
    intro U U' hU t ht
    funext e
    have hμ : ¬ (e.2.castSucc : Fin 3) = 2 := Fin.ne_of_lt (Fin.castSucc_lt_last e.2)
    refine hU _ ⟨ht, fun hf => ?_⟩
    exact absurd (of_decide_eq_true hf) hμ
  have hAs : OnSide p.split (At D hK hP lam hτ j (L := L) k h) := by
    intro U U' hU
    have hU' : ∀ l, p.closed l → U l = U' l := fun l hl => hU l (p.closed_of hl)
    refine Finset.prod_congr rfl fun t ht => ?_
    have ht' : (t - k).val < h := (Finset.mem_filter.1 ht).2
    have ht1 : (t + 1 - k).val = (t - k).val + 1 := pos_succ k t (by omega)
    have e1 := closed_spat U U' hU' t ht'.le
    have e2 := closed_spat U U' hU' (t + 1) (by omega)
    have e3 : temp U t = temp U' t := by
      funext x
      exact hU' _ ⟨ht'.le, fun _ => ht'⟩
    unfold Kt
    rw [e1, e2, e3]
  have hFs : OnSide p.split F := fun U U' hU => hs U U' fun l hl => hU l (p.closed_of hl)
  have key := rp_prod (G := G) p.split (At D hK hP lam hτ j k h) (fun _ => 1) F cA.measurable
    measurable_const hF (fun _ _ _ => rfl) (fun _ => zero_le_one) hAs hFs
    (fun U => by rw [← Real.norm_eq_abs]; exact hcA U (Set.mem_univ U)) (fun _ => (abs_one (α := ℝ)).le) bF
  refine key.trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [one_mul]
  rw [w0_time D hK hP hC lam hτ j k h hn U]

end Time

end UVLean.Rp
