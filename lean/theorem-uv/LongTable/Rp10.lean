/- Session C, job C3: the statements for all three directions, the events of job C3d, the instance of the
   chessboard hypotheses for `ν₀` normalised, and the resulting bound. No `sorry`. -/
import LongTable.Rp9
import LongTable.LieU1
import LongTable.LieSU2

open MeasureTheory

namespace UVLean.Rp
open UVLean.Chain

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-! ### Both spatial directions are slice reflections -/

section Slices
variable {L Nt : ℕ} [NeZero L] [NeZero Nt] {h : ℕ}

def slice0 (k : ZMod L) (hn : L = 2 * h) : SliceRefl (G := G) (Nt := Nt) (0 : Fin 3) k (0 : Fin 2) k h where
  hn3 := hn
  spat_eq U t := by
    funext e
    obtain ⟨x, μ⟩ := e
    have fl : decide ((μ.castSucc : Fin 3) = 0) = decide (μ = (0 : Fin 2)) := by fin_cases μ <;> rfl
    have site : (linkRefl (n := n3 L Nt) 0 k).σ (mk3 L Nt x.1 x.2 t, μ.castSucc)
        = (mk3 L Nt (rL 0 k (x, μ)).1.1 (rL 0 k (x, μ)).1.2 t, μ.castSucc) := by
      refine Prod.ext ?_ rfl
      funext a
      fin_cases μ <;> fin_cases a <;> simp [linkRefl, mk3, rL, rC, rS] <;> rfl
    show invIf (decide ((μ.castSucc : Fin 3) = 0))
        (U ((linkRefl (n := n3 L Nt) 0 k).σ (mk3 L Nt x.1 x.2 t, μ.castSucc)))
      = invIf (decide (μ = (0 : Fin 2)))
        (U (mk3 L Nt (rL 0 k (x, μ)).1.1 (rL 0 k (x, μ)).1.2 t, μ.castSucc))
    rw [fl, site]
  temp_eq U t := by
    funext x
    have site : (linkRefl (n := n3 L Nt) 0 k).σ (mk3 L Nt x.1 x.2 t, 2)
        = (mk3 L Nt (rS 0 k x).1 (rS 0 k x).2 t, 2) := by
      refine Prod.ext ?_ rfl
      funext a
      fin_cases a <;> simp [linkRefl, mk3, rS] <;> rfl
    show invIf (decide ((2 : Fin 3) = 0))
        (U ((linkRefl (n := n3 L Nt) 0 k).σ (mk3 L Nt x.1 x.2 t, 2)))
      = U (mk3 L Nt (rS 0 k x).1 (rS 0 k x).2 t, 2)
    rw [site]
    rfl
  pos_spat e t := rfl
  flip_spat e t := by
    obtain ⟨x, μ⟩ := e
    show decide ((μ.castSucc : Fin 3) = 0) = decide (μ = (0 : Fin 2))
    fin_cases μ <;> rfl
  pos_temp x t := rfl
  flip_temp x t := rfl

def slice1 (k : ZMod L) (hn : L = 2 * h) : SliceRefl (G := G) (Nt := Nt) (1 : Fin 3) k (1 : Fin 2) k h where
  hn3 := hn
  spat_eq U t := by
    funext e
    obtain ⟨x, μ⟩ := e
    have fl : decide ((μ.castSucc : Fin 3) = 1) = decide (μ = (1 : Fin 2)) := by fin_cases μ <;> rfl
    have site : (linkRefl (n := n3 L Nt) 1 k).σ (mk3 L Nt x.1 x.2 t, μ.castSucc)
        = (mk3 L Nt (rL 1 k (x, μ)).1.1 (rL 1 k (x, μ)).1.2 t, μ.castSucc) := by
      refine Prod.ext ?_ rfl
      funext a
      fin_cases μ <;> fin_cases a <;> simp [linkRefl, mk3, rL, rC, rS] <;> rfl
    show invIf (decide ((μ.castSucc : Fin 3) = 1))
        (U ((linkRefl (n := n3 L Nt) 1 k).σ (mk3 L Nt x.1 x.2 t, μ.castSucc)))
      = invIf (decide (μ = (1 : Fin 2)))
        (U (mk3 L Nt (rL 1 k (x, μ)).1.1 (rL 1 k (x, μ)).1.2 t, μ.castSucc))
    rw [fl, site]
  temp_eq U t := by
    funext x
    have site : (linkRefl (n := n3 L Nt) 1 k).σ (mk3 L Nt x.1 x.2 t, 2)
        = (mk3 L Nt (rS 1 k x).1 (rS 1 k x).2 t, 2) := by
      refine Prod.ext ?_ rfl
      funext a
      fin_cases a <;> simp [linkRefl, mk3, rS] <;> rfl
    show invIf (decide ((2 : Fin 3) = 1))
        (U ((linkRefl (n := n3 L Nt) 1 k).σ (mk3 L Nt x.1 x.2 t, 2)))
      = U (mk3 L Nt (rS 1 k x).1 (rS 1 k x).2 t, 2)
    rw [site]
    rfl
  pos_spat e t := rfl
  flip_spat e t := by
    obtain ⟨x, μ⟩ := e
    show decide ((μ.castSucc : Fin 3) = 1) = decide (μ = (1 : Fin 2))
    fin_cases μ <;> rfl
  pos_temp x t := rfl
  flip_temp x t := rfl

variable (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
  (hfi : ∀ g, D.f g⁻¹ = D.f g) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ)

include hC hfi in
/-- `w₀` is invariant under all reflections. -/
theorem w0_refl (i : Fin 3) (k : ZMod (n3 L Nt i)) (h : ℕ) (hn : n3 L Nt i = 2 * h)
    (U : Lat3.Conf (n3 L Nt) G) :
    w0 D hK hP lam hτ j (Th (n := n3 L Nt) i k U) = w0 D hK hP lam hτ j U := by
  fin_cases i
  · exact w0_inv_space (L := L) (Nt := Nt) hn D hK hP lam hτ j hC hfi (slice0 k hn) U
  · exact w0_inv_space (L := L) (Nt := Nt) hn D hK hP lam hτ j hC hfi (slice1 k hn) U
  · exact w0_inv_time D hK hP hC lam hτ j k h hn U

include hC hfi in
/-- **Reflection positivity of `w₀ η`** (jobs C3b and C3c), every direction and every pair of planes. -/
theorem rp_nu0 (i : Fin 3) (k : ZMod (n3 L Nt i)) (h : ℕ) (hn : n3 L Nt i = 2 * h)
    (F : Lat3.Conf (n3 L Nt) G → ℝ) (hF : Measurable F) {c : ℝ} (bF : ∀ U, |F U| ≤ c)
    (hs : SideFun (n := n3 L Nt) i k h hn F) :
    0 ≤ ∫ U, F U * F (Th (n := n3 L Nt) i k U) * w0 D hK hP lam hτ j U ∂(Lat3.eta (n3 L Nt) G) := by
  fin_cases i
  · exact rp_space (L := L) (Nt := Nt) hn D hK hP lam hτ j hC hfi (slice0 k hn) F hF bF hs
  · exact rp_space (L := L) (Nt := Nt) hn D hK hP lam hτ j hC hfi (slice1 k hn) F hF bF hs
  · exact rp_time D hK hP hC lam hτ j k h hn F hF bF hs

end Slices

/-! ### Plaquettes under a reflection -/

section Hol
variable {n : Lat3.Tor} [∀ i, NeZero (n i)]

/-- `z_i ↦ 2k - z_i`. -/
def Rz (i : Fin 3) (k : ZMod (n i)) (z : Lat3.Site n) : Lat3.Site n :=
  Function.update z i (2 * k - z i)

/-- `z_i ↦ 2k - 1 - z_i`. -/
def Cz (i : Fin 3) (k : ZMod (n i)) (z : Lat3.Site n) : Lat3.Site n :=
  Function.update z i (2 * k - 1 - z i)

theorem shift_same (i : Fin 3) (z : Lat3.Site n) : Lat3.shift i z i = z i + 1 := by
  simp [Lat3.shift, Lat3.ee]

theorem shift_ne {i μ : Fin 3} (h : μ ≠ i) (z : Lat3.Site n) : Lat3.shift μ z i = z i := by
  simp [Lat3.shift, Lat3.ee, Pi.single_eq_of_ne (Ne.symm h)]

theorem update_shift {i μ : Fin 3} (h : μ ≠ i) (z : Lat3.Site n) (v : ZMod (n i)) :
    Function.update (Lat3.shift μ z) i v = Lat3.shift μ (Function.update z i v) := by
  funext a
  by_cases ha : a = i
  · subst ha; rw [Function.update_self, shift_ne h, Function.update_self]
  · rw [Function.update_of_ne ha]
    simp only [Lat3.shift, Pi.add_apply, Function.update_of_ne ha]

theorem Rz_shift {i μ : Fin 3} (h : μ ≠ i) (k : ZMod (n i)) (z : Lat3.Site n) :
    Rz i k (Lat3.shift μ z) = Lat3.shift μ (Rz i k z) := by
  unfold Rz; rw [shift_ne h, update_shift h]

theorem Cz_shift {i μ : Fin 3} (h : μ ≠ i) (k : ZMod (n i)) (z : Lat3.Site n) :
    Cz i k (Lat3.shift μ z) = Lat3.shift μ (Cz i k z) := by
  unfold Cz; rw [shift_ne h, update_shift h]

theorem Rz_shift_same (i : Fin 3) (k : ZMod (n i)) (z : Lat3.Site n) :
    Rz i k (Lat3.shift i z) = Cz i k z := by
  funext a
  unfold Rz Cz
  by_cases ha : a = i
  · subst ha; rw [Function.update_self, Function.update_self, shift_same]; ring
  · rw [Function.update_of_ne ha, Function.update_of_ne ha]
    simp [Lat3.shift, Lat3.ee, Pi.single_eq_of_ne ha]

theorem shift_Cz (i : Fin 3) (k : ZMod (n i)) (z : Lat3.Site n) :
    Lat3.shift i (Cz i k z) = Rz i k z := by
  funext a
  unfold Rz Cz
  by_cases ha : a = i
  · subst ha; rw [shift_same, Function.update_self, Function.update_self]; ring
  · rw [Function.update_of_ne ha]
    simp [Lat3.shift, Lat3.ee, Pi.single_eq_of_ne ha, Function.update_of_ne ha]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [∀ i, NeZero (n i)] in
theorem Th_along [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] [SecondCountableTopology G] [∀ i, NeZero (n i)]
    (i : Fin 3) (k : ZMod (n i)) (U : Lat3.Conf n G) (z : Lat3.Site n) :
    Th i k U (z, i) = (U (Cz i k z, i))⁻¹ := by
  simp [Refl.Θ, linkRefl, invIf, Cz]

theorem Th_other {i μ : Fin 3} (h : μ ≠ i) (k : ZMod (n i)) (U : Lat3.Conf n G) (z : Lat3.Site n) :
    Th i k U (z, μ) = U (Rz i k z, μ) := by
  simp [Refl.Θ, linkRefl, invIf, Rz, h]

/-- A property of group elements that is invariant under conjugation and inversion holds on the
plaquettes of `Θ U` exactly where it holds on the reflected plaquettes of `U`. -/
theorem hol_refl (φ : G → Prop) (hconj : ∀ g h : G, φ (h * g * h⁻¹) ↔ φ g) (hinv : ∀ g, φ g⁻¹ ↔ φ g)
    (i : Fin 3) (k : ZMod (n i)) (U : Lat3.Conf n G) (z : Lat3.Site n) (I : Fin 3) :
    φ (Lat3.hol (Th i k U) z I) ↔
      φ (Lat3.hol U (if (Lat3.planeDirs I).1 = i ∨ (Lat3.planeDirs I).2 = i then Cz i k z
        else Rz i k z) I) := by
  have hμν : (Lat3.planeDirs I).1 ≠ (Lat3.planeDirs I).2 := by
    fin_cases I <;> simp [Lat3.planeDirs]
  have key : ∀ a b c d : G, φ (a⁻¹ * d * c * b⁻¹) ↔ φ (a * b * c⁻¹ * d⁻¹) := by
    intro a b c d
    have e : a⁻¹ * d * c * b⁻¹ = a⁻¹ * (a * b * c⁻¹ * d⁻¹)⁻¹ * (a⁻¹)⁻¹ := by group
    rw [e, hconj, hinv]
  have key' : ∀ a b c d : G, φ (c * b⁻¹ * a⁻¹ * d) ↔ φ (a * b * c⁻¹ * d⁻¹) := by
    intro a b c d
    have e : c * b⁻¹ * a⁻¹ * d = d⁻¹ * (a * b * c⁻¹ * d⁻¹)⁻¹ * (d⁻¹)⁻¹ := by group
    rw [e, hconj, hinv]
  unfold Lat3.hol
  simp only []
  revert hμν
  generalize (Lat3.planeDirs I).1 = μ
  generalize (Lat3.planeDirs I).2 = ν
  intro hμν
  by_cases h1 : μ = i
  · subst h1
    have h2 : ν ≠ μ := Ne.symm hμν
    rw [if_pos (Or.inl rfl), Th_along, Th_other h2, Th_along, Th_other h2, Rz_shift_same,
      Cz_shift h2, ← shift_Cz μ k z, inv_inv]
    exact key _ _ _ _
  by_cases h2 : ν = i
  · subst h2
    rw [if_pos (Or.inr rfl), Th_other h1, Th_along, Th_other h1, Th_along, Cz_shift h1,
      Rz_shift_same, ← shift_Cz ν k z, inv_inv]
    exact key' _ _ _ _
  · rw [if_neg (not_or.2 ⟨h1, h2⟩), Th_other h1, Th_other h2, Th_other h1, Th_other h2,
      Rz_shift h1, Rz_shift h2]

end Hol

/-! ### Job C3d: the events, and the instance of the chessboard hypotheses -/

/-- The normal direction of the plane type `I`. -/
def normal : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 0

theorem in_plane_iff (I i : Fin 3) :
    ((Lat3.planeDirs I).1 = i ∨ (Lat3.planeDirs I).2 = i) ↔ normal I ≠ i := by
  fin_cases I <;> fin_cases i <;> simp [Lat3.planeDirs, normal]

section Events
variable {L Nt : ℕ} [NeZero L] [NeZero Nt] (m : Fin 3 → ℕ) [∀ i, NeZero (m i)]
  (hm : ∀ i, 2 * m i = n3 L Nt i)

/-- The coordinates of the cell `c` as a site. -/
def csite (c : Cell m) : Lat3.Site (n3 L Nt) := fun i => ZMod.ringEquivCongr (hm i) (c i)

/-- The base point of the face of type `I` of the cube at `s`; `b` chooses one of the two. -/
def face (s : Lat3.Site (n3 L Nt)) (I : Fin 3) (b : Bool) : Lat3.Site (n3 L Nt) :=
  if b then Lat3.shift (normal I) s else s

/-- Some face of the closed cube `c` has its holonomy outside `Good`. -/
def Ev (Good : Set G) (c : Cell m) : Set (Lat3.Conf (n3 L Nt) G) :=
  {U | ∃ I b, Lat3.hol U (face (csite m hm c) I b) I ∉ Good}

/-- The restriction to the links of the closed side that starts at `k`. -/
def restr (i : Fin 3) (k : ZMod (n3 L Nt i)) (h : ℕ) (hn : n3 L Nt i = 2 * h)
    (U : Lat3.Conf (n3 L Nt) G) : {l // (linkPos (n := n3 L Nt) i k h hn).closed l} → G :=
  fun l => U l.1

theorem meas_restr (i : Fin 3) (k : ZMod (n3 L Nt i)) (h : ℕ) (hn : n3 L Nt i = 2 * h) :
    Measurable (restr (G := G) i k h hn) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem meas_Ev (Good : Set G) (hG : MeasurableSet Good) (c : Cell m) :
    MeasurableSet (Ev m hm Good c) := by
  have e : Ev m hm Good c = ⋃ I, ⋃ b,
      (fun U : Lat3.Conf (n3 L Nt) G => Lat3.hol U (face (csite m hm c) I b) I) ⁻¹' Goodᶜ := by
    ext U; simp [Ev]
  rw [e]
  refine MeasurableSet.iUnion fun I => MeasurableSet.iUnion fun b => ?_
  have hl : ∀ l : Lat3.Link (n3 L Nt), Measurable (fun U : Lat3.Conf (n3 L Nt) G => U l) :=
    fun l => measurable_pi_apply l
  have : Measurable (fun U : Lat3.Conf (n3 L Nt) G => Lat3.hol U (face (csite m hm c) I b) I) := by
    unfold Lat3.hol
    exact (((hl _).mul (hl _)).mul (hl _).inv).mul (hl _).inv
  exact this hG.compl

omit [∀ i, NeZero (m i)] in
/-- The links of a closed cube of the side are closed links of the side. -/
theorem closed_cube (i : Fin 3) (k : ZMod (m i)) (h : ℕ) (hh : m i = h) (s x : ZMod (n3 L Nt i))
    (kk : ZMod (n3 L Nt i)) (hn : n3 L Nt i = 2 * h) (hs : (s - kk).val < h)
    (t : ℕ) (ht : t ≤ 1) (hx : x = s + (t : ZMod (n3 L Nt i))) :
    (x - kk).val = (s - kk).val + t := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with rfl | rfl
  · simp [hx]
  · have e : x - kk = s + 1 - kk := by rw [hx, Nat.cast_one]
    rw [e, pos_succ kk s (by omega)]

theorem side_links (Good : Set G) (c : Cell m) (i : Fin 3) (kk : ZMod (n3 L Nt i)) (h : ℕ)
    (hn : n3 L Nt i = 2 * h) (hs : (csite m hm c i - kk).val < h)
    (U U' : Lat3.Conf (n3 L Nt) G)
    (hU : ∀ l, (linkPos (n := n3 L Nt) i kk h hn).closed l → U l = U' l) :
    U ∈ Ev m hm Good c ↔ U' ∈ Ev m hm Good c := by
  set s := csite m hm c with hsd
  have hh : 0 < h := by omega
  -- a link of the cube: its coordinate is `s i + t`, and `t = 0` for a link along `i`
  have link : ∀ (x : Lat3.Site (n3 L Nt)) (d : Fin 3) (t : ℕ), t ≤ 1 → (d = i → t = 0) →
      x i = s i + (t : ZMod (n3 L Nt i)) → U (x, d) = U' (x, d) := by
    intro x d t ht hd hx
    have e : (x i - kk).val = (s i - kk).val + t := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with rfl | rfl
      · simp [hx]
      · have e : x i - kk = s i + 1 - kk := by rw [hx, Nat.cast_one]
        rw [e, pos_succ kk (s i) (by omega)]
    refine hU _ ⟨?_, fun hf => ?_⟩
    · show (x i - kk).val ≤ h
      omega
    · have : d = i := of_decide_eq_true hf
      show (x i - kk).val < h
      have := hd this
      omega
  have sh : ∀ (μ : Fin 3) (x : Lat3.Site (n3 L Nt)) (t : ℕ), x i = s i + (t : ZMod (n3 L Nt i)) →
      Lat3.shift μ x i = s i + ((t + if μ = i then 1 else 0 : ℕ) : ZMod (n3 L Nt i)) := by
    intro μ x t hx
    by_cases hμ : μ = i
    · subst hμ; rw [shift_same, hx, if_pos rfl, Nat.cast_add, Nat.cast_one, add_assoc]
    · rw [shift_ne hμ, hx, if_neg hμ, Nat.add_zero]
  have hol_eq : ∀ I b, Lat3.hol U (face s I b) I = Lat3.hol U' (face s I b) I := by
    intro I b
    have hd : (Lat3.planeDirs I).1 ≠ (Lat3.planeDirs I).2 ∧ normal I ≠ (Lat3.planeDirs I).1 ∧
        normal I ≠ (Lat3.planeDirs I).2 := by
      fin_cases I <;> simp [Lat3.planeDirs, normal]
    obtain ⟨h12, hn1, hn2⟩ := hd
    set t0 : ℕ := if b ∧ normal I = i then 1 else 0 with ht0
    have hz : face s I b i = s i + (t0 : ZMod (n3 L Nt i)) := by
      unfold face
      cases b
      · simp [ht0]
      · simp only [if_true]
        by_cases hν : normal I = i
        · rw [hν, shift_same]; simp [ht0, hν]
        · rw [shift_ne hν]; simp [ht0, hν]
    have b0 : t0 ≤ 1 := by rw [ht0]; split_ifs <;> omega
    have z1 : (Lat3.planeDirs I).1 = i → t0 = 0 := fun e => by
      rw [ht0, if_neg]; rintro ⟨_, e'⟩; exact hn1 (e'.trans e.symm)
    have z2 : (Lat3.planeDirs I).2 = i → t0 = 0 := fun e => by
      rw [ht0, if_neg]; rintro ⟨_, e'⟩; exact hn2 (e'.trans e.symm)
    unfold Lat3.hol
    simp only []
    revert h12 z1 z2
    generalize (Lat3.planeDirs I).1 = μ
    generalize (Lat3.planeDirs I).2 = ν
    intro h12 z1 z2
    have l1 : U (face s I b, μ) = U' (face s I b, μ) := link _ _ t0 b0 z1 hz
    have l4 : U (face s I b, ν) = U' (face s I b, ν) := link _ _ t0 b0 z2 hz
    have l2 : U (Lat3.shift μ (face s I b), ν) = U' (Lat3.shift μ (face s I b), ν) := by
      refine link _ _ (t0 + if μ = i then 1 else 0) ?_ (fun e => ?_) (sh μ _ t0 hz)
      · split_ifs with hμ
        · have := z1 hμ; omega
        · omega
      · have hμ : μ ≠ i := fun e' => h12 (e'.trans e.symm)
        rw [if_neg hμ, z2 e]
    have l3 : U (Lat3.shift ν (face s I b), μ) = U' (Lat3.shift ν (face s I b), μ) := by
      refine link _ _ (t0 + if ν = i then 1 else 0) ?_ (fun e => ?_) (sh ν _ t0 hz)
      · split_ifs with hν
        · have := z2 hν; omega
        · omega
      · have hν : ν ≠ i := fun e' => h12 (e.trans e'.symm)
        rw [if_neg hν, z1 e]
    rw [l1, l2, l3, l4]
  simp only [Ev, Set.mem_setOf_eq, ← hsd, hol_eq]

/-- `ν₀` normalised to a probability measure. -/
noncomputable def P0 (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (j : ℕ) : Measure (Lat3.Conf (n3 L Nt) G) :=
  (nu0 (L := L) D hK hP lam hτ j Nt Set.univ)⁻¹ • nu0 (L := L) D hK hP lam hτ j Nt

theorem w0_pos (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (j : ℕ) (U : Lat3.Conf (n3 L Nt) G) : 0 < w0 D hK hP lam hτ j U := by
  rw [w0_eq_symprod D hK hP hC]
  refine Finset.prod_pos fun t _ => ?_
  rw [kStepSym_path]
  set X := spat U t
  set Y := gact (temp U t) (spat U (t + 1))
  have c : Continuous (fun W => pathProd D hK hP lam hτ j X Y W) :=
    cont_pathProd D hK hP lam hτ j (fun _ => X) (fun _ => Y) id continuous_const continuous_const
      continuous_id
  have pos : ∀ W, 0 < pathProd D hK hP lam hτ j X Y W := by
    intro W
    refine Finset.prod_pos fun a _ => ?_
    rw [ev_kSym]
    exact mul_pos (mul_pos (wf_pos D lam _ _) (qf_pos D hK hτ _ _)) (wf_pos D lam _ _)
  refine (integral_pos_iff_support_of_nonneg (fun W => (pos W).le)
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).2 ?_
  have : Function.support (fun W => pathProd D hK hP lam hτ j X Y W) = Set.univ :=
    Set.eq_univ_of_forall fun W => (pos W).ne'
  rw [this, measure_univ]
  exact zero_lt_one

theorem nu0_mass (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (j : ℕ) :
    nu0 (L := L) D hK hP lam hτ j Nt Set.univ ≠ 0 ∧ nu0 (L := L) D hK hP lam hτ j Nt Set.univ ≠ ⊤ := by
  have c := cont_w0 (L := L) (Nt := Nt) D hK hP lam hτ j (G := G)
  have i : Integrable (w0 (L := L) D hK hP lam hτ j (Nt := Nt) (G := G)) (Lat3.eta (n3 L Nt) G) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : nu0 (L := L) D hK hP lam hτ j Nt Set.univ
      = ENNReal.ofReal (∫ U, w0 (L := L) D hK hP lam hτ j U ∂(Lat3.eta (n3 L Nt) G)) := by
    unfold nu0
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal i
        (Filter.Eventually.of_forall fun U => w0_nonneg D hK hP lam hτ j U)]
  rw [e]
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  have pos : ∀ U, 0 < w0 (L := L) D hK hP lam hτ j (Nt := Nt) U := w0_pos D hK hP hC lam hτ j
  refine (integral_pos_iff_support_of_nonneg (fun U => (pos U).le) i).2 ?_
  have : Function.support (w0 (L := L) D hK hP lam hτ j (Nt := Nt) (G := G)) = Set.univ :=
    Set.eq_univ_of_forall fun U => (pos U).ne'
  rw [this]
  haveI : IsProbabilityMeasure (Lat3.eta (n3 L Nt) G) := etaProb L Nt
  rw [measure_univ]
  exact zero_lt_one

theorem P0_prob (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (j : ℕ) : IsProbabilityMeasure (P0 (L := L) (Nt := Nt) (G := G) D hK hP lam hτ j) := by
  obtain ⟨h0, h1⟩ := nu0_mass (L := L) (Nt := Nt) D hK hP hC lam hτ j
  refine ⟨?_⟩
  unfold P0
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]

include hm in
omit [∀ i, NeZero (m i)] in
theorem half_eq (i : Fin 3) : n3 L Nt i = 2 * m i := (hm i).symm

/-- **The hypotheses of the chessboard estimate hold for `ν₀` normalised** (jobs C3b, C3c, C3d). -/
noncomputable def chessboard_nu0 (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
    (hfi : ∀ g, D.f g⁻¹ = D.f g) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ) (Good : Set G)
    (hG : MeasurableSet Good) (hGc : ∀ g h : G, h * g * h⁻¹ ∈ Good ↔ g ∈ Good)
    (hGi : ∀ g : G, g⁻¹ ∈ Good ↔ g ∈ Good) :
    Chessboard m (P0 (L := L) (Nt := Nt) D hK hP lam hτ j) (Ev m hm Good) where
  Θ i k := Th (n := n3 L Nt) i (ZMod.ringEquivCongr (hm i) k)
  preserving i k := by
    set k' := ZMod.ringEquivCongr (hm i) k
    have mη : MeasurePreserving (Th (n := n3 L Nt) i k') (Lat3.eta (n3 L Nt) G)
        (Lat3.eta (n3 L Nt) G) := (linkRefl (n := n3 L Nt) i k').mp (G := G)
    have inv : ∀ U : Lat3.Conf (n3 L Nt) G, w0 (L := L) D hK hP lam hτ j (Th (n := n3 L Nt) i k' U)
        = w0 D hK hP lam hτ j U :=
      w0_refl D hK hP hC hfi lam hτ j i k' (m i) (half_eq m hm i)
    have key : MeasurePreserving (Th (n := n3 L Nt) i k') (nu0 (L := L) D hK hP lam hτ j Nt)
        (nu0 (L := L) D hK hP lam hτ j Nt) := by
      refine ⟨mη.measurable, Measure.ext fun A hA => ?_⟩
      rw [Measure.map_apply mη.measurable hA]
      unfold nu0
      rw [withDensity_apply _ (mη.measurable hA), withDensity_apply _ hA]
      have mw : Measurable (fun U : Lat3.Conf (n3 L Nt) G =>
          ENNReal.ofReal (w0 (L := L) D hK hP lam hτ j U)) :=
        ENNReal.measurable_ofReal.comp (cont_w0 D hK hP lam hτ j).measurable
      rw [← mη.setLIntegral_comp_preimage hA mw]
      refine setLIntegral_congr_fun (mη.measurable hA) fun U _ => ?_
      simp only [inv]
    exact key.smul_measure _
  involutive i k U := Refl.Θ_Θ _ U
  sub i k := MeasurableSpace.comap
    (restr (G := G) i (ZMod.ringEquivCongr (hm i) k) (m i) (half_eq m hm i)) MeasurableSpace.pi
  sub_le i k := (meas_restr _ _ _ _).comap_le
  meas c := meas_Ev m hm Good hG c
  meas_side i k c hs := by
    set k' := ZMod.ringEquivCongr (hm i) k with hk'
    have hn := half_eq m hm i
    have hs' : (csite m hm c i - k').val < m i := by
      have e : csite m hm c i - k' = ZMod.ringEquivCongr (hm i) (c i - k) := by
        rw [map_sub]; rfl
      rw [e, ZMod.ringEquivCongr_val]
      exact hs
    classical
    let ext : ({l // (linkPos (n := n3 L Nt) i k' (m i) hn).closed l} → G) → Lat3.Conf (n3 L Nt) G :=
      fun V l => if hl : (linkPos (n := n3 L Nt) i k' (m i) hn).closed l then V ⟨l, hl⟩ else 1
    have mext : Measurable ext := by
      refine measurable_pi_iff.2 fun l => ?_
      by_cases hl : (linkPos (n := n3 L Nt) i k' (m i) hn).closed l
      · simp only [ext, dif_pos hl]; exact measurable_pi_apply _
      · simp only [ext, dif_neg hl]; exact measurable_const
    refine ⟨ext ⁻¹' Ev m hm Good c, mext (meas_Ev m hm Good hG c), ?_⟩
    ext U
    refine side_links m hm Good c i k' (m i) hn hs' _ _ fun l hl => ?_
    simp only [ext, dif_pos hl]
    rfl
  preimage i k c := by
    set k' := ZMod.ringEquivCongr (hm i) k with hk'
    have hsite : csite m hm (rfl_ i k c) = Cz i k' (csite m hm c) := by
      funext a
      unfold csite rfl_ Cz
      by_cases ha : a = i
      · subst ha
        rw [Function.update_self, Function.update_self, map_sub, map_sub, map_mul, map_ofNat, map_one]
      · rw [Function.update_of_ne ha, Function.update_of_ne ha]
    set s := csite m hm c with hsd
    -- face `b` of `Θ U` at `c` corresponds to face `σ b` of `U` at the reflected cell
    have corr : ∀ (U : Lat3.Conf (n3 L Nt) G) (I : Fin 3) (b : Bool),
        Lat3.hol (Th (n := n3 L Nt) i k' U) (face s I b) I ∈ Good ↔
          Lat3.hol U (face (Cz i k' s) I (if normal I = i then !b else b)) I ∈ Good := by
      intro U I b
      rw [hol_refl (fun g => g ∈ Good) hGc hGi i k' U]
      have e : (if (Lat3.planeDirs I).1 = i ∨ (Lat3.planeDirs I).2 = i then Cz i k' (face s I b)
          else Rz i k' (face s I b)) = face (Cz i k' s) I (if normal I = i then !b else b) := by
        by_cases hν : normal I = i
        · rw [if_neg (fun h => (in_plane_iff I i).1 h hν), if_pos hν]
          unfold face
          cases b
          · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, hν, shift_Cz]
          · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, hν, Rz_shift_same]
        · rw [if_pos ((in_plane_iff I i).2 hν), if_neg hν]
          unfold face
          cases b
          · simp only [Bool.false_eq_true, if_false]
          · simp only [if_true, Cz_shift hν]
      rw [e]
    have flip2 : ∀ (I : Fin 3) (b : Bool),
        (if normal I = i then !(if normal I = i then !b else b)
          else (if normal I = i then !b else b)) = b := by
      intro I b; split_ifs <;> simp
    ext U
    show (∃ I b, Lat3.hol (Th (n := n3 L Nt) i k' U) (face s I b) I ∉ Good) ↔
      ∃ I b, Lat3.hol U (face (csite m hm (rfl_ i k c)) I b) I ∉ Good
    rw [hsite]
    constructor
    · rintro ⟨I, b, h⟩
      exact ⟨I, _, fun h' => h ((corr U I b).2 h')⟩
    · rintro ⟨I, b, h⟩
      refine ⟨I, if normal I = i then !b else b, fun h' => h ?_⟩
      have := (corr U I _).1 h'
      rwa [flip2] at this
  positive i k F hF hb := by
    obtain ⟨B, hB⟩ := hb
    set k' := ZMod.ringEquivCongr (hm i) k with hk'
    have hn := half_eq m hm i
    obtain ⟨g, -, hg⟩ := hF.exists_eq_measurable_comp
    have side : SideFun (n := n3 L Nt) i k' (m i) hn F := by
      intro U U' hU
      have e : restr (G := G) i k' (m i) hn U = restr i k' (m i) hn U' :=
        funext fun l => hU l.1 l.2
      rw [hg]
      exact congrArg g e
    have mF : Measurable F := hF.mono (meas_restr _ _ _ _).comap_le le_rfl
    have key := rp_nu0 D hK hP hC hfi lam hτ j i k' (m i) hn F mF hB side
    unfold P0
    rw [integral_smul_measure]
    refine smul_nonneg ENNReal.toReal_nonneg ?_
    unfold nu0
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun U : Lat3.Conf (n3 L Nt) G => ENNReal.ofReal (w0 (L := L) D hK hP lam hτ j U))
      (g := fun U => F U * F (Th (n := n3 L Nt) i k' U))
      (ENNReal.measurable_ofReal.comp (cont_w0 D hK hP lam hτ j).measurable)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine key.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (w0_nonneg D hK hP lam hτ j U), mul_comm]

/-- **The bound of job C3 with C2**: `P(E_c) ≤ P(⋂ E)^{1/#}`. -/
theorem chessboard_bound (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
    (hfi : ∀ g, D.f g⁻¹ = D.f g) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ) (Good : Set G)
    (hG : MeasurableSet Good) (hGc : ∀ g h : G, h * g * h⁻¹ ∈ Good ↔ g ∈ Good)
    (hGi : ∀ g : G, g⁻¹ ∈ Good ↔ g ∈ Good) (c : Cell m) :
    (P0 (L := L) (Nt := Nt) D hK hP lam hτ j).real (Ev m hm Good c)
      ≤ (P0 (L := L) (Nt := Nt) D hK hP lam hτ j).real (⋂ c, Ev m hm Good c)
        ^ (1 / (Fintype.card (Cell m) : ℝ)) := by
  haveI := P0_prob (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  exact chessboard (chessboard_nu0 m hm D hK hP hC hfi lam hτ j Good hG hGc hGi) c

/-- Every plaquette is a face of some cube: the configurations with a plaquette outside `Good` are
covered by the events. -/
theorem bad_eq_iUnion (Good : Set G) :
    {U : Lat3.Conf (n3 L Nt) G | ∃ z I, Lat3.hol U z I ∉ Good} = ⋃ c, Ev m hm Good c := by
  ext U
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Ev]
  constructor
  · rintro ⟨z, I, h⟩
    refine ⟨fun i => (ZMod.ringEquivCongr (hm i)).symm (z i), I, false, ?_⟩
    have e : csite m hm (fun i => (ZMod.ringEquivCongr (hm i)).symm (z i)) = z := by
      funext i
      exact RingEquiv.apply_symm_apply _ _
    simpa [face, e] using h
  · rintro ⟨c, I, b, h⟩
    exact ⟨_, I, h⟩

end Events

/-! ### The good set of a Lie datum, and the two groups -/

/-- `‖g - 1‖ < 1/4` and `‖Log g‖ ≤ q`. -/
def goodSet (Lg : Lat3.LieData G) (q : ℝ) : Set G := {g | Lg.dist1 g < 1 / 4 ∧ ‖Lg.Log g‖ ≤ q}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem goodSet_meas (Lg : Lat3.LieData G) (q : ℝ) : MeasurableSet (goodSet Lg q) :=
  (measurableSet_lt Lg.dist1_cont.measurable measurable_const).inter
    (measurableSet_le Lg.Log_meas.norm measurable_const)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] in
theorem goodSet_conj (Lg : Lat3.LieData G) (q : ℝ) (g h : G) :
    h * g * h⁻¹ ∈ goodSet Lg q ↔ g ∈ goodSet Lg q := by
  unfold goodSet
  simp only [Set.mem_setOf_eq, Lg.dist1_conj]
  refine and_congr_right fun hd => ?_
  rw [Lg.Log_conj g h hd, LinearIsometryEquiv.norm_map]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] in
theorem goodSet_inv (Lg : Lat3.LieData G) (q : ℝ) (g : G) : g⁻¹ ∈ goodSet Lg q ↔ g ∈ goodSet Lg q := by
  unfold goodSet
  simp only [Set.mem_setOf_eq, Lg.dist1_inv]
  refine and_congr_right fun hd => ?_
  rw [Lg.Log_inv g hd, norm_neg]

/-- The complement of `Dgood` is the set with a plaquette outside `goodSet`. -/
theorem compl_Dgood (Lg : Lat3.LieData G) (n : Lat3.Tor) (q g : ℝ) :
    (Lat3.Dgood Lg n q g)ᶜ = {U | ∃ z I, Lat3.hol U z I ∉ goodSet Lg (q * g)} := by
  ext U
  simp only [Lat3.Dgood, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall]
  refine exists_congr fun z => exists_congr fun I => not_congr ?_
  unfold goodSet Lat3.Fch Lat3.Fhol
  refine and_congr_right fun hd => ?_
  rw [if_pos hd]

theorem U1_f_inv (g : Circle) : U1.f g⁻¹ = U1.f g := by
  show 2 - 2 * ((g⁻¹ : Circle) : ℂ).re = 2 - 2 * (g : ℂ).re
  rw [Circle.coe_inv_eq_conj, Complex.conj_re]

theorem SU2_f_inv (g : S3) : SU2.f g⁻¹ = SU2.f g := by
  show 2 - 2 * (S3.val g⁻¹).re = 2 - 2 * (S3.val g).re
  have h : Quaternion.normSq (S3.val g) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, S3.norm_val, mul_one]
  rw [S3_val_inv, Quaternion.inv_def, h, inv_one, one_smul, Quaternion.re_star]

end UVLean.Rp
