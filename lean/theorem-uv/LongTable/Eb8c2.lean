/- Job Eb8c, part 2: the density of `𝒬` at a site of the torus, and its value at `U = 1`.  No `sorry`. -/
import LongTable.Eb8c1
import LongTable.Eb4c

open Finset UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3
open scoped RealInnerProductSpace

namespace UVLean.Eb
set_option linter.unusedSectionVars false

/-! ### linearity of `w⁽ⁿ⁾` -/

section lin
variable {E F E' F' κι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']

theorem wG_out (L : E →ₗ[ℝ] F) (S n : ℕ) (κ : ℝ) (θ : E) (f : F) (i : ℕ) (hi : ¬ i ≤ S) :
    wG L S n κ θ f i = 0 := by
  have h : ¬ i < S + 1 := by omega
  unfold wG extN
  rw [dif_neg h]

/-- `w⁽ⁿ⁾` commutes with sums of maps that intertwine `L` and `L*` -/
theorem wG_comb (L : E →ₗ[ℝ] F) (L' : E' →ₗ[ℝ] F') (T : Finset κι) (J : κι → E' →ₗ[ℝ] E)
    (K : κι → F' →ₗ[ℝ] F) (h1 : ∀ k a, L (J k a) = K k (L' a))
    (h2 : ∀ k v, Ls L (K k v) = J k (Ls L' v)) (S : ℕ) (κ : ℝ) (θ : κι → E') (f : κι → F')
    (n i : ℕ) :
    wG L S n κ (∑ k ∈ T, J k (θ k)) (∑ k ∈ T, K k (f k)) i
      = ∑ k ∈ T, J k (wG L' S n κ (θ k) (f k) i) := by
  induction n generalizing i with
  | zero => simp only [wG_zero, map_zero, sum_const_zero]
  | succ n ih =>
    by_cases hi : i ≤ S
    swap
    · rw [wG_out L S _ κ _ _ i hi]
      symm
      exact sum_eq_zero fun k _ => by rw [wG_out L' S _ κ _ _ i hi, map_zero]
    · rw [wG_succ L S n κ _ _ i hi]
      have e : ∀ k ∈ T, J k (wG L' S (n + 1) κ (θ k) (f k) i)
          = J k (Rhs L' S κ (θ k) (f k) (wG L' S n κ (θ k) (f k)) i) := fun k _ => by
        rw [wG_succ L' S n κ _ _ i hi]
      rw [sum_congr rfl e]
      unfold Rhs
      simp only [map_smul, map_sum, ← smul_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← smul_sum]
      congr 1
      simp only [ih j, map_sum, h1, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← h2]
      refine congrArg _ ?_
      simp only [map_add, map_smul, h1]

end lin

/-! ### the density on the torus -/

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {L : ℕ} [NeZero L]

/-- `θ + w′_i` -/
noncomputable def vT (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (f : FF L L Lg.𝔤)
    (i : ℕ) (l : Link L) : Lg.𝔤 :=
  θ l + (S : ℝ) • (wU Lg U S n κ θ f (i + 1) l - wU Lg U S n κ θ f i l)

/-- `Φ_i` -/
noncomputable def pT (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (f : FF L L Lg.𝔤)
    (i : ℕ) (p : Sites L) : Lg.𝔤 :=
  f p + curlU Lg U (((i : ℝ) / S) • θ + wU Lg U S n κ θ f i) p

/-- **`𝗊_p`**, the density of `𝒬` at the site `p` -/
noncomputable def qd (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (f : FF L L Lg.𝔤)
    (p : Sites L) : ℝ :=
  (1 / (2 * (S : ℝ))) * ∑ i ∈ range S, ∑ μ : Fin 2, ‖vT Lg U S n κ θ f i (p, μ)‖ ^ 2
    + (κ / S) * Sp S (fun i => ‖pT Lg U S n κ θ f i p‖ ^ 2)

/-- the densities add up to `𝒬` -/
theorem sum_qd (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (f : FF L L Lg.𝔤) :
    ∑ p, qd Lg U S n κ θ f p
      = Qfun (curlU Lg U) S κ θ f (wU Lg U S n κ θ f) := by
  have E1 : ∀ i, ∑ p : Sites L, ∑ μ : Fin 2, ‖vT Lg U S n κ θ f i (p, μ)‖ ^ 2
      = ‖θ + (S : ℝ) • (wU Lg U S n κ θ f (i + 1) - wU Lg U S n κ θ f i)‖ ^ 2 := by
    intro i
    rw [PiLp.norm_sq_eq_of_L2, ← sum_product' univ univ
      (fun p μ => ‖vT Lg U S n κ θ f i (p, μ)‖ ^ 2), univ_product_univ]
    rfl
  have E2 : ∀ i, ∑ p : Sites L, ‖pT Lg U S n κ θ f i p‖ ^ 2
      = ‖f + curlU Lg U (((i : ℝ) / S) • θ + wU Lg U S n κ θ f i)‖ ^ 2 := by
    intro i
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  unfold qd Qfun Sp
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  congr 1
  · exact congrArg _ (sum_congr rfl fun i _ => E1 i)
  · congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← mul_sum, E2 i]

/-! ### `U = 1`, componentwise -/

/-- the link field `a ⊗ e` -/
noncomputable def tE (e : Lg.𝔤) : EE L L ℝ →ₗ[ℝ] EE L L Lg.𝔤 where
  toFun a := WithLp.toLp 2 fun l => a l • e
  map_add' a b := by ext l; simp [add_smul]
  map_smul' c a := by ext l; simp [mul_smul]

/-- the plaquette field `c ⊗ e` -/
noncomputable def tF (e : Lg.𝔤) : FF L L ℝ →ₗ[ℝ] FF L L Lg.𝔤 where
  toFun a := WithLp.toLp 2 fun p => a p • e
  map_add' a b := by ext l; simp [add_smul]
  map_smul' c a := by ext l; simp [mul_smul]

theorem curlU_one :
    curlU Lg (fun _ : Link L => (1 : G))
      = curlL (fun _ => LinearIsometryEquiv.refl ℝ Lg.𝔤) (fun _ => LinearIsometryEquiv.refl ℝ Lg.𝔤)
          (fun _ => LinearIsometryEquiv.refl ℝ Lg.𝔤) (fun _ => LinearIsometryEquiv.refl ℝ Lg.𝔤) := by
  unfold curlU
  have h : Lg.Ad 1 = LinearIsometryEquiv.refl ℝ Lg.𝔤 := by rw [map_one]; rfl
  simp only [mul_one, inv_one, h]

theorem curl_tE (e : Lg.𝔤) (a : EE L L ℝ) :
    curlU Lg (fun _ => 1) (tE Lg e a) = tF Lg e (LT L a) := by
  rw [curlU_one]
  ext p
  show a (p, 0) • e + a (p + e0, 1) • e - a (p + e1, 0) • e - a (p, 1) • e
      = (a (p, 0) + a (p + e0, 1) - a (p + e1, 0) - a (p, 1)) • e
  rw [sub_smul, sub_smul, add_smul]

theorem adj_tF (e : Lg.𝔤) (c : FF L L ℝ) :
    Ls (curlU Lg (fun _ : Link L => (1 : G))) (tF Lg e c) = tE Lg e (Ls (LT L) c) := by
  rw [curlU_one]
  unfold LT
  rw [Ls_eq, Ls_eq]
  ext l
  obtain ⟨x, μ⟩ := l
  fin_cases μ <;> simp [adjFn, tE, tF, sub_smul]
  all_goals (simp only [show (LinearIsometryEquiv.refl ℝ Lg.𝔤).symm e = e from rfl, show ∀ r : ℝ, (LinearIsometryEquiv.refl ℝ ℝ).symm r = r from fun _ => rfl, sub_smul])

/-! ### the periodisation of a datum on the plane -/

/-- the representative of a site nearest to `0` -/
def lft (y : Sites L) : Z2 := (y.1.valMinAbs, y.2.valMinAbs)

theorem pt_lft (y : Sites L) : pt L (lft y) = y := by
  simp [pt, lft, ZMod.coe_valMinAbs]

theorem lft_le (y : Sites L) : 2 * |(lft y).1| ≤ L ∧ 2 * |(lft y).2| ≤ L := by
  have h1 := ZMod.natAbs_valMinAbs_le y.1
  have h2 := ZMod.natAbs_valMinAbs_le y.2
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  simp only [lft]
  omega

theorem lft_pt {u : Z2} (h : 2 * |u.1| < L ∧ 2 * |u.2| < L) : lft (pt L u) = u := by
  obtain ⟨h1, h2⟩ := h
  have key : ∀ z : ℤ, 2 * |z| < L → (z : ZMod L).valMinAbs = z := by
    intro z hz
    rw [ZMod.valMinAbs_spec]
    have a := le_abs_self z
    have b := neg_abs_le z
    exact ⟨rfl, by constructor <;> omega⟩
  unfold lft pt
  exact Prod.ext (key _ h1) (key _ h2)

theorem only_zero {N n : ℕ} (hN : 2 * n + 3 ≤ N) {u x : ℤ} (hu : 2 * |u| ≤ N)
    (hx : |x - u| ≤ (n : ℤ) + 1) (h0 : (x : ZMod N) = 0) : x = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  refine Int.eq_zero_of_abs_lt_dvd h0 ?_
  have a := abs_sub_abs_le_abs_sub x u
  omega

theorem eval_link {n : ℕ} (hL : 2 * n + 3 ≤ L) (a u : Z2) (x : Lk →₀ ℝ)
    (hu : 2 * |u.1| ≤ L ∧ 2 * |u.2| ≤ L)
    (hx : ∀ l, x l ≠ 0 → |l.1.1 - u.1| ≤ (n : ℤ) + 1 ∧ |l.1.2 - u.2| ≤ (n : ℤ) + 1) (μ : Fin 2) :
    push (ptl L) (Finsupp.mapDomain (sh a) x) (pt L a, μ) = x (0, μ) := by
  classical
  rw [push_apply, ← Finsupp.mapDomain_comp]
  show (x.sum fun l r => Finsupp.single (ptl L (sh a l)) r) (pt L a, μ) = _
  rw [Finsupp.sum_apply, Finsupp.sum]
  have eq : ∀ l : Lk, ptl L (sh a l) = (pt L a, μ) ↔ pt L l.1 = 0 ∧ l.2 = μ := by
    intro l
    simp only [ptl, sh, Prod.mk.injEq, pt_add, add_eq_right]
  rw [sum_eq_single (0, μ)]
  · rw [Finsupp.single_apply, if_pos ((eq _).2 ⟨by simp [pt, Prod.ext_iff], rfl⟩)]
  · intro l hl ne
    rw [Finsupp.single_apply, if_neg]
    intro c
    obtain ⟨c1, c2⟩ := (eq l).1 c
    have h := hx l (Finsupp.mem_support_iff.1 hl)
    have c11 := (Prod.ext_iff.1 c1).1
    have c12 := (Prod.ext_iff.1 c1).2
    refine ne (Prod.ext (Prod.ext ?_ ?_) c2)
    · exact only_zero hL hu.1 h.1 c11
    · exact only_zero hL hu.2 h.2 c12
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, Finsupp.single_zero, Finsupp.zero_apply]

theorem eval_site {n : ℕ} (hL : 2 * n + 3 ≤ L) (a u : Z2) (x : Z2 →₀ ℝ)
    (hu : 2 * |u.1| ≤ L ∧ 2 * |u.2| ≤ L)
    (hx : ∀ z, x z ≠ 0 → |z.1 - u.1| ≤ (n : ℤ) + 1 ∧ |z.2 - u.2| ≤ (n : ℤ) + 1) :
    push (pt L) (Finsupp.mapDomain (· + a) x) (pt L a) = x 0 := by
  classical
  rw [push_apply, ← Finsupp.mapDomain_comp]
  show (x.sum fun z r => Finsupp.single (pt L (z + a)) r) (pt L a) = _
  rw [Finsupp.sum_apply, Finsupp.sum]
  have eq : ∀ z : Z2, pt L (z + a) = pt L a ↔ pt L z = 0 := by
    intro z
    rw [pt_add, add_eq_right]
  rw [sum_eq_single (0 : Z2)]
  · rw [Finsupp.single_apply, if_pos ((eq _).2 (by simp [pt, Prod.ext_iff]))]
  · intro z hz ne
    rw [Finsupp.single_apply, if_neg]
    intro c
    have c1 := (eq z).1 c
    have h := hx z (Finsupp.mem_support_iff.1 hz)
    refine ne (Prod.ext ?_ ?_)
    · exact only_zero hL hu.1 h.1 (Prod.ext_iff.1 c1).1
    · exact only_zero hL hu.2 h.2 (Prod.ext_iff.1 c1).2
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, Finsupp.single_zero, Finsupp.zero_apply]

/-- the density as a bilinear map -/
noncomputable def qzL (S n : ℕ) (κ : ℝ) (x : Z2) : Dat →ₗ[ℝ] Dat →ₗ[ℝ] ℝ :=
  (1 / (2 * (S : ℝ))) • ∑ i ∈ range S, ∑ μ : Fin 2,
      (LinearMap.mul ℝ ℝ).compl₁₂ (Finsupp.lapply (x, μ) ∘ₗ vz S n κ i)
        (Finsupp.lapply (x, μ) ∘ₗ vz S n κ i)
    + (κ / S) • ∑ i ∈ range (S + 1), wt S i • (LinearMap.mul ℝ ℝ).compl₁₂
        (Finsupp.lapply x ∘ₗ pz S n κ i) (Finsupp.lapply x ∘ₗ pz S n κ i)

theorem qzL_apply (S n : ℕ) (κ : ℝ) (x : Z2) (d d' : Dat) :
    qzL S n κ x d d' = qz S n κ x d d' := by
  simp [qzL, qz, Sp, LinearMap.sum_apply]

/-- the data on the plane made of the basic data `δd I u`, `u` in the window -/
noncomputable def Dw (n : ℕ) (c : Fin 3 → Sites L → ℝ) (p : Sites L) : Dat :=
  ∑ k ∈ (univ : Finset (Fin 3)) ×ˢ Win (n + 1), c k.1 (p + pt L k.2) • δd k.1 k.2

theorem qz_Dw (S n : ℕ) (κ : ℝ) (c : Fin 3 → Sites L → ℝ) (p : Sites L) :
    qz S n κ 0 (Dw n c p) (Dw n c p)
      = ∑ k ∈ (univ : Finset (Fin 3)) ×ˢ Win (n + 1),
          ∑ k' ∈ (univ : Finset (Fin 3)) ×ˢ Win (n + 1),
            qz S n κ 0 (δd k.1 k.2) (δd k'.1 k'.2)
              * (c k.1 (p + pt L k.2) * c k'.1 (p + pt L k'.2)) := by
  rw [← qzL_apply]
  unfold Dw
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, qzL_apply,
    mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun k' _ => by ring

/-- the link field made from the three components -/
noncomputable def thF (φ : Fin 3 → Sites L → Lg.𝔤) : EE L L Lg.𝔤 :=
  WithLp.toLp 2 fun l => -φ (if l.2 = 0 then 1 else 2) l.1

/-- the plaquette field -/
noncomputable def ffF (φ : Fin 3 → Sites L → Lg.𝔤) : FF L L Lg.𝔤 := WithLp.toLp 2 fun p => φ 0 p

set_option maxHeartbeats 1600000 in
-- the elaborator's time limit only; the kernel is unaffected
/-- the scalar torus computation: the periodised datum gives back `vz`, `pz` of the window datum -/
theorem scalar_vp (S n : ℕ) (κ : ℝ) (hL : 2 * n + 4 ≤ L) (c : Fin 3 → Sites L → ℝ) (p : Sites L)
    (a : EE L L ℝ) (b : FF L L ℝ)
    (ha : ∀ l, a l = -c (if l.2 = 0 then 1 else 2) l.1) (hb : ∀ z, b z = c 0 z) (i : ℕ) :
    (∀ μ : Fin 2, a (p, μ) + (S : ℝ) • (wG (LT L) S n κ a b (i + 1) (p, μ)
          - wG (LT L) S n κ a b i (p, μ)) = vz S n κ i (Dw n c p) (0, μ))
      ∧ b p + LT L (((i : ℝ) / S) • a + wG (LT L) S n κ a b i) p = pz S n κ i (Dw n c p) 0 := by
  classical
  set ph : Z2 := (p.1.val, p.2.val) with hph
  have hp : pt L ph = p := by simp [pt, hph, ZMod.natCast_zmod_val]
  set D : Sites L → Fin 3 → Dat := fun y I => δd I (ph + lft y) with hD
  set T : Finset (Sites L × Fin 3) := univ with hT
  have trD : ∀ y I, D y I = tr ph (δd I (lft y)) := by
    intro y I; rw [hD]; simp only; rw [tr_δ, add_comm]
  have pp : ∀ y, pt L (ph + lft y) = p + y := fun y => by rw [pt_add, hp, pt_lft]
  have ea : a = ∑ k ∈ T, (c k.2 (p + k.1)) • push (ptl L) (D k.1 k.2).1 := by
    have comp : ∀ (y : Sites L) (I : Fin 3) (l : Link L),
        push (ptl L) (D y I).1 l = if I = (if l.2 = 0 then 1 else 2) ∧ y = l.1 - p then -1 else 0 := by
      intro y I l
      have q : ∀ μ : Fin 2, l = ptl L (ph + lft y, μ) ↔ (y = l.1 - p ∧ l.2 = μ) := by
        intro μ
        simp only [ptl, pp, Prod.ext_iff (x := l)]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; abel, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; abel, h2⟩
      obtain ⟨x, μ⟩ := l
      fin_cases I
      · simp only [hD, δd, map_zero, PiLp.zero_apply]
        rw [if_neg]
        rintro ⟨h, -⟩
        split_ifs at h <;> exact absurd h (by decide)
      · simp only [hD, δd, map_neg, push_single, PiLp.neg_apply, PiLp.single_apply, q]
        fin_cases μ <;> simp
        split_ifs <;> simp
      · simp only [hD, δd, map_neg, push_single, PiLp.neg_apply, PiLp.single_apply, q]
        fin_cases μ <;> simp
        split_ifs <;> simp
    ext l
    rw [ha, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, comp]
    rw [sum_eq_single (l.1 - p, if l.2 = 0 then 1 else 2)]
    · simp
    · intro k _ ne
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      exact ne (Prod.ext h2 h1)
    · intro h; exact absurd (mem_univ _) h
  have eb : b = ∑ k ∈ T, (c k.2 (p + k.1)) • push (pt L) (D k.1 k.2).2 := by
    have comp : ∀ (y : Sites L) (I : Fin 3) (z : Sites L),
        push (pt L) (D y I).2 z = if I = 0 ∧ y = z - p then 1 else 0 := by
      intro y I z
      have q : z = pt L (ph + lft y) ↔ y = z - p := by
        rw [pp]
        constructor
        · intro h; rw [h]; abel
        · intro h; rw [h]; abel
      fin_cases I
      · simp only [hD, δd, push_single, PiLp.single_apply, q]
        simp
      · simp only [hD, δd, map_zero, PiLp.zero_apply]
        simp
      · simp only [hD, δd, map_zero, PiLp.zero_apply]
        rw [if_neg]
        rintro ⟨h, -⟩
        exact absurd h (by decide)
    ext z
    rw [hb, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, comp]
    rw [sum_eq_single (z - p, (0 : Fin 3))]
    · simp
    · intro k _ ne
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      exact ne (Prod.ext h2 h1)
    · intro h; exact absurd (mem_univ _) h
  have ew : ∀ m, wG (LT L) S n κ a b m
      = ∑ k ∈ T, (c k.2 (p + k.1)) • wT L S n κ (push (ptl L) (D k.1 k.2).1)
          (push (pt L) (D k.1 k.2).2) m := by
    intro m
    have h := wG_comb (LT L) (LT L) T (fun k => (c k.2 (p + k.1)) • LinearMap.id)
      (fun k => (c k.2 (p + k.1)) • LinearMap.id) (fun k x => by simp) (fun k v => by simp)
      S κ (fun k => push (ptl L) (D k.1 k.2).1) (fun k => push (pt L) (D k.1 k.2).2) n m
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq] at h
    rw [← ea, ← eb] at h
    exact h
  -- the window
  have win : ∀ (g : Fin 3 → Z2 → ℝ),
      (∀ I u, g I u ≠ 0 → |u.1| ≤ (n : ℤ) + 1 ∧ |u.2| ≤ (n : ℤ) + 1) →
      ∑ k ∈ T, c k.2 (p + k.1) * g k.2 (lft k.1)
        = ∑ k ∈ (univ : Finset (Fin 3)) ×ˢ Win (n + 1), c k.1 (p + pt L k.2) * g k.1 k.2 := by
    intro g hg
    have small : ∀ u ∈ Win (n + 1), 2 * |u.1| < L ∧ 2 * |u.2| < L := by
      intro u hu
      rw [mem_Win] at hu
      push_cast at hu
      omega
    symm
    refine sum_bij_ne_zero (fun k _ _ => (pt L k.2, k.1)) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
    · intro k hk _ k' hk' _ h
      have h1 := (Prod.ext_iff.1 h).1
      have h2 := (Prod.ext_iff.1 h).2
      simp only at h1 h2
      have e := congrArg lft h1
      rw [lft_pt (small _ (mem_product.1 hk).2), lft_pt (small _ (mem_product.1 hk').2)] at e
      exact Prod.ext h2 e
    · intro k _ hne
      have gne : g k.2 (lft k.1) ≠ 0 := right_ne_zero_of_mul hne
      have w : lft k.1 ∈ Win (n + 1) := mem_Win.2 (by exact_mod_cast hg _ _ gne)
      refine ⟨(k.2, lft k.1), mem_product.2 ⟨mem_univ _, w⟩, ?_, ?_⟩
      · simp only [pt_lft]; exact hne
      · simp only [pt_lft]
    · intro k hk _
      simp only
      rw [lft_pt (small _ (mem_product.1 hk).2)]
  have vD : ∀ μ : Fin 2, vz S n κ i (Dw n c p) (0, μ)
      = ∑ k ∈ (univ : Finset (Fin 3)) ×ˢ Win (n + 1),
          c k.1 (p + pt L k.2) * vz S n κ i (δd k.1 k.2) (0, μ) := by
    intro μ
    unfold Dw
    rw [map_sum, Finsupp.finsetSum_apply]
    exact sum_congr rfl fun k _ => by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have pD : pz S n κ i (Dw n c p) 0
      = ∑ k ∈ (univ : Finset (Fin 3)) ×ˢ Win (n + 1),
          c k.1 (p + pt L k.2) * pz S n κ i (δd k.1 k.2) 0 := by
    unfold Dw
    rw [map_sum, Finsupp.finsetSum_apply]
    exact sum_congr rfl fun k _ => by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hL3 : 2 * n + 3 ≤ L := by omega
  constructor
  · intro μ
    have one : ∀ k : Sites L × Fin 3,
        (push (ptl L) (D k.1 k.2).1) (p, μ) + (S : ℝ) * ((wT L S n κ (push (ptl L) (D k.1 k.2).1)
              (push (pt L) (D k.1 k.2).2) (i + 1)) (p, μ)
            - (wT L S n κ (push (ptl L) (D k.1 k.2).1) (push (pt L) (D k.1 k.2).2) i) (p, μ))
          = vz S n κ i (δd k.2 (lft k.1)) (0, μ) := by
      intro k
      have h := congrArg (fun m : EE L L ℝ => m (p, μ)) (v_push L S n κ (D k.1 k.2) i)
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h
      rw [h, trD, vz_tr]
      have h2 := eval_link (n := n) hL3 ph (lft k.1) (vz S n κ i (δd k.2 (lft k.1)))
        (lft_le k.1) (fun l hl => vz_near S n κ k.2 (lft k.1) i l hl) μ
      rwa [hp] at h2
    rw [vD, ← win (fun I u => vz S n κ i (δd I u) (0, μ)) (fun I u h => by
      simpa only [Prod.fst_zero, Prod.snd_zero, zero_sub, abs_neg] using vz_near S n κ I u i (0, μ) h)]
    rw [ew, ew]
    conv_lhs => arg 1; rw [ea]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← one k]; ring
  · have one : ∀ k : Sites L × Fin 3,
        (push (pt L) (D k.1 k.2).2) p + (LT L (((i : ℝ) / S) • push (ptl L) (D k.1 k.2).1
            + wT L S n κ (push (ptl L) (D k.1 k.2).1) (push (pt L) (D k.1 k.2).2) i)) p
          = pz S n κ i (δd k.2 (lft k.1)) 0 := by
      intro k
      have h := congrArg (fun m : FF L L ℝ => m p) (p_push L S n κ (D k.1 k.2) i)
      simp only [PiLp.add_apply] at h
      rw [h, trD, pz_tr]
      have h2 := eval_site (n := n) hL3 ph (lft k.1) (pz S n κ i (δd k.2 (lft k.1)))
        (lft_le k.1) (fun z hz => pz_near S n κ k.2 (lft k.1) i z hz)
      rwa [hp] at h2
    rw [pD, ← win (fun I u => pz S n κ i (δd I u) 0) (fun I u h => by
      simpa only [Prod.fst_zero, Prod.snd_zero, zero_sub, abs_neg] using pz_near S n κ I u i 0 h)]
    have lin : ((i : ℝ) / S) • a + wG (LT L) S n κ a b i
        = ∑ k ∈ T, (c k.2 (p + k.1)) • (((i : ℝ) / S) • push (ptl L) (D k.1 k.2).1
            + wT L S n κ (push (ptl L) (D k.1 k.2).1) (push (pt L) (D k.1 k.2).2) i) := by
      rw [ew]
      conv_lhs => arg 1; rw [ea]
      rw [smul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by rw [smul_add, smul_comm]
    rw [lin, map_sum]
    conv_lhs => arg 1; rw [eb]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, map_smul]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← one k]; ring

/-- **the density at `U = 1`** in terms of the coefficients on the plane -/
theorem qd_one (S n : ℕ) (κ : ℝ) (hL : 2 * n + 4 ≤ L) (φ : Fin 3 → Sites L → Lg.𝔤)
    (p : Sites L) :
    qd Lg (fun _ => 1) S n κ (thF Lg φ) (ffF Lg φ) p
      = ∑ k ∈ (univ : Finset (Fin 3)) ×ˢ Win (n + 1),
          ∑ k' ∈ (univ : Finset (Fin 3)) ×ˢ Win (n + 1),
            qz S n κ 0 (δd k.1 k.2) (δd k'.1 k'.2)
              * ⟪φ k.1 (p + pt L k.2), φ k'.1 (p + pt L k'.2)⟫ := by
  classical
  set e := stdOrthonormalBasis ℝ Lg.𝔤 with he
  set c : Fin (Module.finrank ℝ Lg.𝔤) → Fin 3 → Sites L → ℝ := fun β I y => ⟪e β, φ I y⟫ with hc
  set a : Fin (Module.finrank ℝ Lg.𝔤) → EE L L ℝ :=
    fun β => WithLp.toLp 2 fun l => -c β (if l.2 = 0 then 1 else 2) l.1 with haa
  set b : Fin (Module.finrank ℝ Lg.𝔤) → FF L L ℝ :=
    fun β => WithLp.toLp 2 fun z => c β 0 z with hbb
  have exp : ∀ v : Lg.𝔤, v = ∑ β, ⟪e β, v⟫ • e β := fun v => (e.sum_repr' v).symm
  have nsq : ∀ t : Fin (Module.finrank ℝ Lg.𝔤) → ℝ, ‖∑ β, t β • e β‖ ^ 2 = ∑ β, t β ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq, e.orthonormal.inner_sum]
    exact sum_congr rfl fun β _ => by simp [sq]
  have eθ : thF Lg φ = ∑ β, tE Lg (e β) (a β) := by
    ext l
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    show -φ (if l.2 = 0 then 1 else 2) l.1 = ∑ β, (-c β (if l.2 = 0 then 1 else 2) l.1) • e β
    simp only [neg_smul, sum_neg_distrib, hc]
    rw [← exp]
  have ef : ffF Lg φ = ∑ β, tF Lg (e β) (b β) := by
    ext z
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact exp _
  have ew : ∀ m, wU Lg (fun _ : Link L => (1 : G)) S n κ (thF Lg φ) (ffF Lg φ) m
      = ∑ β, tE Lg (e β) (wG (LT L) S n κ (a β) (b β) m) := by
    intro m
    have h := wG_comb (curlU Lg (fun _ : Link L => (1 : G))) (LT L) univ (fun β => tE Lg (e β))
      (fun β => tF Lg (e β)) (fun β x => curl_tE Lg (e β) x) (fun β v => adj_tF Lg (e β) v)
      S κ a b n m
    rw [← eθ, ← ef] at h
    exact h
  have V : ∀ i (μ : Fin 2), vT Lg (fun _ => 1) S n κ (thF Lg φ) (ffF Lg φ) i (p, μ)
      = ∑ β, (vz S n κ i (Dw n (c β) p) (0, μ)) • e β := by
    intro i μ
    have h : ∀ β, vz S n κ i (Dw n (c β) p) (0, μ) = a β (p, μ)
        + (S : ℝ) * (wG (LT L) S n κ (a β) (b β) (i + 1) (p, μ)
          - wG (LT L) S n κ (a β) (b β) i (p, μ)) := fun β =>
      ((scalar_vp S n κ hL (c β) p (a β) (b β) (fun _ => rfl) (fun _ => rfl) i).1 μ).symm
    unfold vT
    rw [ew, ew]
    conv_lhs => arg 1; rw [eθ]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [← sum_sub_distrib, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun β _ => ?_
    rw [h β]
    show a β (p, μ) • e β + (S : ℝ) • (wG (LT L) S n κ (a β) (b β) (i + 1) (p, μ) • e β
        - wG (LT L) S n κ (a β) (b β) i (p, μ) • e β) = _
    rw [← sub_smul, smul_smul, ← add_smul]
  have P : ∀ i, pT Lg (fun _ => 1) S n κ (thF Lg φ) (ffF Lg φ) i p
      = ∑ β, (pz S n κ i (Dw n (c β) p) 0) • e β := by
    intro i
    have h : ∀ β, pz S n κ i (Dw n (c β) p) 0 = b β p
        + LT L (((i : ℝ) / S) • a β + wG (LT L) S n κ (a β) (b β) i) p := fun β =>
      ((scalar_vp S n κ hL (c β) p (a β) (b β) (fun _ => rfl) (fun _ => rfl) i).2).symm
    have lin : ((i : ℝ) / S) • thF Lg φ
          + wU Lg (fun _ : Link L => (1 : G)) S n κ (thF Lg φ) (ffF Lg φ) i
        = ∑ β, tE Lg (e β) (((i : ℝ) / S) • a β + wG (LT L) S n κ (a β) (b β) i) := by
      rw [ew]
      conv_lhs => arg 1; rw [eθ]
      rw [smul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun β _ => by rw [map_add, map_smul]
    unfold pT
    rw [lin, map_sum]
    conv_lhs => arg 1; rw [ef]
    simp only [curl_tE, WithLp.ofLp_sum, Finset.sum_apply]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun β _ => ?_
    rw [h β, add_smul]
    rfl
  have split : qd Lg (fun _ => 1) S n κ (thF Lg φ) (ffF Lg φ) p
      = ∑ β, qz S n κ 0 (Dw n (c β) p) (Dw n (c β) p) := by
    unfold qd qz Sp
    simp only [V, P, nsq]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    congr 1
    · congr 1
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun μ _ => sum_congr rfl fun β _ => sq _
    · congr 1
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun β _ => by rw [sq]
  rw [split]
  simp only [qz_Dw]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k' _ => ?_
  rw [← mul_sum, ← e.sum_inner_mul_inner]
  exact congrArg _ (sum_congr rfl fun β _ => by
    rw [hc]; simp only; rw [real_inner_comm (e β) (φ k.1 _)])

end
end UVLean.Eb
