/- Job Eb4, part c: the compensators and the exact factorisation
   `k^sym(U,U′) = p_τ(1)^{|links|} e^{−S_cl/τ} E ∏_e 𝒜_e ∏_p ℬ_p`. -/
import LongTable.Eb4b
import LongTable.Eb1

open Finset UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3 UVLean.Chain MeasureTheory
open scoped RealInnerProductSpace

namespace UVLean.Eb
set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L] {D : Gauge G} (Lg : LieData G)

/-! ### the product of the bridges -/

/-- the density of the bridges, one per spatial link; `S = j + 1`, `τ = Sδ` -/
noncomputable def dens (D : Gauge G) (δ τ : ℝ) {j : ℕ} (u : Fin j → (Link L → G)) : ℝ :=
  (∏ i ∈ range (j + 1), qf D δ (uext u i) (uext u (i + 1))) / D.p τ 1 ^ Fintype.card (Link L)

theorem path_one {X : Type*} [One X] [Mul X] {j : ℕ} (u : Fin j → (Link L → G)) (k : ℕ) :
    path (1 : Link L → G) u 1 k = uext u k := by
  cases k with
  | zero => rfl
  | succ k => rfl

noncomputable def kq (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) : Ker (μL L G) :=
  mk (fun p => qf D t p.1 p.2) (cont_qf D hK ht)

theorem kq_mul (hK : KernelFacts D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    kq (L := L) D hK hs * kq D hK ht = kq D hK (add_pos hs ht) := by
  refine Ker.ext fun p => ?_
  obtain ⟨U, V⟩ := p
  show ∫ W : Link L → G, qf D s U W * qf D t W V ∂(μL L G) = qf D (s + t) U V
  have : (haarP G).IsMulLeftInvariant := by unfold haarP; infer_instance
  unfold qf μL
  simp only [← prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (f := fun (e : Link L) (w : G) => D.p s ((U e)⁻¹ * w) * D.p t (w⁻¹ * V e))]
  refine prod_congr rfl fun e _ => ?_
  rw [← hK.semigroup s t hs ht,
    ← integral_mul_left_eq_self (μ := haarP G) (fun w => D.p s ((U e)⁻¹ * w) * D.p t (w⁻¹ * V e)) (U e)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  simp only [inv_mul_cancel_left, mul_inv_rev, mul_assoc]

theorem kq_kmul (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) : ∀ (j : ℕ) {t : ℝ} (ht : 0 < t),
    Ker.kmul (kq (L := L) D hK hδ) j (kq D hK ht)
      = kq D hK (show 0 < j * δ + t by positivity) := by
  intro j
  induction j with
  | zero =>
    intro t ht
    refine Ker.ext fun p => ?_
    show qf D t p.1 p.2 = qf D ((0 : ℕ) * δ + t) p.1 p.2
    rw [Nat.cast_zero, zero_mul, zero_add]
  | succ j ih =>
    intro t ht
    show Ker.kmul (kq (L := L) D hK hδ) j (kq D hK hδ * kq D hK ht) = _
    rw [kq_mul hK hδ ht, ih]
    refine Ker.ext fun p => ?_
    show qf D (j * δ + (δ + t)) p.1 p.2 = qf D ((j + 1 : ℕ) * δ + t) p.1 p.2
    congr 1
    push_cast; ring

/-- **`E 1 = 1`** -/
theorem E_one (hK : KernelFacts D) {δ τ : ℝ} (hδ : 0 < δ) (j : ℕ) (hτ : τ = (j + 1 : ℕ) * δ) :
    ∫ u, dens (L := L) D δ τ u ∂(Measure.pi fun _ : Fin j => μL L G) = 1 := by
  have h := kmul_ev (kq (L := L) D hK hδ) j (kq D hK hδ) 1 1
  rw [kq_kmul hK hδ j hδ] at h
  have l : (kq (L := L) D hK (show 0 < j * δ + δ by positivity)).ev (1, 1)
      = D.p τ 1 ^ Fintype.card (Link L) := by
    show qf D (j * δ + δ) (1 : Link L → G) 1 = _
    have : (j : ℝ) * δ + δ = τ := by rw [hτ]; push_cast; ring
    unfold qf
    rw [this]
    simp only [Pi.one_apply, inv_one, mul_one, prod_const, card_univ]
  rw [l] at h
  have r : ∀ u : Fin j → (Link L → G),
      (∏ i ∈ range j, (kq (L := L) D hK hδ).ev (path 1 u 1 i, path 1 u 1 (i + 1)))
        * (kq (L := L) D hK hδ).ev (path 1 u 1 j, 1)
      = ∏ i ∈ range (j + 1), qf D δ (uext u i) (uext u (i + 1)) := by
    intro u
    have p1 : ∀ k, path (1 : Link L → G) u 1 k = uext u k := fun k => by cases k <;> rfl
    have last : uext u (j + 1) = 1 := by simp [uext]
    rw [prod_range_succ, last]
    simp only [p1]
    rfl
  simp only [r] at h
  unfold dens
  rw [integral_div, ← h, div_self]
  exact pow_ne_zero _ (hK.pos τ (by rw [hτ]; positivity) 1).ne'

theorem plaq_eq_holS (V : Link L → G) (p : Sites L) : plaq V p = holS V p := by
  have h0 : shift 0 p = p + e0 := by
    unfold shift e0; rw [if_pos rfl]; ext <;> simp
  have h1 : shift 1 p = p + e1 := by
    unfold shift e1; rw [if_neg one_ne_zero]; ext <;> simp
  unfold plaq holS
  rw [h0, h1]

/-! ### compensators -/

variable (U : Link L → G) (j m : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (f : FF L L Lg.𝔤)

/-- `y_i = Log u_i` -/
noncomputable def yF {j : ℕ} (u : Fin j → (Link L → G)) (i : ℕ) : EE L L Lg.𝔤 :=
  WithLp.toLp 2 fun l => Lg.Log (uext u i l)

/-- `Λ_e` -/
noncomputable def LamE (τ : ℝ) (u : Fin j → (Link L → G)) (l : Link L) : ℝ :=
  1 / (τ * (j + 1 : ℕ)) * ∑ i ∈ Ioo 0 (j + 1),
    ⟪(((j + 1 : ℕ) : ℝ) ^ 2) • (wU Lg U (j + 1) (m + 1) κ θ f (i + 1) l
        - (2 : ℝ) • wU Lg U (j + 1) (m + 1) κ θ f i l
        + wU Lg U (j + 1) (m + 1) κ θ f (i - 1) l), yF Lg u i l⟫

/-- `Λ_p` -/
noncomputable def LamP (τ : ℝ) (u : Fin j → (Link L → G)) (p : Sites L) : ℝ :=
  2 * κ / τ * (1 / ((j + 1 : ℕ) : ℝ) * Sp (j + 1) fun i =>
    ⟪PhiF Lg U (j + 1) m κ θ f i p, curlU Lg U (yF Lg u i) p⟫)

theorem yF_ends (u : Fin j → (Link L → G)) : yF Lg u 0 = 0 ∧ yF Lg u (j + 1) = 0 := by
  have h0 : uext u 0 = 1 := rfl
  have h1 : uext u (j + 1) = 1 := by simp [uext]
  constructor
  · ext l; show Lg.Log (uext u 0 l) = 0; rw [h0]; exact Lg.Log_one
  · ext l; show Lg.Log (uext u (j + 1) l) = 0; rw [h1]; exact Lg.Log_one

theorem sp_interior (S : ℕ) (hS : 0 < S) (g : ℕ → ℝ) (h0 : g 0 = 0) (h1 : g S = 0) :
    Sp S g = ∑ i ∈ Ioo 0 S, g i := by
  unfold Sp
  have : range (S + 1) = insert 0 (insert S (Ioo 0 S)) := by
    ext k; simp only [mem_range, mem_insert, mem_Ioo]; omega
  rw [this, sum_insert, sum_insert, h0, h1, mul_zero, mul_zero, zero_add, zero_add]
  · refine sum_congr rfl fun i hi => ?_
    have := mem_Ioo.1 hi
    unfold wt
    rw [if_neg (by omega), one_mul]
  · simp
  · simp only [mem_insert, mem_Ioo]; omega

/-- **`Σ_e Λ_e = Σ_p Λ_p`, exactly** -/
theorem lam_sum (τ : ℝ) (u : Fin j → (Link L → G)) :
    ∑ l, LamE Lg U j m κ θ f τ u l = ∑ p, LamP Lg U j m κ θ f τ u p := by
  have key : ∀ i ∈ Ioo 0 (j + 1),
      ∑ l : Link L, ⟪(((j + 1 : ℕ) : ℝ) ^ 2) • (wU Lg U (j + 1) (m + 1) κ θ f (i + 1) l
          - (2 : ℝ) • wU Lg U (j + 1) (m + 1) κ θ f i l
          + wU Lg U (j + 1) (m + 1) κ θ f (i - 1) l), yF Lg u i l⟫
        = 2 * κ * ∑ p : Sites L, ⟪PhiF Lg U (j + 1) m κ θ f i p, curlU Lg U (yF Lg u i) p⟫ := by
    intro i hi
    have hi' := mem_Ioo.1 hi
    have e := w_two_eq Lg U (j + 1) κ θ f (Nat.succ_pos j) m i hi'.1 (by omega)
    have h := congrArg (fun v : EE L L Lg.𝔤 => ⟪v, yF Lg u i⟫) e
    rw [real_inner_smul_left _ _ (2 * κ)] at h
    have adj : ⟪Ls (curlU Lg U) (PhiF Lg U (j + 1) m κ θ f i), yF Lg u i⟫
        = ⟪PhiF Lg U (j + 1) m κ θ f i, curlU Lg U (yF Lg u i)⟫ :=
      LinearMap.adjoint_inner_left _ _ _
    rw [adj, PiLp.inner_apply, PiLp.inner_apply] at h
    exact h
  have sp : ∀ p : Sites L, Sp (j + 1) (fun i =>
        ⟪PhiF Lg U (j + 1) m κ θ f i p, curlU Lg U (yF Lg u i) p⟫)
      = ∑ i ∈ Ioo 0 (j + 1), ⟪PhiF Lg U (j + 1) m κ θ f i p, curlU Lg U (yF Lg u i) p⟫ := by
    intro p
    refine sp_interior _ (Nat.succ_pos j) _ ?_ ?_
    · rw [(yF_ends Lg j u).1, map_zero]; exact inner_zero_right _
    · rw [(yF_ends Lg j u).2, map_zero]; exact inner_zero_right _
  unfold LamE LamP
  rw [← mul_sum, sum_comm, sum_congr rfl key]
  simp only [sp]
  rw [← mul_sum, ← mul_sum, ← mul_sum, sum_comm (s := (univ : Finset (Sites L)))]
  ring

/-! ### the factors -/

variable (D) in
/-- `𝒜_e` -/
noncomputable def Afac (δ τ : ℝ) (u : Fin j → (Link L → G)) (l : Link L) : ℝ :=
  (∏ i ∈ range (j + 1),
      D.p δ (Lg.expo ((1 / ((j + 1 : ℕ) : ℝ)) • xiF Lg U (j + 1) (m + 1) κ θ f i l)
          * (uext u (i + 1) l * (uext u i l)⁻¹))
        / D.p δ (uext u (i + 1) l * (uext u i l)⁻¹))
    * Real.exp (1 / (2 * τ) * (1 / ((j + 1 : ℕ) : ℝ)
          * ∑ i ∈ range (j + 1), ‖xiF Lg U (j + 1) (m + 1) κ θ f i l‖ ^ 2)
        - LamE Lg U j m κ θ f τ u l)

variable (D) in
/-- `ℬ_p` -/
noncomputable def Bfac (c τ : ℝ) (u : Fin j → (Link L → G)) (p : Sites L) : ℝ :=
  Real.exp (-(c ^ 2 / τ) * (1 / ((j + 1 : ℕ) : ℝ) * Sp (j + 1) fun i =>
      D.f (holS (xF Lg U (j + 1) (m + 1) κ θ f i * uext u i) p)
        - D.f (holS (xF Lg U (j + 1) (m + 1) κ θ f i) p))
    + LamP Lg U j m κ θ f τ u p)

variable (D) in
/-- `S_cl` -/
noncomputable def Scl (c : ℝ) : ℝ :=
  1 / ((j + 1 : ℕ) : ℝ) * ∑ i ∈ range (j + 1),
      (1 / 2) * ∑ l : Link L, ‖xiF Lg U (j + 1) (m + 1) κ θ f i l‖ ^ 2
    + c ^ 2 * (1 / ((j + 1 : ℕ) : ℝ) * Sp (j + 1) fun i =>
        ∑ p : Sites L, D.f (holS (xF Lg U (j + 1) (m + 1) κ θ f i) p))

theorem sp_sub (S : ℕ) (g h : ℕ → ℝ) : Sp S (fun i => g i - h i) = Sp S g - Sp S h := by
  unfold Sp
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem sp_fsum {ι : Type*} (S : ℕ) (s : Finset ι) (g : ι → ℕ → ℝ) :
    ∑ p ∈ s, Sp S (g p) = Sp S (fun i => ∑ p ∈ s, g p i) := by
  unfold Sp
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [mul_sum]

/-- **4c.** The exact factorisation of one time step. -/
theorem factorisation (hK : KernelFacts D) (hP : PlaqFacts D) {C : ℝ} (hC : Chart Lg C)
    (U' : Link L → G) {δ τ lam c M : ℝ} (hδ : 0 < δ) (hτ : τ = (j + 1 : ℕ) * δ)
    (hl : lam * τ ^ 2 = c ^ 2) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (hM : 0 ≤ M) (hM1 : M ≤ 1 / 300)
    (hnear : ∀ l, Lg.dist1 ((U l)⁻¹ * U' l) < 1 / 4)
    (hθ : ∀ l, ‖thU Lg U U' l‖ ≤ M) (hF : ∀ p, ‖FU Lg U p‖ ≤ M) :
    (kStepSym (L := L) D hK hP lam hδ j).ev (U, U')
      = D.p τ 1 ^ Fintype.card (Link L)
        * Real.exp (-Scl D Lg U j m κ (thU Lg U U') (FU Lg U) c / τ)
        * ∫ u, (∏ l, Afac D Lg U j m κ (thU Lg U U') (FU Lg U) δ τ u l)
            * (∏ p, Bfac D Lg U j m κ (thU Lg U U') (FU Lg U) c τ u p)
            * dens D δ τ u ∂(Measure.pi fun _ : Fin j => μL L G) := by
  set θ := thU Lg U U' with hθd
  set f := FU Lg U with hfd
  set x := xF Lg U (j + 1) (m + 1) κ θ f with hx
  have τpos : 0 < τ := by rw [hτ]; positivity
  have small : ∀ e : Link L, Small Lg θ f e (m + 1) M :=
    fun e l _ => ⟨hθ l, fun p _ => hF p⟩
  rw [kStepSym_eq hK hP lam hδ, shift_integral (fun i => x (i.val + 1)), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only []
  set X := path U (fun i => x (i.val + 1) * u i) U' with hXd
  have X_eq : ∀ k, k ≤ j + 1 → X k = x k * uext u k := by
    intro k hk
    cases k with
    | zero =>
      have h1 : x 0 = U := funext fun l => xF_zero Lg U (j + 1) (m + 1) κ θ f (Nat.succ_pos j) l
      show U = x 0 * 1
      rw [h1, mul_one]
    | succ k =>
      by_cases h : k < j
      · simp only [hXd, path, uext, dite_eq_left h]
      · have hkj : k = j := by omega
        have h1 : x (j + 1) = U' := funext fun l =>
          xF_last Lg U (j + 1) (m + 1) κ f (Nat.succ_pos j) U' l (hnear l)
        have h2 : uext u (k + 1) = 1 := by simp [uext, h]
        rw [h2, mul_one, hkj, h1]
        exact path_last _ _ _
  have step : ∀ i ∈ range (j + 1), qf D δ (X i) (X (i + 1))
      = ∏ l : Link L, D.p δ (Lg.expo ((1 / ((j + 1 : ℕ) : ℝ)) • xiF Lg U (j + 1) (m + 1) κ θ f i l)
          * (uext u (i + 1) l * (uext u i l)⁻¹)) := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [X_eq i (by omega), X_eq (i + 1) (by omega)]
    unfold qf
    refine prod_congr rfl fun l _ => ?_
    have ex := expo_xi Lg U (j + 1) κ θ f hC (e := l) (m := m) (M := M) (Nat.succ_pos j) hκ0 hκ1 hM
      hM1 (small l) i (by omega)
    rw [ex, ← hK.conj δ (((x i * uext u i) l)⁻¹ * (x (i + 1) * uext u (i + 1)) l) (uext u i l)]
    congr 1
    simp only [Pi.mul_apply, hx]
    group
  have gq : ∀ i ∈ range (j + 1), ∏ l : Link L, D.p δ (uext u (i + 1) l * (uext u i l)⁻¹)
      = qf D δ (uext u i) (uext u (i + 1)) := by
    intro i _
    unfold qf
    refine prod_congr rfl fun l _ => ?_
    rw [← hK.conj δ ((uext u i l)⁻¹ * uext u (i + 1) l) (uext u i l)]
    congr 1
    group
  set Q := ∏ i ∈ range (j + 1), qf D δ (uext u i) (uext u (i + 1)) with hQ
  set R : Link L → ℝ := fun l => ∏ i ∈ range (j + 1),
      D.p δ (Lg.expo ((1 / ((j + 1 : ℕ) : ℝ)) • xiF Lg U (j + 1) (m + 1) κ θ f i l)
          * (uext u (i + 1) l * (uext u i l)⁻¹))
        / D.p δ (uext u (i + 1) l * (uext u i l)⁻¹) with hR
  have prodq : ∏ i ∈ range (j + 1), qf D δ (X i) (X (i + 1)) = (∏ l, R l) * Q := by
    rw [prod_congr rfl step, hQ, ← prod_congr rfl gq, prod_comm,
      prod_comm (s := range (j + 1)) (t := (univ : Finset (Link L))), ← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    rw [hR]
    simp only []
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [div_mul_cancel₀]
    exact (hK.pos δ hδ _).ne'
  have pz : D.p τ 1 ^ Fintype.card (Link L) ≠ 0 := pow_ne_zero _ (hK.pos τ τpos 1).ne'
  have pA : ∏ l, Afac D Lg U j m κ θ f δ τ u l
      = (∏ l, R l) * Real.exp (∑ l, (1 / (2 * τ) * (1 / ((j + 1 : ℕ) : ℝ)
          * ∑ i ∈ range (j + 1), ‖xiF Lg U (j + 1) (m + 1) κ θ f i l‖ ^ 2)
        - LamE Lg U j m κ θ f τ u l)) := by
    rw [Real.exp_sum, ← prod_mul_distrib]
    rfl
  have pB : ∏ p, Bfac D Lg U j m κ θ f c τ u p
      = Real.exp (∑ p : Sites L, (-(c ^ 2 / τ) * (1 / ((j + 1 : ℕ) : ℝ) * Sp (j + 1) fun i =>
            D.f (holS (x i * uext u i) p) - D.f (holS (x i) p))
          + LamP Lg U j m κ θ f τ u p)) := by
    rw [Real.exp_sum]
    rfl
  have expo : -δ * lam * Sp (j + 1) (fun i => Vp D (X i))
      = -Scl D Lg U j m κ θ f c / τ
        + ∑ l : Link L, (1 / (2 * τ) * (1 / ((j + 1 : ℕ) : ℝ)
              * ∑ i ∈ range (j + 1), ‖xiF Lg U (j + 1) (m + 1) κ θ f i l‖ ^ 2)
            - LamE Lg U j m κ θ f τ u l)
        + ∑ p : Sites L, (-(c ^ 2 / τ) * (1 / ((j + 1 : ℕ) : ℝ) * Sp (j + 1) fun i =>
              D.f (holS (x i * uext u i) p) - D.f (holS (x i) p))
            + LamP Lg U j m κ θ f τ u p) := by
    have V : Sp (j + 1) (fun i => Vp D (X i))
        = Sp (j + 1) (fun i => ∑ p : Sites L, D.f (holS (x i * uext u i) p)) := by
      refine Sp_congr _ fun i hi => ?_
      rw [X_eq i hi]
      exact sum_congr rfl fun p _ => by rw [plaq_eq_holS]
    have a := action_eq (S := j + 1) (Nat.succ_pos j) hδ hτ hl
      (fun i => ∑ p : Sites L, D.f (holS (x i * uext u i) p))
    rw [V]
    have lhs : -δ * lam * Sp (j + 1) (fun i => ∑ p : Sites L, D.f (holS (x i * uext u i) p))
        = -(c ^ 2 / τ * ((1 / ((j + 1 : ℕ) : ℝ))
          * Sp (j + 1) (fun i => ∑ p : Sites L, D.f (holS (x i * uext u i) p)))) := by
      rw [← a]; ring
    rw [lhs, sum_sub_distrib, sum_add_distrib, lam_sum Lg U j m κ θ f τ u]
    have s1 : ∑ l : Link L, (1 / (2 * τ) * (1 / ((j + 1 : ℕ) : ℝ)
          * ∑ i ∈ range (j + 1), ‖xiF Lg U (j + 1) (m + 1) κ θ f i l‖ ^ 2))
        = (1 / ((j + 1 : ℕ) : ℝ) * ∑ i ∈ range (j + 1),
            (1 / 2) * ∑ l : Link L, ‖xiF Lg U (j + 1) (m + 1) κ θ f i l‖ ^ 2) / τ := by
      rw [← mul_sum, ← mul_sum, sum_comm, ← mul_sum]
      ring
    have s2 : ∑ p : Sites L, (-(c ^ 2 / τ) * (1 / ((j + 1 : ℕ) : ℝ) * Sp (j + 1) fun i =>
          D.f (holS (x i * uext u i) p) - D.f (holS (x i) p)))
        = -(c ^ 2 / τ) * (1 / ((j + 1 : ℕ) : ℝ)
          * (Sp (j + 1) (fun i => ∑ p : Sites L, D.f (holS (x i * uext u i) p))
            - Sp (j + 1) (fun i => ∑ p : Sites L, D.f (holS (x i) p)))) := by
      rw [← mul_sum, ← mul_sum, sp_fsum, ← sp_sub]
      congr 3
      funext i
      rw [sum_sub_distrib]
    rw [s1, s2]
    unfold Scl
    rw [← hx]
    ring
  rw [prodq, expo, pA, pB]
  unfold dens
  rw [← hQ, Real.exp_add, Real.exp_add]
  field_simp

/-! ### covariance of the data -/

section cov
variable {a b : ℕ} [NeZero a] [NeZero b]

theorem thU_cov (h : Curl2.P a b → G) (U U' : LinkS a b → G)
    (hn : ∀ l, Lg.dist1 ((U l)⁻¹ * U' l) < 1 / 4) :
    thU Lg (gactS h U) (gactS h U') = gaugeY Lg h (thU Lg U U') := by
  ext l
  show Lg.Log ((gactS h U l)⁻¹ * gactS h U' l)
    = Lg.Ad (h (l.1 + eμ l.2)) (Lg.Log ((U l)⁻¹ * U' l))
  rw [← Lg.Log_conj _ _ (hn l)]
  congr 1
  unfold gactS
  group

theorem holS_gact (h : Curl2.P a b → G) (U : LinkS a b → G) (p : Curl2.P a b) :
    holS (gactS h U) p = h p * holS U p * (h p)⁻¹ := by
  have h0 : (eμ 0 : Curl2.P a b) = e0 := by simp [eμ]
  have h1 : (eμ 1 : Curl2.P a b) = e1 := by simp [eμ]
  have c : p + e1 + e0 = p + e0 + e1 := by abel
  unfold holS gactS
  simp only [h0, h1, c]
  group

theorem FU_cov (h : Curl2.P a b → G) (U : LinkS a b → G)
    (hn : ∀ p, Lg.dist1 (holS U p) < 1 / 4) :
    FU Lg (gactS h U) = gaugeF Lg h (FU Lg U) := by
  ext p
  show Lg.Log (holS (gactS h U) p) = Lg.Ad (h p) (Lg.Log (holS U p))
  rw [holS_gact, Lg.Log_conj _ _ (hn p)]

end cov

/-! ### both groups; the hypotheses of the factorisation can all hold -/

theorem factorisation_sat_data (Lg : LieData G) :
    (∀ l : Link L, Lg.dist1 (((1 : Link L → G) l)⁻¹ * (1 : Link L → G) l) < 1 / 4) ∧
    (∀ l : Link L, ‖thU Lg (1 : Link L → G) 1 l‖ ≤ 0) ∧
    (∀ p : Sites L, ‖FU Lg (1 : Link L → G) p‖ ≤ 0) := by
  refine ⟨fun l => ?_, fun l => ?_, fun p => ?_⟩
  · simp [Lg.dist1_one]
  · show ‖Lg.Log ((1 : G)⁻¹ * 1)‖ ≤ 0
    simp [Lg.Log_one]
  · have h : holS (1 : Link L → G) p = 1 := by simp [holS]
    show ‖Lg.Log (holS (1 : Link L → G) p)‖ ≤ 0
    simp [h, Lg.Log_one]

/-- the identity for `U(1)` at `U = U′ = 1`, all hypotheses discharged -/
theorem factorisation_sat_U1 (L : ℕ) [NeZero L] :
    (kStepSym (L := L) U1 U1k.kernelFacts_U1 U1_plaq 1 one_pos 0).ev (1, 1)
      = U1.p 1 1 ^ Fintype.card (Link L)
        * Real.exp (-Scl U1 lieU1 1 0 0 (1 / 16) (thU (a := L) (b := L) lieU1 (1 : Link L → Circle) 1) (FU (a := L) (b := L) lieU1 (1 : Link L → Circle)) 1 / 1)
        * ∫ u, (∏ l, Afac U1 lieU1 1 0 0 (1 / 16) (thU (a := L) (b := L) lieU1 (1 : Link L → Circle) 1) (FU (a := L) (b := L) lieU1 (1 : Link L → Circle)) 1 1 u l)
            * (∏ p, Bfac U1 lieU1 1 0 0 (1 / 16) (thU (a := L) (b := L) lieU1 (1 : Link L → Circle) 1) (FU (a := L) (b := L) lieU1 (1 : Link L → Circle)) 1 1 u p)
            * dens U1 1 1 u ∂(Measure.pi fun _ : Fin 0 => μL L Circle) := by
  have h := factorisation_sat_data (L := L) lieU1
  exact factorisation lieU1 1 0 0 (1 / 16) U1k.kernelFacts_U1 U1_plaq chart_U1 1 (δ := 1)
    (τ := 1) (lam := 1) (c := 1) (M := 0) one_pos (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl (by norm_num) h.1 h.2.1 h.2.2

/-- the same for `SU(2)` -/
theorem factorisation_sat_SU2 (L : ℕ) [NeZero L] :
    (kStepSym (L := L) SU2 SU2k.kernelFacts_SU2 SU2_plaq 1 one_pos 0).ev (1, 1)
      = SU2.p 1 1 ^ Fintype.card (Link L)
        * Real.exp (-Scl SU2 lieSU2 1 0 0 (1 / 16) (thU (a := L) (b := L) lieSU2 (1 : Link L → S3) 1) (FU (a := L) (b := L) lieSU2 (1 : Link L → S3)) 1 / 1)
        * ∫ u, (∏ l, Afac SU2 lieSU2 1 0 0 (1 / 16) (thU (a := L) (b := L) lieSU2 (1 : Link L → S3) 1) (FU (a := L) (b := L) lieSU2 (1 : Link L → S3)) 1 1 u l)
            * (∏ p, Bfac SU2 lieSU2 1 0 0 (1 / 16) (thU (a := L) (b := L) lieSU2 (1 : Link L → S3) 1) (FU (a := L) (b := L) lieSU2 (1 : Link L → S3)) 1 1 u p)
            * dens SU2 1 1 u ∂(Measure.pi fun _ : Fin 0 => μL L S3) := by
  have h := factorisation_sat_data (L := L) lieSU2
  obtain ⟨C, hC⟩ := chart_SU2
  exact factorisation lieSU2 1 0 0 (1 / 16) SU2k.kernelFacts_SU2 SU2_plaq hC 1 (δ := 1)
    (τ := 1) (lam := 1) (c := 1) (M := 0) one_pos (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl (by norm_num) h.1 h.2.1 h.2.2

end UVLean.Eb
