/- Job Eb2, part 2e: the bridge and its fixed-time bounds.  No `sorry`. -/
import LongTable.Eb2b
import LongTable.SU2Final

open MeasureTheory Set
open scoped ENNReal

namespace UVLean.Eb

open UVLean.Rp

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {d : G → ℝ} {D0 : ℕ}

/-- Bridge expectation with `S = n+1` steps: the free coordinates are `g_0 … g_{n-1}` and the
closing step is `g_n = u_n⁻¹`, of density `p_δ(u_n⁻¹) = p_δ(u_n)`. -/
noncomputable def brE (D : Gauge G) (δ : ℝ) (n : ℕ) (φ : (Fin n → G) → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, φ x * pE D δ (U x n) ∂(fw D δ n)) / pE D ((n + 1) * δ) 1

theorem pE_ne_zero (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) (g : G) : pE D t g ≠ 0 :=
  (ENNReal.ofReal_pos.2 (hK.pos t ht g)).ne'

theorem pE_ne_top (t : ℝ) (g : G) : pE D t g ≠ ∞ := ENNReal.ofReal_ne_top

/-- the normalisation: `brE 1 = 1` -/
theorem brE_one (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    brE D δ n (fun _ => 1) = 1 := by
  unfold brE
  have h : ∫⁻ x, pE D δ (U x n) ∂(fw D δ n) = pE D ((n + 1) * δ) 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [lint_fw_zero]; simp [U]
    · have hn : (0 : ℝ) < n := by exact_mod_cast h
      rw [lint_one hK hδ n h _ (meas_pE hK hδ)]
      have := semi' hK (mul_pos hn hδ) hδ (1 : G)
      simp only [mul_one] at this
      rw [this]; congr 1; ring
  simp only [one_mul, h]
  have : (0 : ℝ) < (n + 1) * δ := by positivity
  exact ENNReal.div_self (pE_ne_zero hK this 1) (pE_ne_top _ _)

/-- the density of an intermediate value of the bridge: `p_s p_{τ-s} / p_τ(1)` -/
noncomputable def mdens (D : Gauge G) (τ s : ℝ) (a : G) : ℝ≥0∞ :=
  pE D s a * pE D (τ - s) a / pE D τ 1

/-- **marginal of `u_i`** -/
theorem br_u (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    brE D δ n (fun x => f (U x i))
      = ∫⁻ a, mdens D ((n + 1) * δ) (i * δ) a * f a ∂(haarP G) := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have key : ∫⁻ x, f (U x i) * pE D δ (U x n) ∂(fw D δ n)
      = ∫⁻ a, (pE D (i * δ) a * pE D ((n + 1) * δ - i * δ) a) * f a ∂(haarP G) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hin
    rcases Nat.eq_zero_or_pos m with h | hm
    · subst h
      have e : (((i + 0 : ℕ) : ℝ) + 1) * δ - i * δ = δ := by push_cast; ring
      have mm : Measurable fun a => f a * pE D δ a := hf.mul (meas_pE hK hδ)
      rw [e, Nat.add_zero, lint_one hK hδ i hi _ mm]
      exact lintegral_congr (fun a => by ring)
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have e : (((i + m : ℕ) : ℝ) + 1) * δ - i * δ = m * δ + δ := by push_cast; ring
      have mm : Measurable fun z : G × G => f z.1 * pE D δ z.2 :=
        (hf.comp measurable_fst).mul ((meas_pE hK hδ).comp measurable_snd)
      rw [e, lint_two hK hδ hi m hm (fun a v => f a * pE D δ v) mm]
      refine lintegral_congr (fun a => ?_)
      have e2 : ∫⁻ b, pE D (m * δ) b * (f a * pE D δ (b * a)) ∂(haarP G)
          = f a * pE D (m * δ + δ) a := by
        have m1 : Measurable fun b => pE D (m * δ) b * pE D δ (b * a) :=
          (meas_pE hK (mul_pos hm0 hδ)).mul ((meas_pE hK hδ).comp (measurable_mul_const a))
        rw [← semi' hK (mul_pos hm0 hδ) hδ a, ← lintegral_const_mul _ m1]
        exact lintegral_congr (fun b => by ring)
      rw [e2]; ring
  unfold brE mdens
  rw [key]
  have hτ : (0 : ℝ) < (n + 1) * δ := by positivity
  have mm : Measurable fun a => pE D (i * δ) a * pE D ((n + 1) * δ - i * δ) a * f a := by
    have h2 : (0 : ℝ) < (n + 1) * δ - i * δ := by
      have : (i : ℝ) ≤ n := by exact_mod_cast hin
      nlinarith
    exact ((meas_pE hK (mul_pos hi0 hδ)).mul (meas_pE hK h2)).mul hf
  rw [ENNReal.div_eq_inv_mul, ← lintegral_const_mul _ mm]
  refine lintegral_congr (fun a => ?_)
  rw [ENNReal.div_eq_inv_mul]; ring

/-! ### single steps -/

theorem U_rot {n : ℕ} (g : Fin (n + 1) → G) :
    U (g ∘ finRotate (n + 1)) (n + 1) = g 0 * U g (n + 1) * (g 0)⁻¹ := by
  have h : ∀ k, k ≤ n → U (g ∘ finRotate (n + 1)) k = U g (k + 1) * (g 0)⁻¹ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : 0 < n + 1 := Nat.succ_pos n
      show (1 : G) = ((if h : 0 < n + 1 then g ⟨0, h⟩ else 1) * 1) * (g 0)⁻¹
      rw [dite_eq_left h0, mul_one, show (⟨0, h0⟩ : Fin (n + 1)) = 0 from rfl, mul_inv_cancel]
    | succ k ih =>
      intro hk
      have h1 : k < n + 1 := by omega
      have h2 : k + 1 < n + 1 := by omega
      have e : finRotate (n + 1) ⟨k, h1⟩ = ⟨k + 1, h2⟩ := by
        apply finRotate_of_lt; omega
      show (if h : k < n + 1 then (g ∘ finRotate (n + 1)) ⟨k, h⟩ else 1)
          * U (g ∘ finRotate (n + 1)) k
        = ((if h : k + 1 < n + 1 then g ⟨k + 1, h⟩ else 1) * U g (k + 1)) * (g 0)⁻¹
      rw [dite_eq_left h1, dite_eq_left h2, ih (by omega), Function.comp_apply, e, mul_assoc]
  have hl : n < n + 1 := Nat.lt_succ_self n
  show (if h : n < n + 1 then (g ∘ finRotate (n + 1)) ⟨n, h⟩ else 1)
      * U (g ∘ finRotate (n + 1)) n = _
  have e : finRotate (n + 1) ⟨n, hl⟩ = 0 := by
    have : (⟨n, hl⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [this, finRotate_last]
  rw [dite_eq_left hl, h n le_rfl, Function.comp_apply, e, mul_assoc]

/-- cyclic relabelling of the free coordinates preserves the bridge numerator -/
theorem lint_rot (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {f : (Fin (n + 1) → G) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f (x ∘ finRotate (n + 1)) * pE D δ (U x (n + 1)) ∂(fw D δ (n + 1))
      = ∫⁻ x, f x * pE D δ (U x (n + 1)) ∂(fw D δ (n + 1)) := by
  have := nu_prob hK hδ
  have mp := measurePreserving_piCongrLeft (α := fun _ : Fin (n + 1) => G)
    (fun _ => nu D δ) (finRotate (n + 1)).symm
  have e : ∀ x : Fin (n + 1) → G,
      MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => G) (finRotate (n + 1)).symm x
        = x ∘ finRotate (n + 1) := by
    intro x
    funext b
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n + 1) => G)
      (finRotate (n + 1)).symm x (finRotate (n + 1) b)
    simpa using this
  have m1 : Measurable fun x : Fin (n + 1) → G => f x * pE D δ (U x (n + 1)) :=
    hf.mul ((meas_pE hK hδ).comp (meas_U _))
  unfold fw
  rw [← mp.lintegral_comp m1]
  refine lintegral_congr (fun x => ?_)
  simp only [e, U_rot, pE_conj hK]

/-- the common density of one step of the bridge -/
theorem br_g (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    brE D δ n (fun x => f (x j)) = ∫⁻ a, mdens D ((n + 1) * δ) δ a * f a ∂(haarP G) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have key : ∫⁻ x, f (x j) * pE D δ (U x (n + 1)) ∂(fw D δ (n + 1))
      = ∫⁻ a, pE D δ a * pE D ((n + 1) * δ) a * f a ∂(haarP G) := by
    -- every coordinate gives the same value as the last one
    have same : ∀ i : Fin (n + 1),
        ∫⁻ x, f (x i) * pE D δ (U x (n + 1)) ∂(fw D δ (n + 1))
          = ∫⁻ x, f (x 0) * pE D δ (U x (n + 1)) ∂(fw D δ (n + 1)) := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have h := lint_rot hK hδ (f := fun x : Fin (n + 1) → G => f (x i.castSucc))
          (hf.comp (measurable_pi_apply _))
        have e : finRotate (n + 1) i.castSucc = i.succ := by
          exact finRotate_of_lt i.isLt
        simp only [Function.comp_apply, e] at h
        rw [h, ih]
    rw [same j, ← same (Fin.last n)]
    have mf : Measurable fun x : Fin (n + 1) → G => f (x (Fin.last n)) * pE D δ (U x (n + 1)) :=
      (hf.comp (measurable_pi_apply _)).mul ((meas_pE hK hδ).comp (meas_U _))
    rw [lint_snoc hK hδ mf]
    have e1 : ∀ (a : G) (y : Fin n → G),
        f (Fin.snoc (α := fun _ => G) y a (Fin.last n))
          * pE D δ (U (Fin.snoc (α := fun _ => G) y a) (n + 1)) = f a * pE D δ (a * U y n) := by
      intro a y
      rw [U_snoc_last, Fin.snoc_last (α := fun _ => G)]
    simp only [e1]
    have inner : ∀ a : G, ∫⁻ y, f a * pE D δ (a * U y n) ∂(fw D δ n)
        = f a * pE D ((n + 1) * δ) a := by
      intro a
      have m2 : Measurable fun y : Fin n → G => pE D δ (a * U y n) :=
        (meas_pE hK hδ).comp ((meas_U n).const_mul a)
      rw [lintegral_const_mul _ m2]
      congr 1
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        rw [lint_fw_zero]; simp [U]
      · have h' : (0 : ℝ) < n := by exact_mod_cast h
        have m3 : Measurable fun b => pE D δ (a * b) :=
          (meas_pE hK hδ).comp (measurable_const_mul a)
        rw [lint_one hK hδ n h _ m3]
        have conj : ∀ b : G, pE D δ (a * b) = pE D δ (b * a) := by
          intro b
          rw [← pE_conj hK δ (b * a) a]
          congr 1
          group
        simp only [conj]
        rw [semi' hK (mul_pos h' hδ) hδ a]
        congr 1; ring
    simp only [inner]
    have m4 : Measurable fun a => f a * pE D ((n + 1) * δ) a :=
      hf.mul (meas_pE hK (mul_pos hn0 hδ))
    rw [lint_nu hK hδ m4]
    exact lintegral_congr (fun a => by ring)
  unfold brE mdens
  rw [key]
  have e : (((n + 1 : ℕ) : ℝ) + 1) * δ - δ = (n + 1) * δ := by push_cast; ring
  have mm : Measurable fun a => pE D δ a * pE D ((n + 1) * δ) a * f a :=
    ((meas_pE hK hδ).mul (meas_pE hK (mul_pos hn0 hδ))).mul hf
  rw [e, ENNReal.div_eq_inv_mul, ← lintegral_const_mul _ mm]
  refine lintegral_congr (fun a => ?_)
  rw [ENNReal.div_eq_inv_mul]; ring

/-- the closing step `g_n = u_n⁻¹` has the same density -/
theorem br_g_last (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    brE D δ n (fun x => f (U x n)⁻¹) = ∫⁻ a, mdens D ((n + 1) * δ) δ a * f a ∂(haarP G) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [br_u hK hδ hn le_rfl (f := fun a => f a⁻¹) (hf.comp measurable_inv),
    ← lintegral_inv_eq_self (μ := haarP G) (fun a => mdens D ((n + 1) * δ) δ a * f a)]
  refine lintegral_congr (fun a => ?_)
  have e : ((n : ℝ) + 1) * δ - n * δ = δ := by ring
  have e' : ((n : ℝ) + 1) * δ - δ = n * δ := by ring
  unfold mdens
  rw [e, e', pE_inv hK, pE_inv hK, mul_comm (pE D δ a)]

/-! ### the bounds -/

theorem dens_le (hK : KernelFacts D) (hH : HeatFacts D d D0) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ s : ℝ, 0 < s → s < τ → τ ≤ 1 / 4 → ∀ a,
      mdens D τ s a ≤ ENNReal.ofReal C * pE D (min s (τ - s)) a := by
  obtain ⟨C, hC, hhalf⟩ := hH.half
  refine ⟨C, hC, fun τ s hs hsτ hτ a => ?_⟩
  have hτ0 : 0 < τ := lt_trans hs hsτ
  set r := min s (τ - s) with hr
  have hr0 : 0 < r := lt_min hs (by linarith)
  have hR : τ / 2 ≤ τ - r := by
    have h1 : r ≤ s := min_le_left _ _
    have h2 : r ≤ τ - s := min_le_right _ _
    linarith
  have hR0 : 0 < τ - r := by linarith
  have e : pE D s a * pE D (τ - s) a = pE D r a * pE D (τ - r) a := by
    rcases le_total s (τ - s) with h | h
    · rw [hr, min_eq_left h]
    · rw [hr, min_eq_right h, mul_comm, sub_sub_cancel]
  have real : D.p (τ - r) a ≤ C * D.p τ 1 := by
    have h1 := hH.le_one (τ - r) hR0 a
    have h2 : D.p (τ - r) 1 ≤ D.p (τ / 2) 1 := by
      rcases hR.lt_or_eq with h | h
      · have := hH.anti (τ / 2) (τ - r - τ / 2) (by linarith) (by linarith)
        rwa [add_sub_cancel] at this
      · rw [h]
    exact le_trans h1 (le_trans h2 (hhalf τ hτ0 hτ))
  have le : pE D (τ - r) a ≤ ENNReal.ofReal C * pE D τ 1 := by
    unfold pE
    rw [← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal real
  unfold mdens
  rw [e]
  refine ENNReal.div_le_of_le_mul ?_
  calc pE D r a * pE D (τ - r) a ≤ pE D r a * (ENNReal.ofReal C * pE D τ 1) := by gcongr
    _ = ENNReal.ofReal C * pE D r a * pE D τ 1 := by ring

/-- the Gaussian lemma of `Gauss.lean` -/
def GaussBound (D : Gauge G) (d : G → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g,
    D.p t g * Real.exp (d g ^ 2 / (8 * t)) ≤ C * D.p (4 * t) g

theorem gauss_int (hK : KernelFacts D) (hG : GaussBound D d) :
    ∃ C : ℝ, 0 < C ∧ ∀ r, 0 < r → r ≤ 1 / 4 →
      ∫⁻ a, pE D r a * ENNReal.ofReal (Real.exp (d a ^ 2 / (8 * r))) ∂(haarP G)
        ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := hG
  refine ⟨C, hC, fun r hr hr4 => ?_⟩
  have h4 : 0 < 4 * r := by positivity
  calc ∫⁻ a, pE D r a * ENNReal.ofReal (Real.exp (d a ^ 2 / (8 * r))) ∂(haarP G)
      ≤ ∫⁻ a, ENNReal.ofReal C * pE D (4 * r) a ∂(haarP G) := by
        refine lintegral_mono (fun a => ?_)
        unfold pE
        rw [← ENNReal.ofReal_mul (hK.pos r hr a).le, ← ENNReal.ofReal_mul hC.le]
        exact ENNReal.ofReal_le_ofReal (h r hr hr4 a)
    _ = ENNReal.ofReal C := by
        rw [lintegral_const_mul _ (meas_pE hK h4), lint_p hK h4, mul_one]

/-- bound for any marginal of the form `mdens`, with `e^{c d²}` and `c ≤ 1/(8 min(s, τ-s))` -/
theorem marg_exp (hK : KernelFacts D) (hH : HeatFacts D d D0) (hG : GaussBound D d) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ s c : ℝ, 0 < s → s < τ → τ ≤ 1 / 4 → c ≤ 1 / (8 * min s (τ - s)) →
      ∫⁻ a, mdens D τ s a * ENNReal.ofReal (Real.exp (c * d a ^ 2)) ∂(haarP G)
        ≤ ENNReal.ofReal C := by
  obtain ⟨C1, hC1, h1⟩ := dens_le hK hH
  obtain ⟨C2, hC2, h2⟩ := gauss_int hK hG
  refine ⟨C1 * C2, mul_pos hC1 hC2, fun τ s c hs hsτ hτ hc => ?_⟩
  set r := min s (τ - s) with hr
  have hr0 : 0 < r := lt_min hs (by linarith)
  have hr4 : r ≤ 1 / 4 := le_trans (min_le_left _ _) (by linarith)
  have me : Measurable fun a => ENNReal.ofReal (Real.exp (d a ^ 2 / (8 * r))) := by
    have := hH.d_cont.measurable
    fun_prop
  calc ∫⁻ a, mdens D τ s a * ENNReal.ofReal (Real.exp (c * d a ^ 2)) ∂(haarP G)
      ≤ ∫⁻ a, ENNReal.ofReal C1 *
          (pE D r a * ENNReal.ofReal (Real.exp (d a ^ 2 / (8 * r)))) ∂(haarP G) := by
        refine lintegral_mono (fun a => ?_)
        rw [← mul_assoc]
        refine mul_le_mul' (h1 τ s hs hsτ hτ a) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
        calc c * d a ^ 2 ≤ 1 / (8 * r) * d a ^ 2 := by
              exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
          _ = d a ^ 2 / (8 * r) := by ring
    _ ≤ ENNReal.ofReal (C1 * C2) := by
        have m1 : Measurable fun a => pE D r a * ENNReal.ofReal (Real.exp (d a ^ 2 / (8 * r))) :=
          (meas_pE hK hr0).mul me
        rw [lintegral_const_mul _ m1, ENNReal.ofReal_mul hC1.le]
        exact mul_le_mul le_rfl (h2 r hr0 hr4) zero_le zero_le

/-- **2e.**  One constant for all `δ`, `n` with `τ = (n+1)δ ≤ 1/4` and all `q ≤ 1/8`:
`E e^{q d(u_i,1)²/τ} ≤ C` for every intermediate `i`, and `E e^{d(g,1)²/8δ} ≤ C` for every step
`g` of the bridge, the closing one included. -/
theorem two_e (hK : KernelFacts D) (hH : HeatFacts D d D0) (hG : GaussBound D d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (n : ℕ), 0 < δ → 1 ≤ n → (n + 1) * δ ≤ 1 / 4 →
      (∀ i, 1 ≤ i → i ≤ n → ∀ q : ℝ, q ≤ 1 / 8 →
        brE D δ n (fun x => ENNReal.ofReal (Real.exp (q * d (U x i) ^ 2 / ((n + 1) * δ))))
          ≤ ENNReal.ofReal C) ∧
      (∀ j : Fin n,
        brE D δ n (fun x => ENNReal.ofReal (Real.exp (d (x j) ^ 2 / (8 * δ))))
          ≤ ENNReal.ofReal C) ∧
      brE D δ n (fun x => ENNReal.ofReal (Real.exp (d (U x n)⁻¹ ^ 2 / (8 * δ))))
          ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := marg_exp hK hH hG
  refine ⟨C, hC, fun δ n hδ hn hτ => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set τ := ((n : ℝ) + 1) * δ with hτdef
  have hτ0 : 0 < τ := by positivity
  have hδτ : δ < τ := by rw [hτdef]; nlinarith
  have me : ∀ c : ℝ, Measurable fun a => ENNReal.ofReal (Real.exp (c * d a ^ 2)) := by
    intro c
    have := hH.d_cont.measurable
    fun_prop
  have step : ∫⁻ a, mdens D τ δ a * ENNReal.ofReal (Real.exp (1 / (8 * δ) * d a ^ 2)) ∂(haarP G)
      ≤ ENNReal.ofReal C := by
    refine h τ δ _ hδ hδτ hτ ?_
    have e : min δ (τ - δ) = δ := min_eq_left (by rw [hτdef]; nlinarith)
    rw [e]
  have es : ∀ a : G, d a ^ 2 / (8 * δ) = 1 / (8 * δ) * d a ^ 2 := fun a => by ring
  refine ⟨fun i hi hin q hq => ?_, fun j => ?_, ?_⟩
  · have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hin' : (i : ℝ) ≤ n := by exact_mod_cast hin
    have hs : 0 < (i : ℝ) * δ := by positivity
    have hsτ : (i : ℝ) * δ < τ := by rw [hτdef]; nlinarith
    have eq : ∀ a : G, q * d a ^ 2 / τ = q / τ * d a ^ 2 := fun a => by ring
    simp only [eq]
    rw [br_u hK hδ hi hin (me (q / τ))]
    refine h τ (i * δ) _ hs hsτ hτ ?_
    set r := min ((i : ℝ) * δ) (τ - i * δ) with hr
    have hr0 : 0 < r := lt_min hs (by linarith)
    have hr2 : r ≤ τ / 2 := by
      have h1 : r ≤ i * δ := min_le_left _ _
      have h2 : r ≤ τ - i * δ := min_le_right _ _
      linarith
    rw [div_le_div_iff₀ hτ0 (by positivity)]
    nlinarith
  · simp only [es]
    rw [br_g hK hδ hn j (me _)]
    exact step
  · simp only [es]
    rw [br_g_last hK hδ hn (me _)]
    exact step

/-- the Gaussian lemma holds for `U(1)` and `SU(2)` -/
theorem gaussBound_U1 : GaussBound U1 Gauss.dist1 :=
  ⟨2, two_pos, fun t ht _ g => Gauss.gauss_U1 t ht g⟩

theorem gaussBound_SU2 (hK : KernelFacts SU2) : GaussBound SU2 Gauss.dist2 := by
  obtain ⟨C, h⟩ := GaussSU2_true
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun t ht ht4 g => ?_⟩
  have h4 : 0 < 4 * t := by positivity
  exact le_trans (h t ht ht4 g) (mul_le_mul_of_nonneg_right (le_max_left _ _) (hK.pos _ h4 _).le)

/-- the hypotheses of `two_e` (and of 2f, 2g) hold for `U(1)` … -/
theorem hyps_U1 : KernelFacts U1 ∧ HeatFacts U1 Gauss.dist1 1 ∧ GaussBound U1 Gauss.dist1 :=
  ⟨U1k.kernelFacts_U1, heatFacts_U1, gaussBound_U1⟩

/-- … and for `SU(2)` -/
theorem hyps_SU2 : KernelFacts SU2 ∧ HeatFacts SU2 Gauss.dist2 3 ∧ GaussBound SU2 Gauss.dist2 :=
  ⟨kernel_SU2, heatFacts_SU2, gaussBound_SU2 kernel_SU2⟩

end UVLean.Eb
