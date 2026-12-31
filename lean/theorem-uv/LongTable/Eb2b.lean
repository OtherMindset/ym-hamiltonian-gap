/- Job Eb2 (2e, 2f, 2g) from `HeatFacts` and the Gaussian lemma: the free walk, the bridge,
   its fixed-time bounds, the splitting into halves and the one-step ratio bound.  No `sorry`. -/
import LongTable.Rp4

open MeasureTheory Set
open scoped ENNReal

namespace UVLean.Eb

open UVLean.Rp

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-! ### Haar measure on a compact group -/

theorem haarP_unique (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    μ = haarP G := by
  have h := Measure.haarMeasure_unique μ (⊤ : TopologicalSpace.PositiveCompacts G)
  rwa [TopologicalSpace.PositiveCompacts.coe_top, measure_univ, one_smul] at h

instance rightInv : (haarP G).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have : IsProbabilityMeasure (haarP G) := ⟨by unfold haarP; rw [← TopologicalSpace.PositiveCompacts.coe_top]; exact Measure.haarMeasure_self⟩
  have : IsProbabilityMeasure (Measure.map (· * g) (haarP G)) :=
    ⟨by rw [Measure.map_apply (measurable_mul_const g) .univ, preimage_univ, measure_univ]⟩
  exact haarP_unique _

instance invInv : (haarP G).IsInvInvariant := by
  refine ⟨?_⟩
  have : IsProbabilityMeasure (haarP G) := ⟨by unfold haarP; rw [← TopologicalSpace.PositiveCompacts.coe_top]; exact Measure.haarMeasure_self⟩
  have : IsProbabilityMeasure (haarP G).inv :=
    ⟨by rw [Measure.inv_def, Measure.map_apply measurable_inv .univ, preimage_univ, measure_univ]⟩
  exact haarP_unique _



variable {D : Gauge G} {d : G → ℝ} {D0 : ℕ}

theorem cont_p (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) : Continuous (D.p t) := by
  have h : ContinuousOn (fun g => D.p t g) univ :=
    hK.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun g _ => ⟨ht, mem_univ _⟩)
  exact continuousOn_univ.1 h

/-- the density in `ℝ≥0∞` -/
noncomputable def pE (D : Gauge G) (t : ℝ) (g : G) : ℝ≥0∞ := ENNReal.ofReal (D.p t g)

theorem meas_pE (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) : Measurable (pE D t) :=
  (cont_p hK ht).measurable.ennreal_ofReal

theorem pE_inv (hK : KernelFacts D) (t : ℝ) (g : G) : pE D t g⁻¹ = pE D t g := by
  unfold pE; rw [hK.symm]

theorem pE_conj (hK : KernelFacts D) (t : ℝ) (g h : G) : pE D t (h * g * h⁻¹) = pE D t g := by
  unfold pE; rw [hK.conj]

theorem integrable_cont {f : G → ℝ} (hf : Continuous f) : Integrable f (haarP G) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem lint_p (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) : ∫⁻ g, pE D t g ∂(haarP G) = 1 := by
  unfold pE
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cont (cont_p hK ht))
    (ae_of_all _ (fun g => (hK.pos t ht g).le)), hK.mass t ht, ENNReal.ofReal_one]

/-- semigroup law -/
theorem semi (hK : KernelFacts D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (g : G) :
    ∫⁻ h, pE D s h * pE D t (h⁻¹ * g) ∂(haarP G) = pE D (s + t) g := by
  unfold pE
  have c : Continuous (fun h => D.p s h * D.p t (h⁻¹ * g)) :=
    (cont_p hK hs).mul ((cont_p hK ht).comp (by fun_prop))
  rw [← hK.semigroup s t hs ht g, ofReal_integral_eq_lintegral_ofReal (integrable_cont c)
    (ae_of_all _ (fun h => mul_nonneg (hK.pos s hs _).le (hK.pos t ht _).le))]
  exact lintegral_congr (fun h => (ENNReal.ofReal_mul (hK.pos s hs _).le).symm)

/-- the other order: `∫ p_s(b) p_t(b a) db = p_{s+t}(a)` -/
theorem semi' (hK : KernelFacts D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a : G) :
    ∫⁻ b, pE D s b * pE D t (b * a) ∂(haarP G) = pE D (s + t) a := by
  rw [← semi hK hs ht a]
  have h := lintegral_inv_eq_self (μ := haarP G) (fun h => pE D s h * pE D t (h⁻¹ * a))
  simp only [inv_inv, pE_inv hK] at h
  exact h

/-- the one-step measure -/
noncomputable def nu (D : Gauge G) (t : ℝ) : Measure G := (haarP G).withDensity (pE D t)

theorem nu_prob (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) : IsProbabilityMeasure (nu D t) :=
  ⟨by rw [nu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lint_p hK ht]⟩

theorem lint_nu (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂(nu D t) = ∫⁻ g, pE D t g * f g ∂(haarP G) := by
  rw [nu, lintegral_withDensity_eq_lintegral_mul _ (meas_pE hK ht) hf]; rfl

/-! ### the free walk -/

/-- the free walk of `n` independent steps of time `δ` -/
noncomputable def fw (D : Gauge G) (δ : ℝ) (n : ℕ) : Measure (Fin n → G) :=
  Measure.pi (fun _ => nu D δ)

/-- `u_k = g_{k-1} ⋯ g_0` -/
def U {n : ℕ} (g : Fin n → G) : ℕ → G
  | 0 => 1
  | k + 1 => (if h : k < n then g ⟨k, h⟩ else 1) * U g k

theorem meas_U {n : ℕ} (k : ℕ) : Measurable (fun g : Fin n → G => U g k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [U]
    refine Measurable.mul ?_ ih
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const

theorem U_snoc {n : ℕ} (g : Fin n → G) (a : G) {k : ℕ} (hk : k ≤ n) :
    U (Fin.snoc (α := fun _ => G) g a) k = U g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : k < n := hk
    have h2 : k < n + 1 := by omega
    simp only [U, dite_eq_left h1, dite_eq_left h2, ih h1.le]
    congr 1
    exact Fin.snoc_castSucc (α := fun _ => G) a g ⟨k, h1⟩

theorem U_snoc_last {n : ℕ} (g : Fin n → G) (a : G) :
    U (Fin.snoc (α := fun _ => G) g a) (n + 1) = a * U g n := by
  have h : n < n + 1 := Nat.lt_succ_self n
  show (if h : n < n + 1 then Fin.snoc (α := fun _ => G) g a ⟨n, h⟩ else 1)
      * U (Fin.snoc (α := fun _ => G) g a) n = _
  rw [dite_eq_left h, U_snoc g a le_rfl]
  congr 1
  exact Fin.snoc_last (α := fun _ => G) a g

/-- the last step can be integrated on its own -/
theorem lint_snoc (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {f : (Fin (n + 1) → G) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(fw D δ (n + 1)) = ∫⁻ a, ∫⁻ g, f (Fin.snoc (α := fun _ => G) g a) ∂(fw D δ n) ∂(nu D δ) := by
  have := nu_prob hK hδ
  have mp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => G)
    (fun _ => nu D δ) (Fin.last n)
  have h := mp.symm _ |>.lintegral_comp hf
  unfold fw
  rw [← h, lintegral_prod (fun z => f ((MeasurableEquiv.piFinSuccAbove (fun _ => G) (Fin.last n)).symm z))
    (hf.comp (MeasurableEquiv.measurable _)).aemeasurable]
  refine lintegral_congr (fun a => lintegral_congr (fun g => ?_))
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_last']

theorem lint_fw_zero (δ : ℝ) (f : (Fin 0 → G) → ℝ≥0∞) :
    ∫⁻ x, f x ∂(fw D δ 0) = f (fun i => i.elim0) := by
  unfold fw
  rw [Measure.pi_of_empty (fun _ : Fin 0 => nu D δ) (fun i => i.elim0), lintegral_dirac]

/-- the law of `u_k` has density `p_{kδ}` -/
theorem lint_one (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (hk : 1 ≤ k) :
    ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (U x k) ∂(fw D δ k) = ∫⁻ a, pE D (k * δ) a * f a ∂(haarP G) := by
  have := nu_prob hK hδ
  revert hk
  intro hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro f hf
    have mf : Measurable fun x : Fin 1 → G => f (U x 1) := hf.comp (meas_U 1)
    rw [lint_snoc hK hδ mf]
    have e1 : ∀ (x : Fin 0 → G) (a : G), U (Fin.snoc (α := fun _ => G) x a) 1 = a := by
      intro x a
      rw [U_snoc_last x a]; simp [U]
    simp only [e1, lint_fw_zero]
    rw [lint_nu hK hδ hf]
    simp
  | succ k hk ih =>
    intro f hf
    have mf : Measurable fun x : Fin (k + 1) → G => f (U x (k + 1)) := hf.comp (meas_U _)
    rw [lint_snoc hK hδ mf]
    simp only [U_snoc_last]
    have e : ∀ a : G, ∫⁻ g, f (a * U g k) ∂(fw D δ k)
        = ∫⁻ v, pE D (k * δ) (a⁻¹ * v) * f v ∂(haarP G) := by
      intro a
      rw [ih (fun b => f (a * b)) (hf.comp (measurable_const_mul a)),
        ← lintegral_mul_left_eq_self (fun v => pE D (k * δ) (a⁻¹ * v) * f v) a]
      simp only [inv_mul_cancel_left]
    simp only [e]
    have mP : Measurable fun z : G × G => pE D (k * δ) (z.1⁻¹ * z.2) * f z.2 :=
      ((meas_pE hK (by positivity)).comp (by fun_prop)).mul (hf.comp measurable_snd)
    rw [lint_nu hK hδ mP.lintegral_prod_right']
    have e2 : ∀ a : G, pE D δ a * ∫⁻ v, pE D (k * δ) (a⁻¹ * v) * f v ∂(haarP G)
        = ∫⁻ v, pE D δ a * pE D (k * δ) (a⁻¹ * v) * f v ∂(haarP G) := by
      intro a
      have m1 : Measurable fun v => pE D (k * δ) (a⁻¹ * v) * f v :=
        mP.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ m1]
      simp only [mul_assoc]
    simp only [e2]
    have m2 : Measurable fun z : G × G => pE D δ z.1 * pE D (k * δ) (z.1⁻¹ * z.2) * f z.2 := by
      simp only [mul_assoc]
      exact ((meas_pE hK hδ).comp measurable_fst).mul mP
    rw [lintegral_lintegral_swap m2.aemeasurable]
    refine lintegral_congr (fun v => ?_)
    have m3 : Measurable fun a => pE D δ a * pE D (k * δ) (a⁻¹ * v) :=
      (meas_pE hK hδ).mul ((meas_pE hK (by positivity)).comp (by fun_prop))
    rw [lintegral_mul_const _ m3, semi hK hδ (by positivity)]
    congr 2
    push_cast; ring

/-- joint law of `u_i` and `u_{i+m}`: `u_{i+m} = b u_i` with `b` of time `mδ` -/
theorem lint_two (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) {i : ℕ} (hi : 1 ≤ i) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (f : G → G → ℝ≥0∞), Measurable (fun z : G × G => f z.1 z.2) →
    ∫⁻ x, f (U x i) (U x (i + m)) ∂(fw D δ (i + m))
      = ∫⁻ a, pE D (i * δ) a * ∫⁻ b, pE D (m * δ) b * f a (b * a) ∂(haarP G) ∂(haarP G) := by
  have := nu_prob hK hδ
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro f hf
    have mf : Measurable fun x : Fin (i + 1) → G => f (U x i) (U x (i + 1)) :=
      hf.comp ((meas_U i).prodMk (meas_U (i + 1)))
    rw [lint_snoc hK hδ mf]
    simp only [U_snoc _ _ (le_refl i), U_snoc_last]
    have mP : Measurable fun z : G × G => f z.2 (z.1 * z.2) :=
      hf.comp (measurable_snd.prodMk (measurable_fst.mul measurable_snd))
    have e : ∀ b : G, ∫⁻ g, f (U g i) (b * U g i) ∂(fw D δ i)
        = ∫⁻ a, pE D (i * δ) a * f a (b * a) ∂(haarP G) :=
      fun b => lint_one hK hδ i hi (fun a => f a (b * a)) (mP.comp (measurable_const.prodMk measurable_id))
    simp only [e]
    have m2 : Measurable fun z : G × G => pE D (i * δ) z.2 * f z.2 (z.1 * z.2) :=
      ((meas_pE hK (by positivity)).comp measurable_snd).mul mP
    rw [lint_nu hK hδ m2.lintegral_prod_right']
    have e2 : ∀ b : G, pE D δ b * ∫⁻ a, pE D (i * δ) a * f a (b * a) ∂(haarP G)
        = ∫⁻ a, pE D (i * δ) a * (pE D δ b * f a (b * a)) ∂(haarP G) := by
      intro b
      have mm : Measurable fun a => pE D (i * δ) a * f a (b * a) :=
        m2.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ mm]
      exact lintegral_congr (fun a => by ring)
    simp only [e2]
    have m3 : Measurable fun z : G × G => pE D (i * δ) z.2 * (pE D δ z.1 * f z.2 (z.1 * z.2)) :=
      ((meas_pE hK (by positivity)).comp measurable_snd).mul
        (((meas_pE hK hδ).comp measurable_fst).mul mP)
    rw [lintegral_lintegral_swap m3.aemeasurable]
    refine lintegral_congr (fun a => ?_)
    have m4 : Measurable fun b => pE D δ b * f a (b * a) :=
      (meas_pE hK hδ).mul (mP.comp (measurable_id.prodMk measurable_const))
    rw [lintegral_const_mul _ m4]
    simp
  | succ m hm ih =>
    intro f hf
    have e0 : i + (m + 1) = (i + m) + 1 := by omega
    rw [e0]
    have mf : Measurable fun x : Fin (i + m + 1) → G => f (U x i) (U x (i + m + 1)) :=
      hf.comp ((meas_U i).prodMk (meas_U (i + m + 1)))
    rw [lint_snoc hK hδ mf]
    simp only [U_snoc _ _ (Nat.le_add_right i m), U_snoc_last]
    have mP : Measurable fun z : G × (G × G) => f z.2.1 (z.1 * z.2.2) :=
      hf.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.mul (measurable_snd.comp measurable_snd)))
    have e : ∀ c : G, ∫⁻ g, f (U g i) (c * U g (i + m)) ∂(fw D δ (i + m))
        = ∫⁻ a, pE D (i * δ) a * ∫⁻ b, pE D (m * δ) b * f a (c * (b * a)) ∂(haarP G) ∂(haarP G) :=
      fun c => ih (fun a v => f a (c * v))
        (mP.comp (measurable_const.prodMk (measurable_id (α := G × G))))
    simp only [e]
    have pm : (0 : ℝ) < m * δ := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    -- inner integral in `(c, a)`
    have mI : Measurable fun z : G × G => ∫⁻ b, pE D (m * δ) b * f z.2 (z.1 * (b * z.2)) ∂(haarP G) := by
      have : Measurable fun w : (G × G) × G => pE D (m * δ) w.2 * f w.1.2 (w.1.1 * (w.2 * w.1.2)) :=
        ((meas_pE hK pm).comp measurable_snd).mul (hf.comp
          ((measurable_snd.comp measurable_fst).prodMk ((measurable_fst.comp measurable_fst).mul
            (measurable_snd.mul (measurable_snd.comp measurable_fst)))))
      exact this.lintegral_prod_right'
    have mJ : Measurable fun z : G × G =>
        pE D (i * δ) z.2 * ∫⁻ b, pE D (m * δ) b * f z.2 (z.1 * (b * z.2)) ∂(haarP G) :=
      ((meas_pE hK (by positivity)).comp measurable_snd).mul mI
    rw [lint_nu hK hδ mJ.lintegral_prod_right']
    have e2 : ∀ c : G, pE D δ c * ∫⁻ a, pE D (i * δ) a *
          ∫⁻ b, pE D (m * δ) b * f a (c * (b * a)) ∂(haarP G) ∂(haarP G)
        = ∫⁻ a, pE D (i * δ) a * (pE D δ c *
          ∫⁻ b, pE D (m * δ) b * f a (c * (b * a)) ∂(haarP G)) ∂(haarP G) := by
      intro c
      have mm : Measurable fun a => pE D (i * δ) a *
          ∫⁻ b, pE D (m * δ) b * f a (c * (b * a)) ∂(haarP G) :=
        mJ.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ mm]
      exact lintegral_congr (fun a => by ring)
    simp only [e2]
    have mK : Measurable fun z : G × G => pE D (i * δ) z.2 * (pE D δ z.1 *
        ∫⁻ b, pE D (m * δ) b * f z.2 (z.1 * (b * z.2)) ∂(haarP G)) :=
      ((meas_pE hK (by positivity)).comp measurable_snd).mul
        (((meas_pE hK hδ).comp measurable_fst).mul mI)
    rw [lintegral_lintegral_swap mK.aemeasurable]
    refine lintegral_congr (fun a => ?_)
    have mL : Measurable fun c => pE D δ c * ∫⁻ b, pE D (m * δ) b * f a (c * (b * a)) ∂(haarP G) :=
      (meas_pE hK hδ).mul (mI.comp (measurable_id.prodMk measurable_const))
    rw [lintegral_const_mul _ mL]
    congr 1
    have mfa : Measurable fun v => f a (v * a) :=
      hf.comp (measurable_const.prodMk (measurable_mul_const a))
    -- `∫∫ p_δ(c) p_{mδ}(b) f(a, c b a) = ∫ p_{(m+1)δ}(v) f(a, v a)`
    have e3 : ∀ c : G, ∫⁻ b, pE D (m * δ) b * f a (c * (b * a)) ∂(haarP G)
        = ∫⁻ v, pE D (m * δ) (c⁻¹ * v) * f a (v * a) ∂(haarP G) := by
      intro c
      rw [← lintegral_mul_left_eq_self (fun v => pE D (m * δ) (c⁻¹ * v) * f a (v * a)) c]
      simp only [inv_mul_cancel_left, mul_assoc]
    simp only [e3]
    have mM : Measurable fun z : G × G => pE D δ z.1 * pE D (m * δ) (z.1⁻¹ * z.2) * f a (z.2 * a) :=
      (((meas_pE hK hδ).comp measurable_fst).mul ((meas_pE hK pm).comp
        (measurable_fst.inv.mul measurable_snd))).mul (mfa.comp measurable_snd)
    have e4 : ∀ c : G, pE D δ c * ∫⁻ v, pE D (m * δ) (c⁻¹ * v) * f a (v * a) ∂(haarP G)
        = ∫⁻ v, pE D δ c * pE D (m * δ) (c⁻¹ * v) * f a (v * a) ∂(haarP G) := by
      intro c
      have m1 : Measurable fun v => pE D (m * δ) (c⁻¹ * v) * f a (v * a) :=
        ((meas_pE hK pm).comp (measurable_const_mul _)).mul mfa
      rw [← lintegral_const_mul _ m1]
      simp only [mul_assoc]
    simp only [e4]
    rw [lintegral_lintegral_swap mM.aemeasurable]
    refine lintegral_congr (fun v => ?_)
    have m5 : Measurable fun c => pE D δ c * pE D (m * δ) (c⁻¹ * v) :=
      (meas_pE hK hδ).mul ((meas_pE hK pm).comp (by fun_prop))
    rw [lintegral_mul_const _ m5, semi hK hδ pm]
    congr 2
    push_cast; ring

end UVLean.Eb
