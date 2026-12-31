/- Job Eb2, part 2f: splitting the bridge into its two halves.  No `sorry`. -/
import LongTable.Eb2c

open MeasureTheory Set
open scoped ENNReal

namespace UVLean.Eb

open UVLean.Rp

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {d : G → ℝ} {D0 : ℕ}

theorem U_cons {n : ℕ} (a : G) (w : Fin n → G) {k : ℕ} (hk : k ≤ n) :
    U (Fin.cons (α := fun _ => G) a w) (k + 1) = U w k * a := by
  induction k with
  | zero =>
    have h0 : 0 < n + 1 := Nat.succ_pos n
    show (if h : 0 < n + 1 then Fin.cons (α := fun _ => G) a w ⟨0, h⟩ else 1) * 1 = 1 * a
    rw [dite_eq_left h0, mul_one, one_mul]
    rfl
  | succ k ih =>
    have h1 : k < n := hk
    have h2 : k + 1 < n + 1 := by omega
    show (if h : k + 1 < n + 1 then Fin.cons (α := fun _ => G) a w ⟨k + 1, h⟩ else 1)
        * U (Fin.cons (α := fun _ => G) a w) (k + 1)
      = ((if h : k < n then w ⟨k, h⟩ else 1) * U w k) * a
    rw [dite_eq_left h2, dite_eq_left h1, ih h1.le, mul_assoc]
    rfl

/-- reverse the order and invert -/
def rv {n : ℕ} (w : Fin n → G) : Fin n → G := fun j => (w j.rev)⁻¹

theorem meas_rv {n : ℕ} : Measurable (rv (G := G) (n := n)) :=
  measurable_pi_iff.2 (fun _ => (measurable_pi_apply _).inv)

theorem rv_rv {n : ℕ} (w : Fin n → G) : rv (rv w) = w := by
  funext j; simp [rv]

theorem rv_snoc {n : ℕ} (w : Fin n → G) (b : G) :
    rv (Fin.snoc (α := fun _ => G) w b) = Fin.cons (α := fun _ => G) b⁻¹ (rv w) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [rv, Fin.rev_zero]
  · simp [rv, Fin.rev_succ]

theorem U_rv {n : ℕ} (w : Fin n → G) : U (rv w) n = (U w n)⁻¹ := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    have e : w = Fin.snoc (α := fun _ => G) (Fin.init w) (w (Fin.last n)) :=
      (Fin.snoc_init_self (α := fun _ => G) w).symm
    rw [e, rv_snoc, U_cons _ _ le_rfl, ih, U_snoc_last, mul_inv_rev]

theorem nu_inv (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) :
    MeasurePreserving (Inv.inv : G → G) (nu D δ) (nu D δ) := by
  refine ⟨measurable_inv, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_inv hs]
  unfold nu
  rw [withDensity_apply _ (measurable_inv hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_inv hs), ← lintegral_indicator hs,
    ← lintegral_inv_eq_self (μ := haarP G) (s.indicator (pE D δ))]
  refine lintegral_congr (fun g => ?_)
  simp only [indicator, mem_preimage, pE_inv hK]
  all_goals rfl

theorem lint_rv (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {f : (Fin n → G) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f (rv x) ∂(fw D δ n) = ∫⁻ x, f x ∂(fw D δ n) := by
  have := nu_prob hK hδ
  have mp1 : MeasurePreserving (fun x : Fin n → G => fun i => (x i)⁻¹) (fw D δ n) (fw D δ n) :=
    measurePreserving_pi (fun _ : Fin n => nu D δ) (fun _ => nu D δ) (fun _ => nu_inv hK hδ)
  have mp2 := measurePreserving_piCongrLeft (α := fun _ : Fin n => G)
    (fun _ => nu D δ) (Fin.revPerm (n := n))
  have e : ∀ x : Fin n → G,
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => G) (Fin.revPerm (n := n)) (fun i => (x i)⁻¹)
        = rv x := by
    intro x
    funext b
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => G)
      (Fin.revPerm (n := n)) (fun i => (x i)⁻¹) b.rev
    simpa [rv] using this
  have mp : MeasurePreserving (rv (G := G) (n := n)) (fw D δ n) (fw D δ n) := by
    have := mp2.comp mp1
    have e' : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => G) (Fin.revPerm (n := n)))
        ∘ (fun x : Fin n → G => fun i => (x i)⁻¹) = rv := funext e
    rwa [e'] at this
  exact mp.lintegral_comp hf

/-- the first step can be integrated on its own -/
theorem lint_cons (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {f : (Fin (n + 1) → G) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(fw D δ (n + 1))
      = ∫⁻ w, ∫⁻ a, f (Fin.cons (α := fun _ => G) a w) ∂(nu D δ) ∂(fw D δ n) := by
  have := nu_prob hK hδ
  have mp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => G)
    (fun _ => nu D δ) 0
  have h := mp.symm _ |>.lintegral_comp hf
  unfold fw
  rw [← h, lintegral_prod_symm (fun z => f ((MeasurableEquiv.piFinSuccAbove (fun _ => G) 0).symm z))
    (hf.comp (MeasurableEquiv.measurable _)).aemeasurable]
  refine lintegral_congr (fun w => lintegral_congr (fun a => ?_))
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']

theorem meas_append {m n : ℕ} :
    Measurable (fun z : (Fin m → G) × (Fin n → G) => Fin.append z.1 z.2) := by
  refine measurable_pi_iff.2 (fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [Fin.append_right]
    exact (measurable_pi_apply _).comp measurable_snd

theorem lint_append (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (m n : ℕ)
    {f : (Fin (m + n) → G) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂(fw D δ (m + n))
      = ∫⁻ x, ∫⁻ y, f (Fin.append x y) ∂(fw D δ n) ∂(fw D δ m) := by
  have := nu_prob hK hδ
  have mp : ∀ k, IsProbabilityMeasure (fw D δ k) := fun k => by unfold fw; infer_instance
  induction n with
  | zero =>
    refine lintegral_congr (fun x => ?_)
    rw [lint_fw_zero]
    congr 1
    funext i
    exact (congrFun (Fin.append_elim0 x (α := G)) i).symm ▸ rfl
  | succ n ih =>
    have e : ∀ (x : Fin m → G) (y : Fin n → G) (a : G),
        Fin.append x (Fin.snoc (α := fun _ => G) y a)
          = Fin.snoc (α := fun _ => G) (Fin.append x y) a := fun x y a => Fin.append_snoc x y a
    have hf' : Measurable fun g : Fin (m + n + 1) → G => f g := hf
    have ms : Measurable fun z : G × (Fin (m + n) → G) =>
        f (Fin.snoc (α := fun _ => G) z.2 z.1) := by
      refine hf'.comp (measurable_pi_iff.2 (fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]; exact measurable_fst
      · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply _).comp measurable_snd
    show ∫⁻ g, f g ∂(fw D δ (m + n + 1)) = _
    rw [lint_snoc hK hδ hf', lintegral_lintegral_swap ms.aemeasurable,
      ih (f := fun g => ∫⁻ a, f (Fin.snoc (α := fun _ => G) g a) ∂(nu D δ))
        ms.lintegral_prod_left']
    refine lintegral_congr (fun x => ?_)
    have my : Measurable fun z : G × (Fin n → G) =>
        f (Fin.snoc (α := fun _ => G) (Fin.append x z.2) z.1) :=
      ms.comp (measurable_fst.prodMk (meas_append.comp (measurable_const.prodMk measurable_snd)))
    have my' : Measurable fun y : Fin (n + 1) → G => f (Fin.append x y) :=
      hf.comp (meas_append.comp (measurable_const.prodMk measurable_id))
    rw [lint_snoc hK hδ my']
    simp only [e]
    exact (lintegral_lintegral_swap my.aemeasurable).symm

theorem U_append {m n : ℕ} (x : Fin m → G) (y : Fin n → G) :
    U (Fin.append x y) (m + n) = U y n * U x m := by
  induction n with
  | zero =>
    have : ∀ k, k ≤ m → U (Fin.append x y) k = U x k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have h1 : k < m + 0 := by omega
        have h2 : k < m := by omega
        show (if h : k < m + 0 then Fin.append x y ⟨k, h⟩ else 1) * U (Fin.append x y) k
          = (if h : k < m then x ⟨k, h⟩ else 1) * U x k
        rw [dite_eq_left h1, dite_eq_left h2, ih (by omega)]
        congr 1
        exact Fin.append_left x y ⟨k, h2⟩
    show U (Fin.append x y) (m + 0) = 1 * U x m
    rw [one_mul]
    exact this m le_rfl
  | succ n ih =>
    have e : y = Fin.snoc (α := fun _ => G) (Fin.init y) (y (Fin.last n)) :=
      (Fin.snoc_init_self (α := fun _ => G) y).symm
    rw [e, Fin.append_snoc]
    show U (Fin.snoc (α := fun _ => G) (Fin.append x (Fin.init y)) (y (Fin.last n))) (m + n + 1) = _
    rw [U_snoc_last, U_snoc_last, ih, mul_assoc]

/-- second half of the bridge read backwards: `(g_n⁻¹, …, g_h⁻¹)` with `h = k+1`, `n = 2k+1`,
and `g_n⁻¹ = u_n` for the closing step -/
def back (k : ℕ) (g : Fin (k + 1 + k) → G) : Fin (k + 1) → G :=
  Fin.cons (α := fun _ => G) (U g (k + 1 + k)) (rv (fun j => g (Fin.natAdd (k + 1) j)))

theorem meas_back (k : ℕ) : Measurable (back (G := G) k) := by
  refine measurable_pi_iff.2 (fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact meas_U _
  · simp only [back, Fin.cons_succ]
    have m1 : Measurable fun g : Fin (k + 1 + k) → G => fun j : Fin k => g (Fin.natAdd (k + 1) j) :=
      measurable_pi_iff.2 (fun j => measurable_pi_apply (Fin.natAdd (k + 1) j))
    exact (measurable_pi_apply i).comp (meas_rv.comp m1)

/-- the bridge numerator after conditioning on the middle point `u_h = v` -/
noncomputable def Psi (D : Gauge G) (δ : ℝ) (k : ℕ) (ψ : (Fin (k + 1) → G) → ℝ≥0∞) (v : G) : ℝ≥0∞ :=
  ∫⁻ w, ψ (Fin.cons (α := fun _ => G) ((U w k)⁻¹ * v) w) * pE D δ ((U w k)⁻¹ * v) ∂(fw D δ k)

theorem meas_cons {n : ℕ} :
    Measurable (fun z : G × (Fin n → G) => Fin.cons (α := fun _ => G) z.1 z.2) := by
  refine measurable_pi_iff.2 (fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]; exact measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply _).comp measurable_snd

theorem meas_Psi_int (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    {ψ : (Fin (k + 1) → G) → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable fun z : G × (Fin k → G) =>
      ψ (Fin.cons (α := fun _ => G) ((U z.2 k)⁻¹ * z.1) z.2) * pE D δ ((U z.2 k)⁻¹ * z.1) := by
  have m0 : Measurable fun z : G × (Fin k → G) => (U z.2 k)⁻¹ * z.1 :=
    ((meas_U k).comp measurable_snd).inv.mul measurable_fst
  exact (hψ.comp (meas_cons.comp (m0.prodMk measurable_snd))).mul ((meas_pE hK hδ).comp m0)

theorem meas_Psi (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    {ψ : (Fin (k + 1) → G) → ℝ≥0∞} (hψ : Measurable ψ) : Measurable (Psi D δ k ψ) := by
  have := nu_prob hK hδ
  have : IsProbabilityMeasure (fw D δ k) := by unfold fw; infer_instance
  exact (meas_Psi_int hK hδ k hψ).lintegral_prod_right'

/-- `∫ p_δ(V⁻¹ v) = p_{hδ}(v)` -/
theorem Psi_one (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (v : G) :
    Psi D δ k (fun _ => 1) v = pE D ((k + 1) * δ) v := by
  unfold Psi
  simp only [one_mul]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    rw [lint_fw_zero]; simp [U]
  · have h' : (0 : ℝ) < k := by exact_mod_cast h
    have m1 : Measurable fun a : G => pE D δ (a⁻¹ * v) :=
      (meas_pE hK hδ).comp (measurable_inv.mul_const v)
    rw [lint_one hK hδ k h _ m1, semi hK (mul_pos h' hδ) hδ]
    congr 1; ring

/-- `brE (φ(first half) ψ(back))` as one integral over the first half -/
theorem br_split (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    {φ ψ : (Fin (k + 1) → G) → ℝ≥0∞} (hφ : Measurable φ) (hψ : Measurable ψ) :
    ∫⁻ g, (φ (fun i => g (Fin.castAdd k i)) * ψ (back k g)) * pE D δ (U g (k + 1 + k))
        ∂(fw D δ (k + 1 + k))
      = ∫⁻ x, φ x * Psi D δ k ψ (U x (k + 1)) ∂(fw D δ (k + 1)) := by
  have mf : Measurable fun g : Fin (k + 1 + k) → G =>
      (φ (fun i => g (Fin.castAdd k i)) * ψ (back k g)) * pE D δ (U g (k + 1 + k)) :=
    ((hφ.comp (measurable_pi_iff.2 (fun _ => measurable_pi_apply _))).mul
      (hψ.comp (meas_back k))).mul ((meas_pE hK hδ).comp (meas_U _))
  rw [lint_append hK hδ (k + 1) k mf]
  refine lintegral_congr (fun x => ?_)
  have e1 : ∀ y : Fin k → G,
      (fun i => Fin.append x y (Fin.castAdd k i)) = x := by
    intro y; funext i; exact Fin.append_left x y i
  have e2 : ∀ y : Fin k → G, back k (Fin.append x y)
      = Fin.cons (α := fun _ => G) (U y k * U x (k + 1)) (rv y) := by
    intro y
    unfold back
    have : (fun j => Fin.append x y (Fin.natAdd (k + 1) j)) = y := by
      funext j; exact Fin.append_right x y j
    rw [this, U_append]
  simp only [e1, e2, U_append]
  have mg : Measurable fun y : Fin k → G =>
      (φ x * ψ (Fin.cons (α := fun _ => G) (U y k * U x (k + 1)) (rv y)))
        * pE D δ (U y k * U x (k + 1)) :=
    (measurable_const.mul (hψ.comp (meas_cons.comp
      (((meas_U k).mul_const _).prodMk meas_rv)))).mul ((meas_pE hK hδ).comp ((meas_U k).mul_const _))
  rw [← lint_rv hK hδ mg]
  have mp : Measurable fun w : Fin k → G =>
      ψ (Fin.cons (α := fun _ => G) ((U w k)⁻¹ * U x (k + 1)) w)
        * pE D δ ((U w k)⁻¹ * U x (k + 1)) :=
    (meas_Psi_int hK hδ k hψ).comp (measurable_const.prodMk measurable_id)
  unfold Psi
  rw [← lintegral_const_mul _ mp]
  refine lintegral_congr (fun w => ?_)
  rw [U_rv, rv_rv, mul_assoc]

/-- `∫ (∫ ψ(cons(V⁻¹v, w))² p_δ(V⁻¹v) dw) dv = E_free ψ²` -/
theorem int_M (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    {ψ : (Fin (k + 1) → G) → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ v, Psi D δ k ψ v ∂(haarP G) = ∫⁻ z, ψ z ∂(fw D δ (k + 1)) := by
  have := nu_prob hK hδ
  have : IsProbabilityMeasure (fw D δ k) := by unfold fw; infer_instance
  have : IsProbabilityMeasure (haarP G) :=
    ⟨by unfold haarP; rw [← TopologicalSpace.PositiveCompacts.coe_top]; exact Measure.haarMeasure_self⟩
  unfold Psi
  rw [lintegral_lintegral_swap (meas_Psi_int hK hδ k hψ).aemeasurable, lint_cons hK hδ hψ]
  refine lintegral_congr (fun w => ?_)
  have m1 : Measurable fun a => ψ (Fin.cons (α := fun _ => G) a w) :=
    hψ.comp (meas_cons.comp (measurable_id.prodMk measurable_const))
  rw [lint_nu hK hδ m1, ← lintegral_mul_left_eq_self
    (fun v => ψ (Fin.cons (α := fun _ => G) ((U w k)⁻¹ * v) w) * pE D δ ((U w k)⁻¹ * v)) (U w k)]
  refine lintegral_congr (fun v => ?_)
  rw [inv_mul_cancel_left, mul_comm]

/-- Cauchy–Schwarz in squared form -/
theorem cs {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ a, f a * g a ∂μ ≤ (∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable
    hg.aemeasurable
  simpa only [ENNReal.rpow_two, Pi.mul_apply] using h

theorem sq_rpow_half (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- `Ψ(v)² ≤ M(v) p_{hδ}(v)` -/
theorem Psi_sq (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    {ψ : (Fin (k + 1) → G) → ℝ≥0∞} (hψ : Measurable ψ) (v : G) :
    Psi D δ k ψ v ^ 2 ≤ Psi D δ k (fun z => ψ z ^ 2) v * pE D ((k + 1) * δ) v := by
  set q : (Fin k → G) → ℝ≥0∞ := fun w => pE D δ ((U w k)⁻¹ * v) with hq
  set f : (Fin k → G) → ℝ≥0∞ := fun w => ψ (Fin.cons (α := fun _ => G) ((U w k)⁻¹ * v) w) with hf
  have m0 : Measurable fun w : Fin k → G => (U w k)⁻¹ * v := (meas_U k).inv.mul_const v
  have mq : Measurable q := (meas_pE hK hδ).comp m0
  have mf : Measurable f := hψ.comp (meas_cons.comp (m0.prodMk measurable_id))
  have mr : Measurable fun w => q w ^ (1 / 2 : ℝ) := mq.pow_const _
  have half : ∀ a : ℝ≥0∞, a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
    intro a
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hsq : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by rw [sq, half]
  have h := cs (fw D δ k) (f := fun w => f w * q w ^ (1 / 2 : ℝ)) (g := fun w => q w ^ (1 / 2 : ℝ))
    (mf.mul mr) mr
  have e1 : ∫⁻ w, f w * q w ^ (1 / 2 : ℝ) * q w ^ (1 / 2 : ℝ) ∂(fw D δ k) = Psi D δ k ψ v := by
    refine lintegral_congr (fun w => ?_)
    rw [mul_assoc, half]
  have e2 : ∫⁻ w, (f w * q w ^ (1 / 2 : ℝ)) ^ 2 ∂(fw D δ k) = Psi D δ k (fun z => ψ z ^ 2) v := by
    refine lintegral_congr (fun w => ?_)
    rw [mul_pow, hsq]
  have e3 : ∫⁻ w, (q w ^ (1 / 2 : ℝ)) ^ 2 ∂(fw D δ k) = pE D ((k + 1) * δ) v := by
    rw [← Psi_one hK hδ k v]
    refine lintegral_congr (fun w => ?_)
    rw [hsq, one_mul]
  rw [e1, e2, e3] at h
  refine le_trans (pow_le_pow_left₀ zero_le h 2) (le_of_eq ?_)
  rw [mul_pow, hsq, hsq]

/-- **2f.**  `h = k+1`, `S = 2h`, `τ = Sδ ≤ 1/4`; `φ` is a function of `g_0 … g_{h-1}` and `ψ` of the
second half read backwards (`back`).  `C` does not depend on `δ`, `h`, `φ`, `ψ`. -/
theorem two_f (hK : KernelFacts D) (hH : HeatFacts D d D0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (k : ℕ), 0 < δ → (((k + 1 + k : ℕ) : ℝ) + 1) * δ ≤ 1 / 4 →
      (∀ φ ψ : (Fin (k + 1) → G) → ℝ≥0∞, Measurable φ → Measurable ψ →
        brE D δ (k + 1 + k) (fun g => φ (fun i => g (Fin.castAdd k i)) * ψ (back k g))
          ≤ ENNReal.ofReal C * (∫⁻ x, φ x ^ 2 ∂(fw D δ (k + 1))) ^ (1 / 2 : ℝ)
              * (∫⁻ z, ψ z ^ 2 ∂(fw D δ (k + 1))) ^ (1 / 2 : ℝ)) ∧
      (∀ φ : (Fin (k + 1) → G) → ℝ≥0∞, Measurable φ →
        brE D δ (k + 1 + k) (fun g => φ (fun i => g (Fin.castAdd k i)))
          ≤ ENNReal.ofReal C * ∫⁻ x, φ x ∂(fw D δ (k + 1))) := by
  obtain ⟨C, hC, hhalf⟩ := hH.half
  refine ⟨C, hC, fun δ k hδ hτ => ?_⟩
  set τ := (((k + 1 + k : ℕ) : ℝ) + 1) * δ with hτdef
  have hτ0 : 0 < τ := by positivity
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  have hm : ((k : ℝ) + 1) * δ = τ / 2 := by rw [hτdef]; push_cast; ring
  have hh : pE D ((k + 1) * δ) 1 ≤ ENNReal.ofReal C * pE D τ 1 := by
    unfold pE
    rw [← ENNReal.ofReal_mul hC.le, hm]
    exact ENNReal.ofReal_le_ofReal (hhalf τ hτ0 hτ)
  have le1 : ∀ v : G, pE D ((k + 1) * δ) v ≤ pE D ((k + 1) * δ) 1 := fun v =>
    ENNReal.ofReal_le_ofReal (hH.le_one _ (mul_pos hk0 hδ) v)
  have fin : ∀ X Y : ℝ≥0∞, X ≤ pE D ((k + 1) * δ) 1 * Y → X / pE D τ 1 ≤ ENNReal.ofReal C * Y := by
    intro X Y h
    refine ENNReal.div_le_of_le_mul (le_trans h ?_)
    calc pE D ((k + 1) * δ) 1 * Y ≤ (ENNReal.ofReal C * pE D τ 1) * Y := mul_le_mul hh le_rfl zero_le zero_le
      _ = ENNReal.ofReal C * Y * pE D τ 1 := by ring
  refine ⟨fun φ ψ hφ hψ => ?_, fun φ hφ => ?_⟩
  · unfold brE
    rw [← hτdef, br_split hK hδ k hφ hψ, mul_assoc]
    refine fin _ _ ?_
    set A := ∫⁻ x, φ x ^ 2 ∂(fw D δ (k + 1))
    set B := ∫⁻ z, ψ z ^ 2 ∂(fw D δ (k + 1)) with hB
    set P := pE D ((k + 1) * δ) 1 with hP
    have mP := meas_Psi hK hδ k hψ
    have h1 := cs (fw D δ (k + 1)) (f := φ) (g := fun x => Psi D δ k ψ (U x (k + 1))) hφ
      (mP.comp (meas_U _))
    have h2 : ∫⁻ x, Psi D δ k ψ (U x (k + 1)) ^ 2 ∂(fw D δ (k + 1)) ≤ P ^ 2 * B := by
      have mP2 : Measurable fun v => Psi D δ k ψ v ^ 2 := mP.pow_const 2
      have hcast : (((k + 1 : ℕ) : ℝ)) * δ = (k + 1) * δ := by push_cast; ring
      rw [lint_one hK hδ (k + 1) (by omega) _ mP2, hcast]
      have mM := meas_Psi hK hδ k (ψ := fun z => ψ z ^ 2) (hψ.pow_const 2)
      calc ∫⁻ v, pE D ((k + 1) * δ) v * Psi D δ k ψ v ^ 2 ∂(haarP G)
          ≤ ∫⁻ v, P ^ 2 * Psi D δ k (fun z => ψ z ^ 2) v ∂(haarP G) := by
            refine lintegral_mono (fun v => ?_)
            calc pE D ((k + 1) * δ) v * Psi D δ k ψ v ^ 2
                ≤ P * (Psi D δ k (fun z => ψ z ^ 2) v * P) :=
                  mul_le_mul (le1 v) (le_trans (Psi_sq hK hδ k hψ v)
                    (mul_le_mul le_rfl (le1 v) zero_le zero_le)) zero_le zero_le
              _ = P ^ 2 * Psi D δ k (fun z => ψ z ^ 2) v := by ring
        _ = P ^ 2 * B := by
            rw [lintegral_const_mul _ mM, int_M hK hδ k (hψ.pow_const 2)]
    refine le_trans h1 ?_
    have h3 : (∫⁻ x, Psi D δ k ψ (U x (k + 1)) ^ 2 ∂(fw D δ (k + 1))) ^ (1 / 2 : ℝ)
        ≤ P * B ^ (1 / 2 : ℝ) := by
      refine le_trans (ENNReal.rpow_le_rpow h2 (by norm_num)) (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_half]
    calc A ^ (1 / 2 : ℝ) * _ ≤ A ^ (1 / 2 : ℝ) * (P * B ^ (1 / 2 : ℝ)) :=
          mul_le_mul le_rfl h3 zero_le zero_le
      _ = P * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by ring
  · unfold brE
    rw [← hτdef]
    refine fin _ _ ?_
    have h := br_split hK hδ k hφ (ψ := fun _ => 1) measurable_const
    simp only [mul_one] at h
    rw [h]
    simp only [Psi_one hK hδ]
    calc ∫⁻ x, φ x * pE D ((k + 1) * δ) (U x (k + 1)) ∂(fw D δ (k + 1))
        ≤ ∫⁻ x, pE D ((k + 1) * δ) 1 * φ x ∂(fw D δ (k + 1)) := by
          refine lintegral_mono (fun x => ?_)
          rw [mul_comm]
          exact mul_le_mul (le1 _) le_rfl zero_le zero_le
      _ = _ := lintegral_const_mul _ hφ

end UVLean.Eb
