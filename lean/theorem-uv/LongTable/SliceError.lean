/- Slice independence, part 2: masses, the `act` operator, and the `L¹` error recursion for
   `(w_t ⊙ x_t)^p` against the frozen weight. -/
import LongTable.SliceKernel

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

theorem qf_mass (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) (U : Link L → G) :
    ∫ V, qf D t U V ∂(μL L G) = 1 := by
  unfold qf μL
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Link L => haarP G)
    (fun e (w : G) => D.p t ((U e)⁻¹ * w))
  rw [this]
  refine Finset.prod_eq_one fun e _ => ?_
  rw [integral_mul_left_eq_self (fun w => D.p t w) (U e)⁻¹]
  exact hK.mass t ht

theorem xf_mass (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) (U : Link L → G) :
    ∫ V, xf D t U V ∂(μL L G) = 1 := by
  unfold xf
  have hc : Continuous (fun p : (Link L → G) × (Sites L → G) => qf D t U (gact p.2 p.1)) :=
    (cont_qf (L := L) D hK ht).comp (continuous_const.prodMk
      (continuous_gact_pair.comp (continuous_snd.prodMk continuous_fst)))
  rw [swap_cont (μL L G) (νL L G) (fun V h => qf D t U (gact h V)) hc]
  have : ∀ h : Sites L → G, ∫ V, qf D t U (gact h V) ∂(μL L G) = 1 := by
    intro h
    rw [integral_gact h (fun V => qf D t U V)]
    exact qf_mass D hK ht U
  simp_rw [this]
  simp

theorem xf_mass' (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) (V : Link L → G) :
    ∫ U, xf D t U V ∂(μL L G) = 1 := by
  rw [← xf_mass D hK ht V]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => (xf_symm D hK t V U))

/-- Acting on functions. -/
noncomputable def act (a : Ker (μL L G)) (g : (Link L → G) → ℝ) : (Link L → G) → ℝ :=
  fun W => ∫ V, a.ev (W, V) * g V ∂(μL L G)

theorem cont_act (a : Ker (μL L G)) {g : (Link L → G) → ℝ} (hg : Continuous g) :
    Continuous (act a g) :=
  cont_param (μL L G) (fun W V => a.ev (W, V) * g V)
    ((a.continuous_ev).mul (hg.comp continuous_snd))

theorem act_mul (a b : Ker (μL L G)) {g : (Link L → G) → ℝ} (hg : Continuous g) (W : Link L → G) :
    act (a * b) g W = act a (act b g) W := by
  unfold act
  simp only [Ker.ev_mul]
  have e : ∀ V, (∫ Z, a.ev (W, Z) * b.ev (Z, V) ∂(μL L G)) * g V
      = ∫ Z, a.ev (W, Z) * b.ev (Z, V) * g V ∂(μL L G) := by
    intro V; rw [integral_mul_const]
  simp_rw [e]
  rw [swap_cont (μL L G) (μL L G) (fun V Z => a.ev (W, Z) * b.ev (Z, V) * g V)
    (by
      have h1 : Continuous (fun p : (Link L → G) × (Link L → G) => a.ev (W, p.2)) :=
        a.continuous_ev.comp (continuous_const.prodMk continuous_snd)
      have h2 : Continuous (fun p : (Link L → G) × (Link L → G) => b.ev (p.2, p.1)) :=
        b.continuous_ev.comp (continuous_snd.prodMk continuous_fst)
      exact (h1.mul h2).mul (hg.comp continuous_fst))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
  simp only []
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only []
  ring

theorem act_mono {a : Ker (μL L G)} (ha : Ker.knn a) {g g' : (Link L → G) → ℝ} (hg : Continuous g)
    (hg' : Continuous g') (h : ∀ V, g V ≤ g' V) (W : Link L → G) : act a g W ≤ act a g' W := by
  unfold act
  refine integral_mono (Ker.integrable_of_cont ((a.continuous_ev.comp (by fun_prop)).mul hg))
    (Ker.integrable_of_cont ((a.continuous_ev.comp (by fun_prop)).mul hg')) fun V => ?_
  exact mul_le_mul_of_nonneg_left (h V) (ha _)

theorem xK_congr (D : Gauge G) (hK : KernelFacts D) {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (h : t = t') :
    xK (L := L) D hK ht = xK D hK ht' := by subst h; rfl

theorem pw_xK (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) :
    ∀ (j : ℕ) (hj : 0 < ((j : ℝ) + 1) * t), pw (xK (L := L) D hK ht) j = xK D hK hj
  | 0, hj => xK_congr D hK ht hj (by simp)
  | j + 1, hj => by
    have hj' : 0 < ((j : ℝ) + 1) * t := by positivity
    show xK D hK ht * pw (xK D hK ht) j = _
    rw [pw_xK D hK ht j hj', xK_mul D hK ht hj']
    exact xK_congr D hK _ hj (by push_cast; ring)

theorem knn_xK (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) : Ker.knn (xK (L := L) D hK ht) :=
  fun p => xf_nonneg D hK ht _ _

theorem knn_KK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Ker.knn (KK (L := L) D hK hP lam ht) :=
  fun p => by rw [ev_KK]; exact mul_nonneg (wf_pos D lam t _).le (xf_nonneg D hK ht _ _)

theorem kle_KK_xK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) {lam : ℝ} (hl : 0 ≤ lam) {t : ℝ}
    (ht : 0 < t) : Ker.kle (KK (L := L) D hK hP lam ht) (xK D hK ht) :=
  fun p => by
    rw [ev_KK, ev_xK]
    exact mul_le_of_le_one_left (xf_nonneg D hK ht _ _) (wf_le_one D hP hl ht _)

theorem act_one_xK (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) (W : Link L → G) :
    act (xK D hK ht) (fun _ => 1) W = 1 := by
  unfold act
  simp only [ev_xK, mul_one]
  exact xf_mass D hK ht W

theorem act_one_KK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t)
    (W : Link L → G) : act (KK D hK hP lam ht) (fun _ => 1) W = wf D lam t W := by
  unfold act
  simp only [ev_KK, mul_one]
  rw [integral_const_mul, xf_mass D hK ht W, mul_one]

theorem mass_pw_KK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) {lam : ℝ} (hl : 0 ≤ lam) {t : ℝ}
    (ht : 0 < t) : ∀ (j : ℕ) (W : Link L → G), act (pw (KK D hK hP lam ht) j) (fun _ => 1) W ≤ 1
  | 0, W => by
    show act (KK D hK hP lam ht) (fun _ => 1) W ≤ 1
    rw [act_one_KK]; exact wf_le_one D hP hl ht W
  | j + 1, W => by
    show act (KK D hK hP lam ht * pw (KK D hK hP lam ht) j) (fun _ => 1) W ≤ 1
    rw [act_mul _ _ continuous_const]
    calc act (KK D hK hP lam ht) (act (pw (KK D hK hP lam ht) j) fun _ => 1) W
        ≤ act (KK D hK hP lam ht) (fun _ => 1) W :=
          act_mono (knn_KK D hK hP lam ht) (cont_act _ continuous_const) continuous_const
            (fun V => mass_pw_KK D hK hP hl ht j V) W
      _ ≤ 1 := by rw [act_one_KK]; exact wf_le_one D hP hl ht W

/-- The error kernel against the frozen weight `c`. -/
noncomputable def errK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t)
    (c : ℝ) (j : ℕ) : Ker (μL L G) :=
  pw (KK D hK hP lam ht) j - (c ^ (j + 1)) • xK D hK (show 0 < ((j : ℝ) + 1) * t by positivity)

theorem errK_succ (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t)
    (c : ℝ) (j : ℕ) (W V : Link L → G) :
    (errK D hK hP lam ht c (j + 1)).ev (W, V) =
      ∫ Z, xf D t W Z * (wf D lam t W * (pw (KK D hK hP lam ht) j).ev (Z, V) -
        c ^ (j + 2) * (xK D hK (show 0 < ((j : ℝ) + 1) * t by positivity)).ev (Z, V)) ∂(μL L G) := by
  have hj : 0 < ((j : ℝ) + 1) * t := by positivity
  have hx : (xK (L := L) D hK (show 0 < (((j + 1 : ℕ) : ℝ) + 1) * t by positivity)) =
      xK D hK ht * xK D hK hj := by
    rw [xK_mul D hK ht hj]; exact xK_congr D hK _ _ (by push_cast; ring)
  unfold errK
  rw [Ker.ev_sub, Ker.ev_smul, hx]
  show (KK (L := L) D hK hP lam ht * pw (KK D hK hP lam ht) j).ev (W, V) - _ = _
  simp only [Ker.ev_mul, ev_KK, ev_xK]
  have hxw : Continuous (fun Z : Link L → G => xf D t W Z) :=
    (cont_xf (L := L) D hK ht).comp (continuous_const.prodMk continuous_id)
  have hE : Continuous (fun Z : Link L → G => (pw (KK D hK hP lam ht) j).ev (Z, V)) :=
    (pw (KK D hK hP lam ht) j).continuous_ev.comp (by fun_prop)
  have hX : Continuous (fun Z : Link L → G => xf D (((j : ℝ) + 1) * t) Z V) :=
    (cont_xf (L := L) D hK hj).comp (continuous_id.prodMk continuous_const)
  have hr : ∫ Z, xf D t W Z * (wf D lam t W * (pw (KK D hK hP lam ht) j).ev (Z, V) -
        c ^ (j + 2) * xf D (((j : ℝ) + 1) * t) Z V) ∂(μL L G) =
      ∫ Z, (wf D lam t W * xf D t W Z * (pw (KK D hK hP lam ht) j).ev (Z, V) -
        c ^ (j + 2) * (xf D t W Z * xf D (((j : ℝ) + 1) * t) Z V)) ∂(μL L G) :=
    integral_congr_ae (Filter.Eventually.of_forall fun Z => by simp only []; ring)
  have i1 : Integrable (fun Z : Link L → G => wf D lam t W * xf D t W Z *
      (pw (KK D hK hP lam ht) j).ev (Z, V)) (μL L G) :=
    Ker.integrable_of_cont ((continuous_const.mul hxw).mul hE)
  have i2 : Integrable (fun Z : Link L → G => c ^ (j + 2) * (xf D t W Z * xf D (((j : ℝ) + 1) * t) Z V))
      (μL L G) := (Ker.integrable_of_cont (hxw.mul hX)).const_mul _
  rw [hr, integral_sub i1 i2, integral_const_mul]

theorem cont_err (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t)
    (c : ℝ) (j : ℕ) : Continuous (fun W : Link L → G => ∫ V, |(errK D hK hP lam ht c j).ev (W, V)| ∂(μL L G)) :=
  Ker.cont_abs_int _

theorem act_sum (a : Ker (μL L G)) (s : Finset ℕ) (g : ℕ → (Link L → G) → ℝ) (hg : ∀ i, Continuous (g i))
    (W : Link L → G) : act a (fun Z => ∑ i ∈ s, g i Z) W = ∑ i ∈ s, act a (g i) W := by
  unfold act
  have : ∀ V, a.ev (W, V) * ∑ i ∈ s, g i V = ∑ i ∈ s, a.ev (W, V) * g i V := fun V => Finset.mul_sum _ _ _
  simp_rw [this]
  exact integral_finsetSum _ fun i _ => Ker.integrable_of_cont ((a.continuous_ev.comp (by fun_prop)).mul (hg i))

theorem act_add (a : Ker (μL L G)) {g h : (Link L → G) → ℝ} (hg : Continuous g) (hh : Continuous h)
    (W : Link L → G) : act a (fun Z => g Z + h Z) W = act a g W + act a h W := by
  unfold act
  simp_rw [mul_add]
  exact integral_add (Ker.integrable_of_cont ((a.continuous_ev.comp (by fun_prop)).mul hg))
    (Ker.integrable_of_cont ((a.continuous_ev.comp (by fun_prop)).mul hh))

/-- The `L¹` error recursion. -/
theorem err_bound (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) {lam : ℝ} (hl : 0 ≤ lam) {t : ℝ}
    (ht : 0 < t) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ (j : ℕ) (W : Link L → G),
      ∫ V, |(errK D hK hP lam ht c j).ev (W, V)| ∂(μL L G) ≤
        |wf D lam t W - c| + ∑ i ∈ Finset.range j,
          act (xK D hK (show 0 < ((i : ℝ) + 1) * t by positivity)) (fun Z => |wf D lam t Z - c|) W
  | 0, W => by
    have : ∀ V, (errK D hK hP lam ht c 0).ev (W, V) = (wf D lam t W - c) * xf D t W V := by
      intro V
      unfold errK
      simp only [Ker.ev_sub, Ker.ev_smul, pw, ev_KK, ev_xK]
      simp only [Nat.cast_zero, zero_add, one_mul, pow_one]; ring
    simp_rw [this, abs_mul, abs_of_nonneg (xf_nonneg D hK ht _ _)]
    rw [integral_const_mul, xf_mass D hK ht W]
    simp
  | j + 1, W => by
    have hj : 0 < ((j : ℝ) + 1) * t := by positivity
    have ih := err_bound D hK hP hl ht hc0 hc1 j
    -- notation
    set E : Ker (μL L G) := pw (KK D hK hP lam ht) j with hE
    set a : Ker (μL L G) := errK D hK hP lam ht c j with ha
    have hΔ : Continuous (fun Z : Link L → G => |wf D lam t Z - c|) :=
      continuous_abs.comp ((cont_wf D hP lam t).sub continuous_const)
    have hxW : Continuous (fun Z : Link L → G => xf D t W Z) :=
      (cont_xf (L := L) D hK ht).comp (continuous_const.prodMk continuous_id)
    have hEc : ∀ V, Continuous (fun Z : Link L → G => E.ev (Z, V)) :=
      fun V => E.continuous_ev.comp (by fun_prop)
    have hac : ∀ V, Continuous (fun Z : Link L → G => |a.ev (Z, V)|) :=
      fun V => continuous_abs.comp (a.continuous_ev.comp (by fun_prop))
    have hE0 : ∀ p, 0 ≤ E.ev p := Ker.pw_nn (knn_KK D hK hP lam ht) j
    -- pointwise bound
    have hpt : ∀ V, |(errK D hK hP lam ht c (j + 1)).ev (W, V)| ≤
        ∫ Z, xf D t W Z * (|wf D lam t W - c| * E.ev (Z, V) + |a.ev (Z, V)|) ∂(μL L G) := by
      intro V
      rw [errK_succ]
      refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ fun Z => ?_)
      · exact (Ker.integrable_of_cont (continuous_abs.comp (hxW.mul
          ((continuous_const.mul (hEc V)).sub (continuous_const.mul
            ((xK D hK hj).continuous_ev.comp (by fun_prop)))))))
      · exact Ker.integrable_of_cont (hxW.mul ((continuous_const.mul (hEc V)).add (hac V)))
      · have hx0 := xf_nonneg D hK ht W Z
        have hid : wf D lam t W * E.ev (Z, V) - c ^ (j + 2) * (xK D hK hj).ev (Z, V) =
            (wf D lam t W - c) * E.ev (Z, V) + c * a.ev (Z, V) := by
          rw [ha]; unfold errK; simp only [Ker.ev_sub, Ker.ev_smul]; rw [← hE]; ring
        rw [abs_mul, abs_of_nonneg hx0, hid]
        refine mul_le_mul_of_nonneg_left ?_ hx0
        calc |(wf D lam t W - c) * E.ev (Z, V) + c * a.ev (Z, V)|
            ≤ |(wf D lam t W - c) * E.ev (Z, V)| + |c * a.ev (Z, V)| := abs_add_le _ _
          _ ≤ |wf D lam t W - c| * E.ev (Z, V) + |a.ev (Z, V)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hE0 _), abs_of_nonneg hc0]
              nlinarith [abs_nonneg (a.ev (Z, V))]
    -- integrate over V
    set err : (Link L → G) → ℝ := fun Z => ∫ V, |a.ev (Z, V)| ∂(μL L G) with herr
    have hcerr : Continuous err := Ker.cont_abs_int a
    have hmass : ∀ Z, ∫ V, E.ev (Z, V) ∂(μL L G) ≤ 1 := by
      intro Z
      have := mass_pw_KK D hK hP hl ht j Z
      simpa [act] using this
    have hjc : Continuous (fun p : (Link L → G) × (Link L → G) =>
        xf D t W p.2 * (|wf D lam t W - c| * E.ev (p.2, p.1) + |a.ev (p.2, p.1)|)) :=
      (hxW.comp continuous_snd).mul ((continuous_const.mul (E.continuous_ev.comp (by fun_prop))).add
        (continuous_abs.comp (a.continuous_ev.comp (by fun_prop))))
    have hswap := swap_cont (μL L G) (μL L G)
      (fun V Z => xf D t W Z * (|wf D lam t W - c| * E.ev (Z, V) + |a.ev (Z, V)|)) hjc
    have hcV : Continuous (fun V => ∫ Z, xf D t W Z * (|wf D lam t W - c| * E.ev (Z, V) + |a.ev (Z, V)|)
        ∂(μL L G)) :=
      cont_param (μL L G) (fun V Z => xf D t W Z * (|wf D lam t W - c| * E.ev (Z, V) + |a.ev (Z, V)|)) hjc
    have hcl : Continuous (fun V => |(errK D hK hP lam ht c (j + 1)).ev (W, V)|) :=
      continuous_abs.comp ((errK D hK hP lam ht c (j + 1)).continuous_ev.comp (by fun_prop))
    have step1 : ∫ V, |(errK D hK hP lam ht c (j + 1)).ev (W, V)| ∂(μL L G) ≤
        |wf D lam t W - c| + act (xK D hK ht) err W := by
      calc ∫ V, |(errK D hK hP lam ht c (j + 1)).ev (W, V)| ∂(μL L G)
          ≤ ∫ V, ∫ Z, xf D t W Z * (|wf D lam t W - c| * E.ev (Z, V) + |a.ev (Z, V)|) ∂(μL L G) ∂(μL L G) :=
            integral_mono (Ker.integrable_of_cont hcl) (Ker.integrable_of_cont hcV) hpt
        _ = ∫ Z, ∫ V, xf D t W Z * (|wf D lam t W - c| * E.ev (Z, V) + |a.ev (Z, V)|) ∂(μL L G) ∂(μL L G) :=
            hswap
        _ ≤ ∫ Z, xf D t W Z * (|wf D lam t W - c| + err Z) ∂(μL L G) := by
            refine integral_mono ?_ ?_ fun Z => ?_
            · have := cont_param (μL L G) (fun Z V => xf D t W Z * (|wf D lam t W - c| * E.ev (Z, V) + |a.ev (Z, V)|))
                (by
                  have : Continuous (fun p : (Link L → G) × (Link L → G) =>
                      xf D t W p.1 * (|wf D lam t W - c| * E.ev (p.1, p.2) + |a.ev (p.1, p.2)|)) :=
                    (hxW.comp continuous_fst).mul ((continuous_const.mul E.continuous_ev).add
                      (continuous_abs.comp a.continuous_ev))
                  exact this)
              exact Ker.integrable_of_cont this
            · exact Ker.integrable_of_cont (hxW.mul (continuous_const.add hcerr))
            · have hx0 := xf_nonneg D hK ht W Z
              have i1 : Integrable (fun V => |wf D lam t W - c| * E.ev (Z, V)) (μL L G) :=
                Ker.integrable_of_cont (continuous_const.mul (E.continuous_ev.comp (by fun_prop)))
              have i2 : Integrable (fun V => |a.ev (Z, V)|) (μL L G) :=
                Ker.integrable_of_cont (continuous_abs.comp (a.continuous_ev.comp (by fun_prop)))
              rw [integral_const_mul, integral_add i1 i2, integral_const_mul]
              refine mul_le_mul_of_nonneg_left ?_ hx0
              have := hmass Z
              have := abs_nonneg (wf D lam t W - c)
              rw [herr]
              nlinarith [abs_nonneg (wf D lam t W - c)]
        _ = |wf D lam t W - c| + act (xK D hK ht) err W := by
            have i1 : Integrable (fun Z => xf D t W Z * |wf D lam t W - c|) (μL L G) :=
              Ker.integrable_of_cont (hxW.mul continuous_const)
            have i2 : Integrable (fun Z => xf D t W Z * err Z) (μL L G) :=
              Ker.integrable_of_cont (hxW.mul hcerr)
            have : ∀ Z, xf D t W Z * (|wf D lam t W - c| + err Z) =
                xf D t W Z * |wf D lam t W - c| + xf D t W Z * err Z := fun Z => by ring
            simp_rw [this]
            rw [integral_add i1 i2, integral_mul_const, xf_mass D hK ht W]
            simp [act, ev_xK]
    -- apply the induction hypothesis
    have hgΔ := hΔ
    have hS : ∀ i : ℕ, Continuous (fun Z : Link L → G =>
        act (xK D hK (show 0 < ((i : ℝ) + 1) * t by positivity)) (fun Z => |wf D lam t Z - c|) Z) :=
      fun i => cont_act _ hΔ
    have hSum : Continuous (fun Z : Link L → G => |wf D lam t Z - c| + ∑ i ∈ Finset.range j,
        act (xK D hK (show 0 < ((i : ℝ) + 1) * t by positivity)) (fun Z => |wf D lam t Z - c|) Z) :=
      hΔ.add (continuous_finsetSum _ fun i _ => hS i)
    have step2 : act (xK D hK ht) err W ≤ act (xK D hK ht) (fun Z => |wf D lam t Z - c| + ∑ i ∈ Finset.range j,
        act (xK D hK (show 0 < ((i : ℝ) + 1) * t by positivity)) (fun Z => |wf D lam t Z - c|) Z) W :=
      act_mono (knn_xK D hK ht) hcerr hSum (fun Z => ih Z) W
    have step3 : act (xK D hK ht) (fun Z => |wf D lam t Z - c| + ∑ i ∈ Finset.range j,
        act (xK D hK (show 0 < ((i : ℝ) + 1) * t by positivity)) (fun Z => |wf D lam t Z - c|) Z) W =
        act (xK D hK ht) (fun Z => |wf D lam t Z - c|) W + ∑ i ∈ Finset.range j,
          act (xK D hK (show 0 < (((i + 1 : ℕ) : ℝ) + 1) * t by positivity)) (fun Z => |wf D lam t Z - c|) W := by
      rw [act_add _ hΔ (continuous_finsetSum _ fun i _ => hS i),
        act_sum _ _ (fun i Z => act (xK D hK (show 0 < ((i : ℝ) + 1) * t by positivity))
          (fun Z => |wf D lam t Z - c|) Z) hS]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : 0 < ((i : ℝ) + 1) * t := by positivity
      rw [← act_mul _ _ hΔ, xK_mul D hK ht hi]
      have : xK (L := L) D hK (add_pos ht hi) = xK D hK (show 0 < (((i + 1 : ℕ) : ℝ) + 1) * t by positivity) :=
        xK_congr D hK _ _ (by push_cast; ring)
      rw [this]
    have hsum : ∑ i ∈ Finset.range (j + 1),
        act (xK D hK (show 0 < ((i : ℝ) + 1) * t by positivity)) (fun Z => |wf D lam t Z - c|) W =
        ∑ i ∈ Finset.range j,
          act (xK D hK (show 0 < (((i + 1 : ℕ) : ℝ) + 1) * t by positivity)) (fun Z => |wf D lam t Z - c|) W +
        act (xK D hK ht) (fun Z => |wf D lam t Z - c|) W := by
      rw [Finset.sum_range_succ']
      congr 1
      have : xK (L := L) D hK (show 0 < (((0 : ℕ) : ℝ) + 1) * t by positivity) = xK D hK ht :=
        xK_congr D hK _ _ (by simp)
      rw [this]
    rw [hsum]
    linarith [step1, step2, step3]

theorem wf_nat (D : Gauge G) (lam t : ℝ) (j : ℕ) (U : Link L → G) :
    wf D lam (((j : ℝ) + 1) * t) U = wf D lam t U ^ (j + 1) := by
  unfold wf
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `L¹` distance between `(w x)^{j+1}` and the frozen-weight kernel. -/
theorem Nn_diff_le (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) {lam : ℝ} (hl : 0 ≤ lam) {t : ℝ}
    (ht : 0 < t) (j : ℕ) :
    Ker.Nn (pw (KK (L := L) D hK hP lam ht) j - KK D hK hP lam (show 0 < ((j : ℝ) + 1) * t by positivity)) ≤
      ∑ i ∈ Finset.range j, ∫ U, ∫ Z, xf D (((i : ℝ) + 1) * t) U Z * |wf D lam t Z - wf D lam t U|
        ∂(μL L G) ∂(μL L G) := by
  have hj : 0 < ((j : ℝ) + 1) * t := by positivity
  have hE : ∀ U V : Link L → G, (pw (KK D hK hP lam ht) j - KK D hK hP lam hj).ev (U, V) =
      (errK D hK hP lam ht (wf D lam t U) j).ev (U, V) := by
    intro U V
    unfold errK
    simp only [Ker.ev_sub, Ker.ev_smul, ev_KK, ev_xK, wf_nat]
  have hc : ∀ i : ℕ, Continuous (fun U : Link L → G => ∫ Z, xf D (((i : ℝ) + 1) * t) U Z *
      |wf D lam t Z - wf D lam t U| ∂(μL L G)) := by
    intro i
    have hi : 0 < ((i : ℝ) + 1) * t := by positivity
    refine cont_param (μL L G) (fun U Z => xf D (((i : ℝ) + 1) * t) U Z * |wf D lam t Z - wf D lam t U|) ?_
    exact ((cont_xf (L := L) D hK hi)).mul (continuous_abs.comp
      (((cont_wf (L := L) D hP lam t).comp continuous_snd).sub ((cont_wf (L := L) D hP lam t).comp continuous_fst)))
  unfold Ker.Nn
  have hpt : ∀ U : Link L → G, ∫ V, |(pw (KK D hK hP lam ht) j - KK D hK hP lam hj).ev (U, V)| ∂(μL L G) ≤
      ∑ i ∈ Finset.range j, ∫ Z, xf D (((i : ℝ) + 1) * t) U Z * |wf D lam t Z - wf D lam t U| ∂(μL L G) := by
    intro U
    simp_rw [hE U]
    have := err_bound D hK hP hl ht (wf_pos D lam t U).le (wf_le_one D hP hl ht U) j U
    simpa [act, ev_xK] using this
  calc _ ≤ ∫ U, ∑ i ∈ Finset.range j, ∫ Z, xf D (((i : ℝ) + 1) * t) U Z * |wf D lam t Z - wf D lam t U|
        ∂(μL L G) ∂(μL L G) :=
        integral_mono (Ker.integrable_of_cont (Ker.cont_abs_int _))
          (Ker.integrable_of_cont (continuous_finsetSum _ fun i _ => hc i)) hpt
    _ = _ := integral_finsetSum _ fun i _ => Ker.integrable_of_cont (hc i)

end
end UVLean
