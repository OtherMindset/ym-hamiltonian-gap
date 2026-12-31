/- Job Eb3: group estimates for `SU(2)` (and the trivial `U(1)` identities).  No `sorry`. -/
import LongTable.Eb3a
import LongTable.LieSU2
import LongTable.LieU1
import LongTable.S10a2

open Set Metric Filter Topology UVLean.Lat3 UVLean.SU2k

namespace UVLean.Eb

open LieSU2

local notation "ℍ" => Quaternion ℝ

/-! ### a smooth formula for the logarithm -/

/-- the coefficients of `arctan x / x` as a series in `x²` -/
noncomputable def atc (n : ℕ) : ℝ := (-1) ^ n / (2 * n + 1)

/-- `A(t) = Σ (-t)^n / (2n+1)` -/
noncomputable def Aser (t : ℝ) : ℝ := (FormalMultilinearSeries.ofScalars ℝ atc).sum t

theorem Aser_eq (t : ℝ) : Aser t = ∑' n, atc n * t ^ n := by
  unfold Aser FormalMultilinearSeries.sum
  refine tsum_congr (fun n => ?_)
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

theorem Aser_radius : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ atc).radius := by
  have h := (FormalMultilinearSeries.ofScalars ℝ atc).le_radius_of_bound 1 (r := 1) (fun n => ?_)
  · simpa using h
  · rw [FormalMultilinearSeries.ofScalars_norm]
    simp only [NNReal.coe_one, one_pow, mul_one, atc, norm_div, norm_pow, norm_neg, norm_one]
    have h1 : (1 : ℝ) ≤ ‖(2 * (n : ℝ) + 1)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact (div_le_one (by linarith)).2 h1

theorem Aser_smooth : ContDiffOn ℝ 2 Aser (ball (0 : ℝ) 1) := by
  have hp : 0 < (FormalMultilinearSeries.ofScalars ℝ atc).radius :=
    lt_of_lt_of_le one_pos Aser_radius
  have h := ((FormalMultilinearSeries.ofScalars ℝ atc).hasFPowerSeriesOnBall hp).analyticOnNhd
  refine (h.contDiffOn isOpen_eball.uniqueDiffOn).mono (fun x hx => ?_)
  rw [mem_ball_zero_iff] at hx
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ Aser_radius
  have : ‖x‖ₑ < ENNReal.ofReal 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hx
  simpa using this

theorem mul_Aser {x : ℝ} (hx : ‖x‖ < 1) : x * Aser (x ^ 2) = Real.arctan x := by
  rw [Aser_eq, ← tsum_mul_left, ← (Real.hasSum_arctan hx).tsum_eq]
  refine tsum_congr (fun n => ?_)
  unfold atc
  push_cast
  ring

/-- real and imaginary parts as continuous linear maps -/
noncomputable def reL : ℍ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q.re
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }

noncomputable def imL : ℍ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q.im
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }

theorem reL_apply (q : ℍ) : reL q = q.re := rfl
theorem imL_apply (q : ℍ) : imL q = q.im := rfl

/-- the smooth logarithm near `1` -/
noncomputable def Lq (q : ℍ) : ℍ :=
  (2 * (Aser (‖q.im‖ ^ 2 / q.re ^ 2) / q.re)) • q.im

/-- where `Lq` is smooth -/
def OL : Set ℍ := {q | 0 < q.re ∧ ‖q.im‖ ^ 2 < q.re ^ 2}

theorem OL_open : IsOpen OL := by
  have c1 : Continuous fun q : ℍ => q.re := reL.continuous
  have c2 : Continuous fun q : ℍ => ‖q.im‖ ^ 2 := (imL.continuous.norm).pow 2
  exact (isOpen_lt continuous_const c1).inter (isOpen_lt c2 (c1.pow 2))

theorem Lq_smooth : ContDiffOn ℝ 2 Lq OL := by
  have hre : ContDiffOn ℝ 2 (fun q : ℍ => q.re) OL := reL.contDiff.contDiffOn
  have him : ContDiffOn ℝ 2 (fun q : ℍ => q.im) OL := imL.contDiff.contDiffOn
  have hsq : ContDiffOn ℝ 2 (fun q : ℍ => ‖q.im‖ ^ 2 / q.re ^ 2) OL :=
    (him.norm_sq ℝ).div (hre.pow 2) (fun q hq => pow_ne_zero 2 hq.1.ne')
  have maps : MapsTo (fun q : ℍ => ‖q.im‖ ^ 2 / q.re ^ 2) OL (ball (0 : ℝ) 1) := by
    intro q hq
    have h2 : 0 < q.re ^ 2 := pow_pos hq.1 2
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one h2]
    exact hq.2
  have hA := Aser_smooth.comp hsq maps
  exact (contDiffOn_const.mul (hA.div hre (fun q hq => hq.1.ne'))).smul him

/-- `Lq` is the logarithm of the chart -/
theorem Lq_eq_logq {g : S3} (hg : ‖S3.val g - 1‖ < 1 / 4) :
    S3.val g ∈ OL ∧ Lq (S3.val g) = logq g := by
  set q := S3.val g with hq
  have hc : 31 / 32 < q.re := re_pos_of_near hg
  have hv : ‖q.im‖ ^ 2 = 1 - q.re ^ 2 := im_sq g
  have hc0 : 0 < q.re := by linarith
  have hc1 : q.re ≤ 1 := (abs_le.1 (re_abs_le g)).2
  have hlt : ‖q.im‖ ^ 2 < q.re ^ 2 := by rw [hv]; nlinarith
  refine ⟨⟨hc0, hlt⟩, ?_⟩
  unfold Lq logq
  rw [← hq]
  by_cases h0 : q.im = 0
  · simp [h0]
  have hn : 0 < ‖q.im‖ := norm_pos_iff.2 h0
  congr 2
  set x := ‖q.im‖ / q.re with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0, hx, div_lt_one hc0]
    exact (abs_lt_of_sq_lt_sq' hlt hc0.le).2
  have e1 : ‖q.im‖ ^ 2 / q.re ^ 2 = x ^ 2 := by rw [hx, div_pow]
  have ang : Real.arctan x = Real.arccos q.re := by
    rw [Real.arccos_eq_arctan hc0]
    congr 1
    rw [hx]
    congr 1
    rw [← hv, Real.sqrt_sq hn.le]
  have key := mul_Aser hx1
  rw [ang] at key
  rw [e1, ← key, hx]
  field_simp

/-! ### the exponential -/

theorem expq_exp {y : ℍ} (hy : y.re = 0) : expq y = NormedSpace.exp ((1 / 2 : ℝ) • y) := by
  have h2 : ((1 / 2 : ℝ) • y).re = 0 := by simp [hy]
  rw [Quaternion.exp_of_re_eq_zero _ h2]
  have hn : ‖(1 / 2 : ℝ) • y‖ = ‖y‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  rw [hn]
  unfold expq
  congr 1
  by_cases h : y = 0
  · simp [h]
  have h0 : 0 < ‖y‖ := norm_pos_iff.2 h
  rw [smul_smul]
  congr 1
  have hne : ‖y‖ / 2 ≠ 0 := by positivity
  rw [Real.sinc_of_ne_zero hne]
  field_simp

/-- the smooth exponential on the pure quaternions -/
noncomputable def Eq2 (y : P) : ℍ := NormedSpace.exp ((1 / 2 : ℝ) • (y : ℍ))

theorem Eq2_smooth : ContDiff ℝ 2 Eq2 := by
  have h : ContDiff ℝ 2 (fun q : ℍ => NormedSpace.exp q) :=
    contDiff_iff_contDiffAt.2 (fun q => (NormedSpace.exp_analytic (𝕂 := ℝ) q).contDiffAt)
  exact h.comp ((pureQ.subtypeL.contDiff).const_smul (1 / 2 : ℝ))

theorem val_expo (y : P) : S3.val (lieSU2.expo y) = Eq2 y := by
  have h : S3.val (lieSU2.expo y) = expq (y : ℍ) := rfl
  rw [h, expq_exp y.2]; rfl

/-- `Lq` of a product of exponentials is the chart logarithm, when the product is near `1` -/
theorem Lq_of {g : S3} (hg : lieSU2.dist1 g < 1 / 4) :
    S3.val g ∈ OL ∧ Lq (S3.val g) = (lieSU2.Log g : P).1 := by
  change ‖S3.val g - 1‖ < 1 / 4 at hg
  exact Lq_eq_logq hg

theorem est3 : LieEst3 lieSU2 := lieEst3_SU2

/-! ### `3a`, `3b`, `3c` -/

/-- `𝖣(α,y) = Log(e^α e^y) − α − y` -/
noncomputable def Dg {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (Lg : LieData G) (α y : Lg.𝔤) : Lg.𝔤 := Lg.Log (Lg.expo α * Lg.expo y) - α - y

/-- `𝖤(z,ζ) = Log(e^{−z} e^{z+ζ}) − ζ` -/
noncomputable def Eg {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (Lg : LieData G) (z ζ : Lg.𝔤) : Lg.𝔤 := Lg.Log (Lg.expo (-z) * Lg.expo (z + ζ)) - ζ

/-! the chart of `lieSU2`, typed on the pure quaternions -/

noncomputable def ex (y : P) : S3 := lieSU2.expo y
noncomputable def lg (g : S3) : P := lieSU2.Log g
noncomputable def adP (g : S3) (y : P) : P := lieSU2.Ad g y

theorem ex_zero : ex 0 = 1 := lieSU2.expo_zero
theorem lg_one : lg 1 = 0 := lieSU2.Log_one
theorem lg_ex (y : P) (hy : ‖y‖ ≤ 1 / 8) : lg (ex y) = y := lieEst3_SU2.Log_expo y hy
theorem dist_ex (y : P) : ‖S3.val (ex y) - 1‖ ≤ ‖y‖ := lieEst3_SU2.dist_expo_le y
theorem val_ex (y : P) : S3.val (ex y) = Eq2 y := val_expo y
theorem norm_adP (g : S3) (y : P) : ‖adP g y‖ = ‖y‖ := (lieSU2.Ad g).norm_map y
theorem ex_adP (g : S3) (y : P) : ex (adP g y) = g * ex y * g⁻¹ := lieSU2.expo_Ad g y
theorem ex_lg (g : S3) (hg : lieSU2.dist1 g < 1 / 4) : ex (lg g) = g := lieSU2.expo_Log g hg

theorem ex_neg_mul (u : P) : ex (-u) * ex u = 1 := by
  apply Subtype.ext
  show S3.val _ = S3.val _
  rw [val_mul, val_ex, val_ex, val_one]
  unfold Eq2
  have cm : Commute ((1 / 2 : ℝ) • ((-u : P) : ℍ)) ((1 / 2 : ℝ) • (u : ℍ)) := by
    rw [show ((-u : P) : ℍ) = -(u : ℍ) from rfl, smul_neg]
    exact (Commute.refl _).neg_left
  have h := Quaternion.exp_of_re_eq_zero (0 : ℍ) rfl
  have z : NormedSpace.exp (0 : ℍ) = 1 := by simpa using h
  have add : NormedSpace.exp ((1 / 2 : ℝ) • ((-u : P) : ℍ) + (1 / 2 : ℝ) • (u : ℍ))
      = NormedSpace.exp ((1 / 2 : ℝ) • ((-u : P) : ℍ)) * NormedSpace.exp ((1 / 2 : ℝ) • (u : ℍ)) := by
    letI : NormedAlgebra ℚ ℍ := NormedAlgebra.restrictScalars ℚ ℝ ℍ
    exact NormedSpace.exp_add_of_commute cm
  rw [← add, show ((-u : P) : ℍ) = -(u : ℍ) from rfl, smul_neg, neg_add_cancel, z]

theorem ex_neg (u : P) : ex (-u) = (ex u)⁻¹ := eq_inv_of_mul_eq_one_left (ex_neg_mul u)

noncomputable def DP (α y : P) : P := lg (ex α * ex y) - α - y
noncomputable def EP (z ζ : P) : P := lg (ex (-z) * ex (z + ζ)) - ζ

theorem near2 (a b : P) (ha : ‖a‖ ≤ 1 / 20) (hb : ‖b‖ ≤ 1 / 20) :
    lieSU2.dist1 (ex a * ex b) < 1 / 4 := by
  change ‖S3.val (ex a * ex b) - 1‖ < 1 / 4
  have h1 : ‖S3.val (ex a) - 1‖ ≤ ‖a‖ := est3.dist_expo_le a
  have h2 : ‖S3.val (ex b) - 1‖ ≤ ‖b‖ := est3.dist_expo_le b
  rw [val_mul]
  have e : S3.val (ex a) * S3.val (ex b) - 1
      = S3.val (ex a) * (S3.val (ex b) - 1) + (S3.val (ex a) - 1) := by
    rw [mul_sub, mul_one]; abel
  rw [e]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_mul, S3.norm_val, one_mul]
  linarith

/-- `F(α,y) = 𝖣(α,y)` in smooth form -/
noncomputable def FD (p : P × P) : ℍ := Lq (Eq2 p.1 * Eq2 p.2) - (p.1 : ℍ) - (p.2 : ℍ)

noncomputable def FE (p : P × P) : ℍ := Lq (Eq2 (-p.1) * Eq2 (p.1 + p.2)) - (p.2 : ℍ)

def OD : Set (P × P) := {p | Eq2 p.1 * Eq2 p.2 ∈ OL}

def OE : Set (P × P) := {p | Eq2 (-p.1) * Eq2 (p.1 + p.2) ∈ OL}

theorem OD_open : IsOpen OD :=
  OL_open.preimage ((Eq2_smooth.continuous.comp continuous_fst).mul
    (Eq2_smooth.continuous.comp continuous_snd))

theorem OE_open : IsOpen OE :=
  OL_open.preimage ((Eq2_smooth.continuous.comp continuous_fst.neg).mul
    (Eq2_smooth.continuous.comp (continuous_fst.add continuous_snd)))

theorem sm_coe : ContDiff ℝ 2 (fun y : P => (y : ℍ)) := pureQ.subtypeL.contDiff

theorem FD_smooth : ContDiffOn ℝ 2 FD OD := by
  have h : ContDiff ℝ 2 (fun p : P × P => Eq2 p.1 * Eq2 p.2) :=
    (Eq2_smooth.comp contDiff_fst).mul (Eq2_smooth.comp contDiff_snd)
  exact ((Lq_smooth.comp h.contDiffOn (fun p hp => hp)).sub
    (sm_coe.comp contDiff_fst).contDiffOn).sub (sm_coe.comp contDiff_snd).contDiffOn

theorem FE_smooth : ContDiffOn ℝ 2 FE OE := by
  have h : ContDiff ℝ 2 (fun p : P × P => Eq2 (-p.1) * Eq2 (p.1 + p.2)) :=
    (Eq2_smooth.comp contDiff_fst.neg).mul (Eq2_smooth.comp (contDiff_fst.add contDiff_snd))
  exact (Lq_smooth.comp h.contDiffOn (fun p hp => hp)).sub (sm_coe.comp contDiff_snd).contDiffOn

theorem FD_eq {α y : P} (h : lieSU2.dist1 (ex α * ex y) < 1 / 4) :
    Eq2 α * Eq2 y ∈ OL ∧ FD (α, y) = (DP α y : ℍ) := by
  obtain ⟨h1, h2⟩ := Lq_of h
  rw [val_mul, val_ex, val_ex] at h1 h2
  refine ⟨h1, ?_⟩
  unfold FD DP
  rw [h2]
  rfl

theorem FE_eq {z ζ : P} (h : lieSU2.dist1 (ex (-z : P) * ex (z + ζ : P)) < 1 / 4) :
    Eq2 (-z) * Eq2 (z + ζ) ∈ OL ∧ FE (z, ζ) = (EP z ζ : ℍ) := by
  obtain ⟨h1, h2⟩ := Lq_of h
  rw [val_mul, val_ex, val_ex] at h1 h2
  refine ⟨h1, ?_⟩
  unfold FE EP
  rw [h2]
  rfl

theorem DP_zero_left (y : P) (hy : ‖y‖ ≤ 1 / 8) : DP 0 y = 0 := by
  unfold DP
  rw [ex_zero, one_mul, lg_ex y hy, sub_zero, sub_self]

theorem DP_zero_right (α : P) (hα : ‖α‖ ≤ 1 / 8) : DP α 0 = 0 := by
  unfold DP
  rw [ex_zero, mul_one, lg_ex α hα, sub_zero, sub_self]

theorem OD_cb : closedBall (0 : P × P) (1 / 20) ⊆ OD := by
  intro p hp
  rw [mem_closedBall_zero_iff, Prod.norm_def] at hp
  exact (FD_eq (near2 p.1 p.2 ((le_max_left _ _).trans hp) ((le_max_right _ _).trans hp))).1

theorem OE_cb : closedBall (0 : P × P) (1 / 45) ⊆ OE := by
  intro p hp
  rw [mem_closedBall_zero_iff, Prod.norm_def] at hp
  have h1 : ‖p.1‖ ≤ 1 / 45 := (le_max_left _ _).trans hp
  have h2 : ‖p.2‖ ≤ 1 / 45 := (le_max_right _ _).trans hp
  refine (FE_eq (near2 (-p.1) (p.1 + p.2) (by rw [norm_neg]; linarith) ?_)).1
  exact (norm_add_le _ _).trans (by linarith)

/-- **3a and 3b** for `SU(2)`, arguments of norm at most `1/100`. -/
theorem three_abP : ∃ C : ℝ, 0 ≤ C ∧ ∀ α y : P, ‖α‖ ≤ 1 / 100 → ‖y‖ ≤ 1 / 100 →
    ‖DP α y‖ ≤ C * ‖α‖ * ‖y‖ ∧ ‖DP α y + DP (-α : P) y‖ ≤ C * ‖α‖ ^ 2 := by
  have zl : ∀ y : P, ‖y‖ ≤ 1 / 50 → FD (0, y) = 0 := by
    intro y hy
    rw [(FD_eq (near2 0 y (by norm_num) (by linarith))).2]
    rw [DP_zero_left y (le_trans hy (by norm_num))]; rfl
  have zr : ∀ α : P, ‖α‖ ≤ 1 / 50 → FD (α, 0) = 0 := by
    intro α hα
    rw [(FD_eq (near2 α 0 (by linarith) (by norm_num))).2]
    rw [DP_zero_right α (le_trans hα (by norm_num))]; rfl
  have sub : closedBall (0 : P × P) (1 / 50) ⊆ OD :=
    (closedBall_subset_closedBall (by norm_num)).trans OD_cb
  obtain ⟨M1, hM1, m1⟩ := mixed OD_open FD_smooth (R := 1 / 50) (by norm_num) sub
    (fun x _ hx => zr x hx) zl (by norm_num)
  obtain ⟨M2, hM2, m2⟩ := even_part OD_open FD_smooth (R := 1 / 50) (by norm_num) sub zl
  refine ⟨max M1 M2, le_max_of_le_left hM1, fun α y hα hy => ?_⟩
  have na : ‖(-α : P)‖ ≤ 1 / 100 := by rw [norm_neg]; exact hα
  have e1 := (FD_eq (near2 α y (by linarith) (by linarith))).2
  have e2 := (FD_eq (near2 (-α) y (by linarith) (by linarith))).2
  constructor
  · have h := m1 α 0 y y (by linarith) (by norm_num) (by linarith) (by linarith)
    rw [zl y (by linarith), sub_zero, sub_zero, norm_zero, zero_mul, add_zero, e1] at h
    change ‖(DP α y : ℍ)‖ ≤ max M1 M2 * ‖α‖ * ‖y‖
    refine h.trans ?_
    calc M1 * (‖y‖ * ‖α‖) = M1 * ‖α‖ * ‖y‖ := by ring
      _ ≤ max M1 M2 * ‖α‖ * ‖y‖ := by gcongr; exact le_max_left _ _
  · have h := m2 α y (by linarith) (by linarith)
    rw [e1, e2] at h
    change ‖(DP α y : ℍ) + (DP (-α : P) y : ℍ)‖
      ≤ max M1 M2 * ‖α‖ ^ 2
    exact h.trans (by gcongr; exact le_max_right _ _)

/-- **3c** for `SU(2)` -/
theorem three_cP : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ζ z' ζ' : P, ‖z‖ ≤ 1 / 100 → ‖ζ‖ ≤ 1 / 100 →
    ‖z'‖ ≤ 1 / 100 → ‖ζ'‖ ≤ 1 / 100 →
    ‖EP z ζ‖ ≤ C * ‖z‖ * ‖ζ‖ ∧
    ‖EP z ζ - EP z' ζ'‖
      ≤ C * (‖ζ‖ + ‖ζ'‖) * ‖z - z'‖ + C * (‖z‖ + ‖z'‖) * ‖ζ - ζ'‖ := by
  have near : ∀ z ζ : P, ‖z‖ ≤ 1 / 45 → ‖ζ‖ ≤ 1 / 45 →
      lieSU2.dist1 (ex (-z : P) * ex (z + ζ : P)) < 1 / 4 := by
    intro z ζ hz hζ
    exact near2 (-z) (z + ζ) (by rw [norm_neg]; linarith)
      ((norm_add_le _ _).trans (by linarith))
  have zl : ∀ ζ : P, ‖ζ‖ ≤ 1 / 45 → FE (0, ζ) = 0 := by
    intro ζ hζ
    rw [(FE_eq (near 0 ζ (by norm_num) hζ)).2]
    have : EP (0 : P) ζ = 0 := by
      unfold EP
      rw [neg_zero, zero_add, ex_zero, one_mul, lg_ex ζ (by linarith), sub_self]
    rw [this]; rfl
  have zr : ∀ z : P, ‖z‖ ≤ 1 / 45 → FE (z, 0) = 0 := by
    intro z hz
    rw [(FE_eq (near z 0 hz (by norm_num))).2]
    have : EP z (0 : P) = 0 := by
      unfold EP
      rw [add_zero, ex_neg_mul, lg_one, sub_zero]
    rw [this]; rfl
  obtain ⟨M, hM, m⟩ := mixed OE_open FE_smooth (R := 1 / 45) (by norm_num) OE_cb
    (fun x _ hx => zr x hx) zl (by norm_num)
  refine ⟨M, hM, fun z ζ z' ζ' hz hζ hz' hζ' => ?_⟩
  have e1 := (FE_eq (near z ζ (by linarith) (by linarith))).2
  have e2 := (FE_eq (near z' ζ' (by linarith) (by linarith))).2
  constructor
  · have h := m z 0 ζ ζ (by linarith) (by norm_num) (by linarith) (by linarith)
    rw [zl ζ (by linarith), sub_zero, sub_zero, norm_zero, zero_mul, add_zero, e1] at h
    change ‖(EP z ζ : ℍ)‖ ≤ M * ‖z‖ * ‖ζ‖
    refine h.trans (le_of_eq ?_)
    ring
  · have h := m z z' ζ ζ' (by linarith) (by linarith) (by linarith) (by linarith)
    rw [e1, e2] at h
    change ‖(EP z ζ : ℍ) - (EP z' ζ' : ℍ)‖
      ≤ M * (‖ζ‖ + ‖ζ'‖) * ‖z - z'‖ + M * (‖z‖ + ‖z'‖) * ‖ζ - ζ'‖
    refine h.trans ?_
    have a : ‖ζ‖ * ‖z - z'‖ ≤ (‖ζ‖ + ‖ζ'‖) * ‖z - z'‖ := by
      gcongr; exact le_add_of_nonneg_right (norm_nonneg _)
    have b : ‖z'‖ * ‖ζ - ζ'‖ ≤ (‖z‖ + ‖z'‖) * ‖ζ - ζ'‖ := by
      gcongr; exact le_add_of_nonneg_left (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add a b) hM]

/-! ### `3d` -/

/-- the four-link remainder as a function of `(y, ψ)`, `ψ = Log H` -/
noncomputable def F4 (p : (P × P × P × P) × P) : ℍ :=
  Lq (Eq2 p.1.1 * Eq2 p.1.2.1 * Eq2 (-p.1.2.2.1) * Eq2 (-p.1.2.2.2) * Eq2 p.2) - (p.2 : ℍ)
    - ((p.1.1 : ℍ) + (p.1.2.1 : ℍ) - (p.1.2.2.1 : ℍ) - (p.1.2.2.2 : ℍ))

noncomputable def prod4 (p : (P × P × P × P) × P) : S3 :=
  ex p.1.1 * ex p.1.2.1 * ex (-p.1.2.2.1 : P) *
    ex (-p.1.2.2.2 : P) * ex p.2

def O4 : Set ((P × P × P × P) × P) :=
  {p | Eq2 p.1.1 * Eq2 p.1.2.1 * Eq2 (-p.1.2.2.1) * Eq2 (-p.1.2.2.2) * Eq2 p.2 ∈ OL}

theorem val_prod4 (p : (P × P × P × P) × P) : S3.val (prod4 p)
    = Eq2 p.1.1 * Eq2 p.1.2.1 * Eq2 (-p.1.2.2.1) * Eq2 (-p.1.2.2.2) * Eq2 p.2 := by
  unfold prod4
  simp only [val_mul, val_ex]

theorem F4_cont_prod : ContDiff ℝ 2 (fun p : (P × P × P × P) × P =>
    Eq2 p.1.1 * Eq2 p.1.2.1 * Eq2 (-p.1.2.2.1) * Eq2 (-p.1.2.2.2) * Eq2 p.2) := by
  have a : ContDiff ℝ 2 (fun p : (P × P × P × P) × P => p.1.1) := contDiff_fst.comp contDiff_fst
  have b : ContDiff ℝ 2 (fun p : (P × P × P × P) × P => p.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have c : ContDiff ℝ 2 (fun p : (P × P × P × P) × P => p.1.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have d : ContDiff ℝ 2 (fun p : (P × P × P × P) × P => p.1.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  exact ((((Eq2_smooth.comp a).mul (Eq2_smooth.comp b)).mul (Eq2_smooth.comp c.neg)).mul
    (Eq2_smooth.comp d.neg)).mul (Eq2_smooth.comp contDiff_snd)

theorem O4_open : IsOpen O4 := OL_open.preimage F4_cont_prod.continuous

theorem F4_smooth : ContDiffOn ℝ 2 F4 O4 := by
  have a : ContDiff ℝ 2 (fun p : (P × P × P × P) × P => (p.1.1 : ℍ)) :=
    sm_coe.comp (contDiff_fst.comp contDiff_fst)
  have b : ContDiff ℝ 2 (fun p : (P × P × P × P) × P => (p.1.2.1 : ℍ)) :=
    sm_coe.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  have c : ContDiff ℝ 2 (fun p : (P × P × P × P) × P => (p.1.2.2.1 : ℍ)) :=
    sm_coe.comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  have d : ContDiff ℝ 2 (fun p : (P × P × P × P) × P => (p.1.2.2.2 : ℍ)) :=
    sm_coe.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  have e : ContDiff ℝ 2 (fun p : (P × P × P × P) × P => (p.2 : ℍ)) := sm_coe.comp contDiff_snd
  exact ((Lq_smooth.comp F4_cont_prod.contDiffOn (fun p hp => hp)).sub e.contDiffOn).sub
    (((a.add b).sub c).sub d).contDiffOn

theorem near_list (a b c d e : P) (ha : ‖a‖ ≤ 1 / 30) (hb : ‖b‖ ≤ 1 / 30) (hc : ‖c‖ ≤ 1 / 30)
    (hd : ‖d‖ ≤ 1 / 30) (he : ‖e‖ ≤ 1 / 30) :
    lieSU2.dist1 (ex a * ex b * ex c * ex d *
      ex e) < 1 / 4 := by
  have m : ∀ g h : S3, ‖S3.val (g * h) - 1‖ ≤ ‖S3.val g - 1‖ + ‖S3.val h - 1‖ := by
    intro g h
    rw [val_mul]
    have e : S3.val g * S3.val h - 1 = S3.val g * (S3.val h - 1) + (S3.val g - 1) := by
      rw [mul_sub, mul_one]; abel
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, S3.norm_val, one_mul, add_comm]
  have k : ∀ y : P, ‖S3.val (ex y) - 1‖ ≤ ‖y‖ := dist_ex
  change ‖S3.val (ex a * ex b * ex c * ex d *
      ex e) - 1‖ < 1 / 4
  have h1 := m (ex a * ex b * ex c * ex d) (ex e)
  have h2 := m (ex a * ex b * ex c) (ex d)
  have h3 := m (ex a * ex b) (ex c)
  have h4 := m (ex a) (ex b)
  linarith [k a, k b, k c, k d, k e]

theorem F4_eq {p : (P × P × P × P) × P} (h : lieSU2.dist1 (prod4 p) < 1 / 4) :
    p ∈ O4 ∧ F4 p = ((lg (prod4 p) : P) : ℍ) - (p.2 : ℍ)
      - ((p.1.1 : ℍ) + (p.1.2.1 : ℍ) - (p.1.2.2.1 : ℍ) - (p.1.2.2.2 : ℍ)) := by
  obtain ⟨h1, h2⟩ := Lq_of h
  rw [val_prod4] at h1 h2
  exact ⟨h1, by unfold F4; rw [h2]; rfl⟩

/-- the remainder of the logarithm of four small factors in front of `e^ψ` -/
theorem four_factors : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b c d ψ : P), ‖a‖ ≤ 1 / 100 → ‖b‖ ≤ 1 / 100 →
    ‖c‖ ≤ 1 / 100 → ‖d‖ ≤ 1 / 100 → ‖ψ‖ ≤ 1 / 100 →
    ‖((lg (prod4 ((a, b, c, d), ψ)) : P) : ℍ) - (ψ : ℍ)
        - ((a : ℍ) + (b : ℍ) - (c : ℍ) - (d : ℍ))‖
      ≤ C * (‖(a, b, c, d)‖ + ‖ψ‖) * ‖(a, b, c, d)‖ := by
  have comp : ∀ (y : P × P × P × P), ‖y‖ ≤ 1 / 40 →
      ‖y.1‖ ≤ 1 / 40 ∧ ‖y.2.1‖ ≤ 1 / 40 ∧ ‖y.2.2.1‖ ≤ 1 / 40 ∧ ‖y.2.2.2‖ ≤ 1 / 40 := by
    intro y hy
    simp only [Prod.norm_def, max_le_iff] at hy
    exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2⟩
  have near : ∀ p : (P × P × P × P) × P, ‖p.1‖ ≤ 1 / 40 → ‖p.2‖ ≤ 1 / 40 →
      lieSU2.dist1 (prod4 p) < 1 / 4 := by
    intro p h1 h2
    obtain ⟨u1, u2, u3, u4⟩ := comp p.1 h1
    exact near_list _ _ _ _ _ (by linarith) (by linarith) (by rw [norm_neg]; linarith)
      (by rw [norm_neg]; linarith) (by linarith)
  have sub : closedBall (0 : (P × P × P × P) × P) (1 / 40) ⊆ O4 := by
    intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hp
    exact (F4_eq (near p hp.1 hp.2)).1
  have z0 : ∀ ψ : P, ‖ψ‖ ≤ 1 / 40 → F4 (0, ψ) = 0 := by
    intro ψ hψ
    rw [(F4_eq (near (0, ψ) (by rw [norm_zero]; norm_num) hψ)).2]
    have : prod4 (0, ψ) = ex ψ := by
      unfold prod4
      simp only [Prod.fst_zero, Prod.snd_zero, neg_zero,
        ex_zero, one_mul]
    rw [this, lg_ex ψ (by linarith)]
    simp
  -- the derivative in `y` at the origin vanishes: it does so on each of the four axes
  have hD : (fderiv ℝ F4 0).comp (ContinuousLinearMap.inl ℝ (P × P × P × P) P) = 0 := by
    have mem0 : (0 : (P × P × P × P) × P) ∈ O4 := sub (mem_closedBall_self (by norm_num))
    have dF : HasFDerivAt F4 (fderiv ℝ F4 0) 0 := diffAt_of O4_open F4_smooth mem0
    have axis : ∀ (i : P →L[ℝ] (P × P × P × P)),
        (∀ u : P, ‖u‖ < 1 / 40 → F4 (i u, 0) = 0) → ∀ v : P, fderiv ℝ F4 0 (i v, 0) = 0 := by
      intro i hi v
      set j : P →L[ℝ] (P × P × P × P) × P :=
        (ContinuousLinearMap.inl ℝ (P × P × P × P) P).comp i with hj
      have h1 : HasFDerivAt (fun u => F4 (j u)) ((fderiv ℝ F4 0).comp j) 0 := by
        have dF' : HasFDerivAt F4 (fderiv ℝ F4 0) (j 0) := by rw [map_zero]; exact dF
        exact dF'.comp (0 : P) j.hasFDerivAt
      have h2 : HasFDerivAt (fun u => F4 (j u)) (0 : P →L[ℝ] ℍ) 0 := by
        refine (hasFDerivAt_const (0 : ℍ) (0 : P)).congr_of_eventuallyEq ?_
        filter_upwards [ball_mem_nhds (0 : P) (show (0 : ℝ) < 1 / 40 by norm_num)] with u hu
        exact hi u (mem_ball_zero_iff.1 hu)
      have := h1.unique h2
      exact DFunLike.congr_fun this v
    have one : ∀ (a b c d : P), ‖a‖ < 1 / 30 → ‖b‖ < 1 / 30 → ‖c‖ < 1 / 30 → ‖d‖ < 1 / 30 →
        lieSU2.dist1 (prod4 ((a, b, c, d), 0)) < 1 / 4 := by
      intro a b c d ha hb hc hd
      exact near_list _ _ _ _ _ ha.le hb.le (by rw [norm_neg]; exact hc.le)
        (by rw [norm_neg]; exact hd.le) (by rw [norm_zero]; norm_num)
    have e0 : ex (0 : P) = 1 := ex_zero
    have inv : ∀ u : P, ‖u‖ < 1 / 40 → lg (ex (-u : P)) = (-u : P) := by
      intro u hu
      exact lg_ex (-u) (by rw [norm_neg]; linarith)
    have z : ‖(0 : P)‖ < 1 / 30 := by rw [norm_zero]; norm_num
    have A := axis (ContinuousLinearMap.inl ℝ P (P × P × P)) (fun u hu => by
      have h := (F4_eq (one u 0 0 0 (by linarith) z z z)).2
      have : prod4 ((u, 0, 0, 0), 0) = ex u := by
        unfold prod4; simp only [neg_zero, e0, mul_one]
      rw [this, lg_ex u (by linarith)] at h
      exact h.trans (by simp))
    have B := axis ((ContinuousLinearMap.inr ℝ P (P × P × P)).comp
        (ContinuousLinearMap.inl ℝ P (P × P))) (fun u hu => by
      have h := (F4_eq (one 0 u 0 0 z (by linarith) z z)).2
      have : prod4 ((0, u, 0, 0), 0) = ex u := by
        unfold prod4; simp only [neg_zero, e0, mul_one, one_mul]
      rw [this, lg_ex u (by linarith)] at h
      exact h.trans (by simp))
    have C := axis (((ContinuousLinearMap.inr ℝ P (P × P × P)).comp
        (ContinuousLinearMap.inr ℝ P (P × P))).comp (ContinuousLinearMap.inl ℝ P P)) (fun u hu => by
      have h := (F4_eq (one 0 0 u 0 z z (by linarith) z)).2
      have : prod4 ((0, 0, u, 0), 0) = ex (-u : P) := by
        unfold prod4; simp only [neg_zero, e0, mul_one, one_mul]
      rw [this, inv u hu] at h
      exact h.trans (by simp))
    have E := axis (((ContinuousLinearMap.inr ℝ P (P × P × P)).comp
        (ContinuousLinearMap.inr ℝ P (P × P))).comp (ContinuousLinearMap.inr ℝ P P)) (fun u hu => by
      have h := (F4_eq (one 0 0 0 u z z z (by linarith))).2
      have : prod4 ((0, 0, 0, u), 0) = ex (-u : P) := by
        unfold prod4; simp only [neg_zero, e0, mul_one, one_mul]
      rw [this, inv u hu] at h
      exact h.trans (by simp))
    refine ContinuousLinearMap.ext (fun v => ?_)
    obtain ⟨a, b, c, d⟩ := v
    have split : (((a, b, c, d), 0) : (P × P × P × P) × P)
        = ((a, 0, 0, 0), 0) + ((0, b, 0, 0), 0) + ((0, 0, c, 0), 0) + ((0, 0, 0, d), 0) := by
      simp
    show fderiv ℝ F4 0 ((a, b, c, d), 0) = 0
    rw [split, map_add, map_add, map_add]
    have A' : fderiv ℝ F4 0 ((a, 0, 0, 0), 0) = 0 := A a
    have B' : fderiv ℝ F4 0 ((0, b, 0, 0), 0) = 0 := B b
    have C' : fderiv ℝ F4 0 ((0, 0, c, 0), 0) = 0 := C c
    have E' : fderiv ℝ F4 0 ((0, 0, 0, d), 0) = 0 := E d
    rw [A', B', C', E', add_zero, add_zero, add_zero]
  obtain ⟨M, hM, m⟩ := remainder O4_open F4_smooth (R := 1 / 40) (by norm_num) sub z0 hD
  refine ⟨M, hM, fun a b c d ψ ha hb hc hd hψ => ?_⟩
  have hy : ‖((a, b, c, d) : P × P × P × P)‖ ≤ 1 / 40 := by
    simp only [Prod.norm_def, max_le_iff]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h := m (a, b, c, d) ψ hy (by linarith)
  rwa [(F4_eq (near ((a, b, c, d), ψ) hy (show ‖ψ‖ ≤ 1 / 40 by linarith))).2] at h

/-- **3d** for `SU(2)`, one plaquette.  The links of the plaquette are `U₁,…,U₄`
(holonomy `U₁U₂U₃⁻¹U₄⁻¹`), the perturbation is `U_i e^{y_i}`, and the linear term is that of
`curlU`. -/
theorem three_dP : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U1 U2 U3 U4 : S3) (y1 y2 y3 y4 : P),
    lieSU2.dist1 (U1 * U2 * U3⁻¹ * U4⁻¹) < 1 / 4 →
    ‖lg (U1 * U2 * U3⁻¹ * U4⁻¹)‖ ≤ 1 / 100 →
    ‖y1‖ ≤ 1 / 100 → ‖y2‖ ≤ 1 / 100 → ‖y3‖ ≤ 1 / 100 → ‖y4‖ ≤ 1 / 100 →
    ‖lg ((U1 * ex y1) * (U2 * ex y2) * (U3 * ex y3)⁻¹ *
          (U4 * ex y4)⁻¹)
        - lg (U1 * U2 * U3⁻¹ * U4⁻¹)
        - (adP U1 y1 + adP (U1 * U2) y2 - adP (U1 * U2) y3
            - adP (U1 * U2 * U3⁻¹) y4)‖
      ≤ C * (‖lg (U1 * U2 * U3⁻¹ * U4⁻¹)‖ * (‖y1‖ + ‖y2‖ + ‖y3‖ + ‖y4‖)
          + (‖y1‖ + ‖y2‖ + ‖y3‖ + ‖y4‖) ^ 2) := by
  obtain ⟨C, hC, h⟩ := four_factors
  refine ⟨C, hC, fun U1 U2 U3 U4 y1 y2 y3 y4 hH hψ h1 h2 h3 h4 => ?_⟩
  set H := U1 * U2 * U3⁻¹ * U4⁻¹ with hHd
  set ψ : P := lg H with hψd
  set a : P := adP U1 y1 with ha
  set b : P := adP (U1 * U2) y2 with hb
  set c : P := adP (U1 * U2) y3 with hc
  set d : P := adP (U1 * U2 * U3⁻¹) y4 with hd
  have na : ‖a‖ = ‖y1‖ := norm_adP U1 y1
  have nb : ‖b‖ = ‖y2‖ := norm_adP (U1 * U2) y2
  have nc : ‖c‖ = ‖y3‖ := norm_adP (U1 * U2) y3
  have nd : ‖d‖ = ‖y4‖ := norm_adP (U1 * U2 * U3⁻¹) y4
  have key : (U1 * ex y1) * (U2 * ex y2) * (U3 * ex y3)⁻¹ *
      (U4 * ex y4)⁻¹ = prod4 ((a, b, c, d), ψ) := by
    have eH : ex ψ = H := ex_lg H hH
    unfold prod4
    dsimp only
    rw [ex_neg, ex_neg, eH, ha, hb, hc, hd, ex_adP, ex_adP, ex_adP,
      ex_adP, hHd]
    group
  have m := h a b c d ψ (by rw [na]; exact h1) (by rw [nb]; exact h2) (by rw [nc]; exact h3)
    (by rw [nd]; exact h4) hψ
  rw [← key] at m
  refine le_trans m ?_
  set s := ‖y1‖ + ‖y2‖ + ‖y3‖ + ‖y4‖ with hs
  have s0 : 0 ≤ s := by positivity
  have ns : ‖((a, b, c, d) : P × P × P × P)‖ ≤ s := by
    simp only [Prod.norm_def, max_le_iff, na, nb, nc, nd, hs]
    have n1 := norm_nonneg y1
    have n2 := norm_nonneg y2
    have n3 := norm_nonneg y3
    have n4 := norm_nonneg y4
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  calc C * (‖((a, b, c, d) : P × P × P × P)‖ + ‖ψ‖) * ‖((a, b, c, d) : P × P × P × P)‖
      ≤ C * (s + ‖ψ‖) * s := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC) ns (norm_nonneg _) ?_
        exact mul_nonneg hC (add_nonneg s0 (norm_nonneg _))
    _ = C * (‖ψ‖ * s + s ^ 2) := by ring

/-- **3a and 3b** for `SU(2)`, arguments of norm at most `1/100`. -/
theorem three_ab_SU2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ α y : lieSU2.𝔤, ‖α‖ ≤ 1 / 100 → ‖y‖ ≤ 1 / 100 →
    ‖Dg lieSU2 α y‖ ≤ C * ‖α‖ * ‖y‖ ∧ ‖Dg lieSU2 α y + Dg lieSU2 (-α) y‖ ≤ C * ‖α‖ ^ 2 :=
  three_abP

/-- **3c** for `SU(2)` -/
theorem three_c_SU2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ζ z' ζ' : lieSU2.𝔤, ‖z‖ ≤ 1 / 100 → ‖ζ‖ ≤ 1 / 100 →
    ‖z'‖ ≤ 1 / 100 → ‖ζ'‖ ≤ 1 / 100 →
    ‖Eg lieSU2 z ζ‖ ≤ C * ‖z‖ * ‖ζ‖ ∧
    ‖Eg lieSU2 z ζ - Eg lieSU2 z' ζ'‖
      ≤ C * (‖ζ‖ + ‖ζ'‖) * ‖z - z'‖ + C * (‖z‖ + ‖z'‖) * ‖ζ - ζ'‖ :=
  three_cP

/-- **3d** for `SU(2)`, one plaquette.  The links of the plaquette are `U₁,…,U₄`
(holonomy `U₁U₂U₃⁻¹U₄⁻¹`), the perturbation is `U_i e^{y_i}`, and the linear term is that of
`curlU`. -/
theorem three_d_SU2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U1 U2 U3 U4 : S3) (y1 y2 y3 y4 : lieSU2.𝔤),
    lieSU2.dist1 (U1 * U2 * U3⁻¹ * U4⁻¹) < 1 / 4 →
    ‖lieSU2.Log (U1 * U2 * U3⁻¹ * U4⁻¹)‖ ≤ 1 / 100 →
    ‖y1‖ ≤ 1 / 100 → ‖y2‖ ≤ 1 / 100 → ‖y3‖ ≤ 1 / 100 → ‖y4‖ ≤ 1 / 100 →
    ‖lieSU2.Log ((U1 * lieSU2.expo y1) * (U2 * lieSU2.expo y2) * (U3 * lieSU2.expo y3)⁻¹ *
          (U4 * lieSU2.expo y4)⁻¹)
        - lieSU2.Log (U1 * U2 * U3⁻¹ * U4⁻¹)
        - (lieSU2.Ad U1 y1 + lieSU2.Ad (U1 * U2) y2 - lieSU2.Ad (U1 * U2) y3
            - lieSU2.Ad (U1 * U2 * U3⁻¹) y4)‖
      ≤ C * (‖lieSU2.Log (U1 * U2 * U3⁻¹ * U4⁻¹)‖ * (‖y1‖ + ‖y2‖ + ‖y3‖ + ‖y4‖)
          + (‖y1‖ + ‖y2‖ + ‖y3‖ + ‖y4‖) ^ 2) :=
  three_dP

/-! ### `U(1)`: the chart is linear -/

theorem u1_Log_expo (t : ℝ) (ht : |t| < Real.pi) :
    Complex.arg ((Circle.exp t : Circle) : ℂ) = t := by
  have h := abs_lt.1 ht
  rw [Circle.arg_exp h.1 h.2.le]

/-- **3a–3c for `U(1)`**: `𝖣 = 𝖤 = 0`. -/
theorem three_abc_U1 (α y : lieU1.𝔤) (hα : ‖α‖ ≤ 1 / 100) (hy : ‖y‖ ≤ 1 / 100) :
    Dg lieU1 α y = 0 ∧ Eg lieU1 α y = 0 := by
  change ℝ at α y
  change ‖(α : ℝ)‖ ≤ 1 / 100 at hα
  change ‖(y : ℝ)‖ ≤ 1 / 100 at hy
  rw [Real.norm_eq_abs] at hα hy
  have pi3 := Real.pi_gt_three
  have s : |α + y| < Real.pi := lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  constructor
  · show Complex.arg ((Circle.exp α * Circle.exp y : Circle) : ℂ) - α - y = (0 : ℝ)
    rw [← Circle.exp_add, u1_Log_expo _ s]; ring
  · show Complex.arg ((Circle.exp (-α) * Circle.exp (α + y) : Circle) : ℂ) - y = (0 : ℝ)
    rw [← Circle.exp_add, neg_add_cancel_left, u1_Log_expo _ (by linarith)]; ring

/-- **3d for `U(1)`**: no error term. -/
theorem three_d_U1 (U1 U2 U3 U4 : Circle) (y1 y2 y3 y4 : ℝ)
    (hψ : |Complex.arg ((U1 * U2 * U3⁻¹ * U4⁻¹ : Circle) : ℂ)| ≤ 1 / 100)
    (h1 : |y1| ≤ 1 / 100) (h2 : |y2| ≤ 1 / 100) (h3 : |y3| ≤ 1 / 100) (h4 : |y4| ≤ 1 / 100) :
    Complex.arg (((U1 * Circle.exp y1) * (U2 * Circle.exp y2) * (U3 * Circle.exp y3)⁻¹ *
        (U4 * Circle.exp y4)⁻¹ : Circle) : ℂ)
      = Complex.arg ((U1 * U2 * U3⁻¹ * U4⁻¹ : Circle) : ℂ) + (y1 + y2 - y3 - y4) := by
  set H := U1 * U2 * U3⁻¹ * U4⁻¹ with hH
  set ψ := Complex.arg (H : ℂ) with hψd
  have pi3 := Real.pi_gt_three
  have e : (U1 * Circle.exp y1) * (U2 * Circle.exp y2) * (U3 * Circle.exp y3)⁻¹ *
      (U4 * Circle.exp y4)⁻¹ = Circle.exp (ψ + (y1 + y2 - y3 - y4)) := by
    rw [Circle.exp_add, hψd, Circle.exp_arg, hH, sub_eq_add_neg, sub_eq_add_neg, Circle.exp_add,
      Circle.exp_add, Circle.exp_add, Circle.exp_neg, Circle.exp_neg]
    simp only [mul_inv]
    ac_rfl
  rw [e]
  have a1 := abs_le.1 hψ
  have a2 := abs_le.1 h1
  have a3 := abs_le.1 h2
  have a4 := abs_le.1 h3
  have a5 := abs_le.1 h4
  refine u1_Log_expo _ (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2,
    a4.1, a4.2, a5.1, a5.2]

end UVLean.Eb
