/- Session C, job C1 (part 2): the Gaussian form of the circle kernel: logarithmic derivative
   bounds and the value at `0`.  No `sorry`. -/
import LongTable.Gauss
import LongTable.Rp1
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven

open Set

namespace UVLean.Rp

open UVLean.Gauss

noncomputable def wk (t x : ℝ) (k : ℤ) : ℝ := Real.exp (-(x + 2 * Real.pi * k) ^ 2 / (2 * t))

theorem wk_pos (t x : ℝ) (k : ℤ) : 0 < wk t x k := Real.exp_pos _

noncomputable def beta (k : ℤ) : ℝ := Real.pi * (2 * |(k : ℝ)| + 1) * Real.exp (1 - |(k : ℝ)|)

theorem beta_nonneg (k : ℤ) : 0 ≤ beta k := by unfold beta; positivity

theorem summable_beta : Summable beta := by
  have h1 : Summable fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ)) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul 1 (r := 1) one_pos
  have h0 : Summable fun n : ℕ => Real.exp (-(n : ℝ)) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul 0 (r := 1) one_pos
  have h : Summable fun n : ℕ => Real.pi * (2 * (n : ℝ) + 1) * Real.exp (1 - (n : ℝ)) := by
    refine (((h1.mul_left 2).add h0).mul_left (Real.pi * Real.exp 1)).congr fun n => ?_
    rw [sub_eq_add_neg, Real.exp_add]; ring
  refine Summable.of_nat_of_neg (h.congr fun n => ?_) (h.congr fun n => ?_)
  · unfold beta; simp
  · unfold beta; simp

noncomputable def Bc : ℝ := ∑' k : ℤ, beta k

theorem Bc_nonneg : 0 ≤ Bc := tsum_nonneg beta_nonneg

theorem abs_int_sq (k : ℤ) : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
  have h : |k| ≤ k ^ 2 := by
    rcases eq_or_ne k 0 with h | h
    · simp [h]
    have h1 : 1 ≤ |k| := Int.one_le_abs h
    rw [← sq_abs]; nlinarith
  exact_mod_cast h

/-- `w_k ≤ e^{1-|k|} w_0` on `[0, π]`. -/
theorem wk_le {t x : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hx : x ∈ Icc 0 Real.pi) (k : ℤ) :
    wk t x k ≤ Real.exp (1 - |(k : ℝ)|) * wk t x 0 := by
  unfold wk
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hpi := Real.pi_gt_three
  have hk2 := abs_int_sq k
  have hsq : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs _
  have hm : 1 - |(k : ℝ)| ≥ -((k : ℝ) ^ 2 - |(k : ℝ)|) := by
    nlinarith [sq_nonneg (|(k : ℝ)| - 1)]
  have hgap : 2 * t * ((k : ℝ) ^ 2 - |(k : ℝ)|) ≤
      (x + 2 * Real.pi * k) ^ 2 - (x + 2 * Real.pi * ((0 : ℤ) : ℝ)) ^ 2 := by
    have e : (x + 2 * Real.pi * k) ^ 2 - (x + 2 * Real.pi * ((0 : ℤ) : ℝ)) ^ 2
        = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 + 4 * Real.pi * (k * x) := by push_cast; ring
    have hkx : -(Real.pi * |(k : ℝ)|) ≤ k * x := by
      have h1 : |(k : ℝ) * x| ≤ |(k : ℝ)| * Real.pi := by
        rw [abs_mul, abs_of_nonneg hx.1]
        exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
      have := (abs_le.1 h1).1
      linarith
    have h2 : 4 * Real.pi ^ 2 * ((k : ℝ) ^ 2 - |(k : ℝ)|) ≤
        4 * Real.pi ^ 2 * (k : ℝ) ^ 2 + 4 * Real.pi * (k * x) := by
      have := mul_le_mul_of_nonneg_left hkx (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
      nlinarith
    rw [e]
    refine le_trans ?_ h2
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    nlinarith
  have h3 : (k : ℝ) ^ 2 - |(k : ℝ)| ≤
      ((x + 2 * Real.pi * k) ^ 2 - (x + 2 * Real.pi * ((0 : ℤ) : ℝ)) ^ 2) / (2 * t) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have e2 : ((x + 2 * Real.pi * k) ^ 2 - (x + 2 * Real.pi * ((0 : ℤ) : ℝ)) ^ 2) / (2 * t)
      = -(x + 2 * Real.pi * ((0 : ℤ) : ℝ)) ^ 2 / (2 * t) - -(x + 2 * Real.pi * k) ^ 2 / (2 * t) := by
    ring
  rw [e2] at h3
  linarith

theorem summable_wk {t : ℝ} (ht : 0 < t) (x : ℝ) : Summable (wk t x) := summable_gauss t x ht

theorem gaussSum_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < gaussSum t x :=
  (summable_wk ht x).tsum_pos (fun k => (wk_pos t x k).le) 0 (wk_pos t x 0)

theorem wk_zero_le {t : ℝ} (ht : 0 < t) (x : ℝ) : wk t x 0 ≤ gaussSum t x :=
  (summable_wk ht x).le_tsum 0 (fun k _ => (wk_pos t x k).le)

/-- Termwise derivative. -/
noncomputable def wk' (t x : ℝ) (k : ℤ) : ℝ := -((x + 2 * Real.pi * k) / t) * wk t x k

theorem hasDerivAt_wk {t : ℝ} (ht : 0 < t) (k : ℤ) (x : ℝ) :
    HasDerivAt (fun y => wk t y k) (wk' t x k) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y + 2 * Real.pi * k) ^ 2 / (2 * t))
      (-(2 * (x + 2 * Real.pi * k)) / (2 * t)) x := by
    have := (((hasDerivAt_id x).add_const (2 * Real.pi * k)).pow 2).neg.div_const (2 * t)
    refine this.congr_deriv ?_
    simp
  refine h1.exp.congr_deriv ?_
  unfold wk' wk
  field_simp

theorem abs_wk'_le {t x : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hx : x ∈ Icc 0 Real.pi) (k : ℤ) :
    |wk' t x k| ≤ beta k / t * wk t x 0 := by
  have h1 : |x + 2 * Real.pi * k| ≤ Real.pi * (2 * |(k : ℝ)| + 1) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hx.1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have := hx.2
    nlinarith
  unfold wk' beta
  rw [abs_mul, abs_neg, abs_div, abs_of_pos ht, abs_of_pos (wk_pos t x k)]
  have h2 := wk_le ht ht4 hx k
  have h3 := mul_le_mul h1 h2 (wk_pos t x k).le (by positivity)
  calc |x + 2 * Real.pi * k| / t * wk t x k = |x + 2 * Real.pi * k| * wk t x k / t := by ring
    _ ≤ Real.pi * (2 * |(k : ℝ)| + 1) * (Real.exp (1 - |(k : ℝ)|) * wk t x 0) / t := by gcongr
    _ = _ := by ring

theorem summable_wk' {t x : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hx : x ∈ Icc 0 Real.pi) :
    Summable (wk' t x) :=
  Summable.of_norm_bounded ((summable_beta.div_const t).mul_right _)
    (fun k => by rw [Real.norm_eq_abs]; exact abs_wk'_le ht ht4 hx k)

theorem hasDerivAt_gaussSum {t x : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hx : x ∈ Ioo 0 Real.pi) :
    HasDerivAt (gaussSum t) (∑' k, wk' t x k) x := by
  refine hasDerivAt_tsum_of_isPreconnected (summable_beta.div_const t) isOpen_Ioo
    isPreconnected_Ioo (g := fun k y => wk t y k) (g' := fun k y => wk' t y k)
    (fun k y _ => hasDerivAt_wk ht k y) (fun k y hy => ?_) hx (summable_wk ht x) hx
  rw [Real.norm_eq_abs]
  refine (abs_wk'_le ht ht4 (Ioo_subset_Icc_self hy) k).trans ?_
  have h1 : wk t y 0 ≤ 1 := by
    unfold wk
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.2 (by positivity)
  exact mul_le_of_le_one_right (div_nonneg (beta_nonneg k) ht.le) h1

theorem cont_gaussSum {t : ℝ} (ht : 0 < t) : Continuous (gaussSum t) := by
  have e : gaussSum t = fun x => (Real.sqrt (2 * Real.pi / t))⁻¹ * thetaSide t x := by
    funext x
    rw [poisson t x ht, inv_mul_cancel_left₀]
    have := Real.pi_pos
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  rw [e]
  refine continuous_const.mul ?_
  unfold thetaSide
  have hs : Summable fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2 / 2) := by
    have h := (HurwitzZeta.hasSum_int_evenKernel 0 (t := t / (2 * Real.pi))
      (by have := Real.pi_pos; positivity)).summable
    refine h.congr fun m => ?_
    congr 1
    have := Real.pi_ne_zero
    field_simp
    ring
  refine continuous_tsum (fun n => by fun_prop) hs fun n x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- (d) on the circle. -/
theorem log_gauss_lip {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) {x y : ℝ}
    (hx : x ∈ Icc 0 Real.pi) (hy : y ∈ Icc 0 Real.pi) :
    |Real.log (gaussSum t x) - Real.log (gaussSum t y)| ≤ Bc / t * |x - y| := by
  refine lip_Icc (f' := fun z => (∑' k, wk' t z k) / gaussSum t z)
    ((cont_gaussSum ht).continuousOn.log fun z _ => (gaussSum_pos ht z).ne')
    (fun z hz => (hasDerivAt_gaussSum ht ht4 hz).log (gaussSum_pos ht z).ne') (fun z hz => ?_) hx hy
  have hz' := Ioo_subset_Icc_self hz
  rw [abs_div, abs_of_pos (gaussSum_pos ht z), div_le_iff₀ (gaussSum_pos ht z)]
  have h1 : ‖∑' k, wk' t z k‖ ≤ Bc / t * wk t z 0 := by
    have hb : HasSum (fun k => beta k / t * wk t z 0) (Bc / t * wk t z 0) :=
      (summable_beta.hasSum.div_const t).mul_right _
    exact tsum_of_norm_bounded hb (fun k => abs_wk'_le ht ht4 hz' k)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (wk_zero_le ht z) (div_nonneg Bc_nonneg ht.le))

/-- The terms `k ≠ 0` are `O(t)` on `[0, 1]`. -/
theorem abs_tail_le {t x : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hx : x ∈ Icc (0 : ℝ) 1) (k : ℤ) :
    |2 * Real.pi * k * wk t x k| ≤ t * beta k * wk t x 0 := by
  rcases eq_or_ne k 0 with hk | hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, abs_zero]
    have := wk_pos t x 0; have := beta_nonneg 0; positivity
  have hpi := Real.pi_gt_three
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hk2 := abs_int_sq k
  have hw : wk t x k ≤ Real.exp (-(5 / t)) * Real.exp (-|(k : ℝ)|) * wk t x 0 := by
    unfold wk
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hgap : 20 * (k : ℝ) ^ 2 ≤
        (x + 2 * Real.pi * k) ^ 2 - (x + 2 * Real.pi * ((0 : ℤ) : ℝ)) ^ 2 := by
      have e : (x + 2 * Real.pi * k) ^ 2 - (x + 2 * Real.pi * ((0 : ℤ) : ℝ)) ^ 2
          = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 + 4 * Real.pi * (k * x) := by push_cast; ring
      have hkx : -((k : ℝ) ^ 2) ≤ k * x := by
        have h1 : |(k : ℝ) * x| ≤ |(k : ℝ)| := by
          rw [abs_mul, abs_of_nonneg hx.1]
          exact mul_le_of_le_one_right (abs_nonneg _) hx.2
        have := (abs_le.1 h1).1
        linarith
      rw [e]
      have h2 := mul_le_mul_of_nonneg_left hkx (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
      have h3 : 20 ≤ 4 * Real.pi ^ 2 - 4 * Real.pi := by nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (k : ℝ))
      nlinarith
    have h5 : 10 * (k : ℝ) ^ 2 / t ≤
        ((x + 2 * Real.pi * k) ^ 2 - (x + 2 * Real.pi * ((0 : ℤ) : ℝ)) ^ 2) / (2 * t) := by
      rw [div_le_div_iff₀ ht (by positivity)]
      nlinarith
    have h6 : 5 / t + |(k : ℝ)| ≤ 10 * (k : ℝ) ^ 2 / t := by
      rw [le_div_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
      have : |(k : ℝ)| * t ≤ |(k : ℝ)| * (1 / 4) := mul_le_mul_of_nonneg_left ht4 (abs_nonneg _)
      nlinarith
    have e2 : ((x + 2 * Real.pi * k) ^ 2 - (x + 2 * Real.pi * ((0 : ℤ) : ℝ)) ^ 2) / (2 * t)
        = -(x + 2 * Real.pi * ((0 : ℤ) : ℝ)) ^ 2 / (2 * t)
          - -(x + 2 * Real.pi * k) ^ 2 / (2 * t) := by ring
    rw [e2] at h5
    linarith
  have he : Real.exp (-(5 / t)) ≤ t := by
    rw [Real.exp_neg]
    refine inv_le_of_inv_le₀ ht ?_
    have h1 := Real.add_one_le_exp (5 / t)
    have h2 : t⁻¹ ≤ 5 / t := by rw [inv_eq_one_div]; gcongr; norm_num
    linarith
  have hb : 2 * Real.pi * |(k : ℝ)| * Real.exp (-|(k : ℝ)|) ≤ beta k := by
    unfold beta
    refine mul_le_mul (by nlinarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      (by positivity)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
    abs_of_pos (wk_pos t x k)]
  calc 2 * Real.pi * |(k : ℝ)| * wk t x k
      ≤ 2 * Real.pi * |(k : ℝ)| * (t * Real.exp (-|(k : ℝ)|) * wk t x 0) := by
        refine mul_le_mul_of_nonneg_left (hw.trans ?_) (by positivity)
        have := wk_pos t x 0
        gcongr
    _ = t * (2 * Real.pi * |(k : ℝ)| * Real.exp (-|(k : ℝ)|)) * wk t x 0 := by ring
    _ ≤ t * beta k * wk t x 0 := by
        have := wk_pos t x 0
        gcongr

/-- (c) on the circle. -/
theorem log_gauss_near {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |(Real.log (gaussSum t x) + x ^ 2 / (2 * t)) - (Real.log (gaussSum t y) + y ^ 2 / (2 * t))|
      ≤ Bc * |x - y| := by
  have hsq : ∀ z : ℝ, HasDerivAt (fun z : ℝ => z ^ 2 / (2 * t)) (z / t) z := by
    intro z
    refine ((hasDerivAt_pow 2 z).div_const (2 * t)).congr_deriv ?_
    push_cast; rw [pow_one]; field_simp
  have hpi := Real.pi_gt_three
  have hsub : ∀ z ∈ Ioo (0 : ℝ) 1, z ∈ Ioo 0 Real.pi := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  refine lip_Icc (f := fun z => Real.log (gaussSum t z) + z ^ 2 / (2 * t))
    (f' := fun z => (∑' k, wk' t z k) / gaussSum t z + z / t)
    (((cont_gaussSum ht).continuousOn.log fun z _ => (gaussSum_pos ht z).ne').add
      (by fun_prop))
    (fun z hz => ((hasDerivAt_gaussSum ht ht4 (hsub z hz)).log (gaussSum_pos ht z).ne').add (hsq z))
    (fun z hz => ?_) hx hy
  have hz' : z ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hz
  have hzp : z ∈ Icc 0 Real.pi := Ioo_subset_Icc_self (hsub z hz)
  have hG := gaussSum_pos ht z
  have hsum : HasSum (fun k : ℤ => wk' t z k + z / t * wk t z k)
      ((∑' k, wk' t z k) + z / t * gaussSum t z) :=
    (summable_wk' ht ht4 hzp).hasSum.add ((summable_wk ht z).hasSum.mul_left _)
  have hterm : ∀ k : ℤ, ‖wk' t z k + z / t * wk t z k‖ ≤ beta k * wk t z 0 := by
    intro k
    have e : wk' t z k + z / t * wk t z k = -(2 * Real.pi * k * wk t z k) / t := by
      unfold wk'; field_simp; ring
    rw [e, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos ht, div_le_iff₀ ht]
    refine (abs_tail_le ht ht4 hz' k).trans (le_of_eq (by ring))
  have h1 : ‖(∑' k, wk' t z k) + z / t * gaussSum t z‖ ≤ Bc * wk t z 0 := by
    rw [← hsum.tsum_eq]
    exact tsum_of_norm_bounded (summable_beta.hasSum.mul_right _) hterm
  rw [Real.norm_eq_abs] at h1
  have e : (∑' k, wk' t z k) / gaussSum t z + z / t
      = ((∑' k, wk' t z k) + z / t * gaussSum t z) / gaussSum t z := by
    field_simp
  rw [e, abs_div, abs_of_pos hG, div_le_iff₀ hG]
  exact h1.trans (mul_le_mul_of_nonneg_left (wk_zero_le ht z) Bc_nonneg)

theorem one_le_gaussSum_zero {t : ℝ} (ht : 0 < t) : 1 ≤ gaussSum t 0 := by
  have := wk_zero_le ht 0
  simpa [wk] using this

theorem gaussSum_zero_le {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) : gaussSum t 0 ≤ Bc := by
  have h0 : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hw0 : wk t 0 0 = 1 := by simp [wk]
  refine Summable.tsum_le_tsum (f := wk t 0) (fun k => ?_) (summable_wk ht 0) summable_beta
  have h := wk_le ht ht4 h0 k
  rw [hw0, mul_one] at h
  refine h.trans ?_
  unfold beta
  refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
  have := Real.pi_gt_three
  nlinarith [abs_nonneg (k : ℝ)]

theorem Bc_pos : 0 < Bc :=
  lt_of_lt_of_le one_pos ((one_le_gaussSum_zero (t := 1 / 8) (by norm_num)).trans
    (gaussSum_zero_le (by norm_num) (by norm_num)))

end UVLean.Rp
