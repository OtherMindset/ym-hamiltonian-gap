import LongTable.Gauss
import LongTable.SliceFinal
import LongTable.Zpos
import LongTable.FreeBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Chebyshev

/-! # Lemma SL — abstract machinery and the conditional theorem.  STATUS: no `sorry`.

Abstract steps of the proof, and the theorem conditional on the doubling bound `hdouble`,
which is proved in DoublingC. -/

open MeasureTheory

namespace UVLean.SL

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Jensen, in the form needed: `∫ w X / ∫ w ≤ log (∫ w e^X / ∫ w)`. -/
theorem jensen_log {w X : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw : Integrable w μ) (hZ : 0 < ∫ a, w a ∂μ)
    (hX : Integrable (fun a => w a * X a) μ) (hE : Integrable (fun a => w a * Real.exp (X a)) μ) :
    (∫ a, w a * X a ∂μ) / ∫ a, w a ∂μ ≤ Real.log ((∫ a, w a * Real.exp (X a) ∂μ) / ∫ a, w a ∂μ) := by
  set Z := ∫ a, w a ∂μ with hZdef
  set m := (∫ a, w a * X a ∂μ) / Z with hm
  have h1 : ∀ a, w a * (Real.exp m * (1 + X a - m)) ≤ w a * Real.exp (X a) := by
    intro a
    refine mul_le_mul_of_nonneg_left ?_ (hw0 a)
    have := Real.add_one_le_exp (X a - m)
    rw [Real.exp_sub] at this
    have hm0 := Real.exp_pos m
    rw [le_div_iff₀ hm0] at this
    nlinarith [this]
  have hint : Integrable (fun a => w a * (Real.exp m * (1 + X a - m))) μ := by
    have : (fun a => w a * (Real.exp m * (1 + X a - m))) =
        fun a => Real.exp m * ((1 - m) * w a + w a * X a) := by ext a; ring
    rw [this]
    exact (((hw.const_mul (1 - m)).add hX)).const_mul _
  have h2 := integral_mono hint hE h1
  have h3 : ∫ a, w a * (Real.exp m * (1 + X a - m)) ∂μ = Real.exp m * Z := by
    have : (fun a => w a * (Real.exp m * (1 + X a - m))) =
        fun a => Real.exp m * ((1 - m) * w a + w a * X a) := by ext a; ring
    rw [this, integral_const_mul, integral_add (hw.const_mul _) hX, integral_const_mul]
    have : (∫ a, w a * X a ∂μ) = m * Z := by rw [hm]; field_simp
    rw [this]; ring
  rw [h3] at h2
  have h4 : Real.exp m ≤ (∫ a, w a * Real.exp (X a) ∂μ) / Z := by
    rw [le_div_iff₀ hZ]; linarith
  calc m = Real.log (Real.exp m) := (Real.log_exp m).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos m) h4

/-- Step (ii) of the proof: two weights `ρ_B = ρ_A e^{X}` with `|X| ≤ DD`. -/
theorem log_diff_le {ρA ρB X DD : α → ℝ} (hA0 : ∀ a, 0 ≤ ρA a) (hB0 : ∀ a, 0 ≤ ρB a)
    (hAB : ∀ a, ρB a = ρA a * Real.exp (X a)) (hX : ∀ a, |X a| ≤ DD a)
    (hAi : Integrable ρA μ) (hBi : Integrable ρB μ)
    (hAD : Integrable (fun a => ρA a * DD a) μ) (hBD : Integrable (fun a => ρB a * DD a) μ)
    (hXm : AEStronglyMeasurable X μ)
    (hZA : 0 < ∫ a, ρA a ∂μ) (hZB : 0 < ∫ a, ρB a ∂μ) :
    |Real.log (∫ a, ρB a ∂μ) - Real.log (∫ a, ρA a ∂μ)| ≤
      max ((∫ a, ρA a * DD a ∂μ) / ∫ a, ρA a ∂μ) ((∫ a, ρB a * DD a ∂μ) / ∫ a, ρB a ∂μ) := by
  set ZA := ∫ a, ρA a ∂μ
  set ZB := ∫ a, ρB a ∂μ
  have hAB' : ∀ a, ρA a = ρB a * Real.exp (-X a) := by
    intro a; rw [hAB a, mul_assoc, ← Real.exp_add]; simp
  have hXA : Integrable (fun a => ρA a * X a) μ := by
    refine hAD.mono' (hAi.aestronglyMeasurable.mul hXm) (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA0 a)]
    exact mul_le_mul_of_nonneg_left (hX a) (hA0 a)
  have hXB : Integrable (fun a => ρB a * (-X a)) μ := by
    have : Integrable (fun a => ρB a * X a) μ := by
      refine hBD.mono' (hBi.aestronglyMeasurable.mul hXm) (Filter.Eventually.of_forall fun a => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB0 a)]
      exact mul_le_mul_of_nonneg_left (hX a) (hB0 a)
    simpa [mul_neg] using this.neg
  -- lower bound: log ZB − log ZA ≥ −⟨DD⟩_A
  have j1 := jensen_log (μ := μ) (w := ρA) (X := X) hA0 hAi hZA hXA
    (by simpa [← hAB] using hBi)
  have e1 : ∫ a, ρA a * Real.exp (X a) ∂μ = ZB := by simp_rw [← hAB]; rfl
  rw [e1, Real.log_div hZB.ne' hZA.ne'] at j1
  have l1 : -((∫ a, ρA a * DD a ∂μ) / ZA) ≤ (∫ a, ρA a * X a ∂μ) / ZA := by
    rw [← neg_div]
    refine div_le_div_of_nonneg_right ?_ hZA.le
    rw [← integral_neg]
    refine integral_mono hAD.neg hXA fun a => ?_
    have := (abs_le.1 (hX a)).1
    nlinarith [hA0 a]
  -- upper bound: log ZA − log ZB ≥ −⟨DD⟩_B
  have j2 := jensen_log (μ := μ) (w := ρB) (X := fun a => -X a) hB0 hBi hZB hXB
    (by simpa [← hAB'] using hAi)
  have e2 : ∫ a, ρB a * Real.exp (-X a) ∂μ = ZA := by simp_rw [← hAB']; rfl
  rw [e2, Real.log_div hZA.ne' hZB.ne'] at j2
  have l2 : -((∫ a, ρB a * DD a ∂μ) / ZB) ≤ (∫ a, ρB a * (-X a) ∂μ) / ZB := by
    rw [← neg_div]
    refine div_le_div_of_nonneg_right ?_ hZB.le
    rw [← integral_neg]
    refine integral_mono hBD.neg hXB fun a => ?_
    have := (abs_le.1 (hX a)).2
    nlinarith [hB0 a]
  rw [abs_le]
  constructor
  · have := le_max_left ((∫ a, ρA a * DD a ∂μ) / ZA) ((∫ a, ρB a * DD a ∂μ) / ZB)
    linarith
  · have := le_max_right ((∫ a, ρA a * DD a ∂μ) / ZA) ((∫ a, ρB a * DD a ∂μ) / ZB)
    linarith


/-- Telescoping along `m, 2m, 4m, …`: the partial bound. -/
theorem telescope_partial (a : ℕ → ℝ) (m : ℕ) (c : ℕ → ℝ) (hc : Summable c)
    (hd : ∀ j, |a (2 ^ j * m) - a (2 ^ (j + 1) * m)| ≤ c j) :
    ∀ J, |a m - a (2 ^ J * m)| ≤ ∑' j, c j := by
  have hc0 : ∀ j, 0 ≤ c j := fun j => (abs_nonneg _).trans (hd j)
  have h1 : ∀ J, |a m - a (2 ^ J * m)| ≤ ∑ j ∈ Finset.range J, c j := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ]
      have := hd J
      calc |a m - a (2 ^ (J + 1) * m)| = |(a m - a (2 ^ J * m)) + (a (2 ^ J * m) - a (2 ^ (J + 1) * m))| := by ring_nf
        _ ≤ |a m - a (2 ^ J * m)| + |a (2 ^ J * m) - a (2 ^ (J + 1) * m)| := abs_add_le _ _
        _ ≤ _ := by linarith
  exact fun J => (h1 J).trans (hc.sum_le_tsum _ fun j _ => hc0 j)

theorem sqrt_two_pow (j : ℕ) : Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- From the doubling bound: all the partial bounds `|a m − a(2^J m)| ≤ 4B(m)`. -/
theorem partial_bound (a : ℕ → ℝ) (K μ : ℝ) (hK : 0 ≤ K) (hμ : 0 ≤ μ) (m : ℕ) (hm : 1 ≤ m)
    (hd : ∀ j : ℕ, |a (2 ^ j * m) - a (2 * (2 ^ j * m))| ≤
      K * Real.sqrt (1 + μ / ((2 ^ j * m : ℕ) : ℝ)) / Real.sqrt ((2 ^ j * m : ℕ) : ℝ)) :
    ∀ J : ℕ, |a m - a (2 ^ J * m)| ≤ 4 * K * Real.sqrt (1 + μ / (m : ℝ)) / Real.sqrt (m : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hs2 : 4 / 3 ≤ Real.sqrt 2 := by
    apply Real.le_sqrt_of_sq_le; norm_num
  have hs0 : 0 < Real.sqrt 2 := by linarith
  set r : ℝ := (Real.sqrt 2)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hs0
  have hr1 : r ≤ 3 / 4 := by
    rw [hr, inv_le_comm₀ hs0 (by norm_num)]; linarith
  set B : ℝ := K * Real.sqrt (1 + μ / (m : ℝ)) / Real.sqrt (m : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hcj : ∀ j : ℕ, K * Real.sqrt (1 + μ / ((2 ^ j * m : ℕ) : ℝ)) / Real.sqrt ((2 ^ j * m : ℕ) : ℝ) ≤ B * r ^ j := by
    intro j
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hcast : ((2 ^ j * m : ℕ) : ℝ) = 2 ^ j * (m : ℝ) := by push_cast; ring
    rw [hcast]
    have hA : Real.sqrt (1 + μ / (2 ^ j * (m : ℝ))) ≤ Real.sqrt (1 + μ / (m : ℝ)) := by
      apply Real.sqrt_le_sqrt
      have : μ / (2 ^ j * (m : ℝ)) ≤ μ / (m : ℝ) :=
        div_le_div_of_nonneg_left hμ hmR (by nlinarith)
      linarith
    have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hmR
    have hS : Real.sqrt (2 ^ j * (m : ℝ)) = Real.sqrt (m : ℝ) / r ^ j := by
      rw [Real.sqrt_mul (by positivity), sqrt_two_pow, hr, inv_pow]
      field_simp
    have hp : 0 < r ^ j := pow_pos hr0 j
    rw [hS, hB]
    have : K * Real.sqrt (1 + μ / (2 ^ j * (m : ℝ))) * r ^ j ≤ K * Real.sqrt (1 + μ / (m : ℝ)) * r ^ j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hK) hp.le
    calc K * Real.sqrt (1 + μ / (2 ^ j * (m : ℝ))) / (Real.sqrt (m : ℝ) / r ^ j)
        = K * Real.sqrt (1 + μ / (2 ^ j * (m : ℝ))) * r ^ j / Real.sqrt (m : ℝ) := by field_simp
      _ ≤ K * Real.sqrt (1 + μ / (m : ℝ)) * r ^ j / Real.sqrt (m : ℝ) :=
          div_le_div_of_nonneg_right this hsm.le
      _ = _ := by ring
  have hr1' : r < 1 := by linarith
  have hsum : Summable fun j : ℕ => B * r ^ j := (summable_geometric_of_lt_one hr0.le hr1').mul_left B
  have h1 := telescope_partial a m (fun j => B * r ^ j) hsum fun j => by
    have e : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by ring
    rw [e]
    exact (hd j).trans (hcj j)
  intro J
  refine (h1 J).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1']
  have : (1 - r)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc B * (1 - r)⁻¹ ≤ B * 4 := mul_le_mul_of_nonneg_left this hB0
    _ = 4 * K * Real.sqrt (1 + μ / (m : ℝ)) / Real.sqrt (m : ℝ) := by rw [hB]; ring


theorem sl_of_doubling (a : ℕ → ℝ) (ℓ K μ : ℝ) (hK : 0 ≤ K) (hμ : 0 ≤ μ) (m : ℕ) (hm : 1 ≤ m)
    (hlim : Filter.Tendsto (fun j : ℕ => a (2 ^ j * m)) Filter.atTop (nhds ℓ))
    (hd : ∀ j : ℕ, |a (2 ^ j * m) - a (2 * (2 ^ j * m))| ≤
      K * Real.sqrt (1 + μ / ((2 ^ j * m : ℕ) : ℝ)) / Real.sqrt ((2 ^ j * m : ℕ) : ℝ)) :
    |a m - ℓ| ≤ 4 * K * Real.sqrt (1 + μ / (m : ℝ)) / Real.sqrt (m : ℝ) := by
  have h3 : Filter.Tendsto (fun J : ℕ => |a m - a (2 ^ J * m)|) Filter.atTop (nhds |a m - ℓ|) :=
    (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hlim)
  exact le_of_tendsto' h3 (partial_bound a K μ hK hμ m hm hd)


/-- **Lemma SL from the doubling bound** (all abstract): if `Z_m > 0`, `Z_m → Z`, and
`|log Z_m − log Z_{2m}| ≤ K √(1+μ/m)/√m` for `m ≥ 2`, then `Z > 0` and
`|log Z_m − log Z| ≤ 4K √(1+μ/m)/√m`. -/
theorem SL_of_doubling_Z (Z : ℕ → ℝ) (m0 : ℕ) (hm0 : 2 ≤ m0) (Zl K μ : ℝ) (hK : 0 ≤ K) (hμ : 0 ≤ μ)
    (hZ : ∀ m, m0 ≤ m → 0 < Z m)
    (hlim : Filter.Tendsto (fun n : ℕ => Z (n + 2)) Filter.atTop (nhds Zl))
    (hd : ∀ m, m0 ≤ m → |Real.log (Z m) - Real.log (Z (2 * m))| ≤
      K * Real.sqrt (1 + μ / (m : ℝ)) / Real.sqrt (m : ℝ)) :
    ∀ m, m0 ≤ m → 0 < Zl ∧ |Real.log (Z m) - Real.log Zl| ≤
      4 * K * Real.sqrt (1 + μ / (m : ℝ)) / Real.sqrt (m : ℝ) := by
  intro m hm
  set a : ℕ → ℝ := fun n => Real.log (Z n) with ha
  have hd' : ∀ j : ℕ, |a (2 ^ j * m) - a (2 * (2 ^ j * m))| ≤
      K * Real.sqrt (1 + μ / ((2 ^ j * m : ℕ) : ℝ)) / Real.sqrt ((2 ^ j * m : ℕ) : ℝ) := by
    intro j
    have : m0 ≤ 2 ^ j * m := by
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      nlinarith
    exact hd _ this
  have hp := partial_bound a K μ hK hμ m (by omega) hd'
  set B := 4 * K * Real.sqrt (1 + μ / (m : ℝ)) / Real.sqrt (m : ℝ) with hB
  have hZJ : ∀ J : ℕ, 0 < Z (2 ^ J * m) := fun J => hZ _ (by
    have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    nlinarith)
  -- tendsto along 2^J m
  have hg : Filter.Tendsto (fun J : ℕ => 2 ^ J * m - 2) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun J => ?_) Filter.tendsto_id
    have h1 : J < 2 ^ J := Nat.lt_two_pow_self
    simp only [id]
    nlinarith [Nat.sub_add_cancel (show 2 ≤ 2 ^ J * m by nlinarith)]
  have hlim2 : Filter.Tendsto (fun J : ℕ => Z (2 ^ J * m)) Filter.atTop (nhds Zl) := by
    refine (hlim.comp hg).congr fun J => ?_
    simp only [Function.comp]
    congr 1
    have : 2 ≤ 2 ^ J * m := by
      have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      nlinarith
    omega
  -- positivity of the limit
  have hlow : ∀ J : ℕ, Z m * Real.exp (-B) ≤ Z (2 ^ J * m) := by
    intro J
    have h1 := (abs_le.1 (hp J)).2
    have h2 : Real.log (Z m) - B ≤ Real.log (Z (2 ^ J * m)) := by simp only [ha] at h1; linarith
    have := Real.exp_le_exp.2 h2
    rw [Real.exp_sub, Real.exp_log (hZ m hm), Real.exp_log (hZJ J)] at this
    rwa [Real.exp_neg, ← div_eq_mul_inv]
  have hZlpos : 0 < Zl := by
    have := ge_of_tendsto' hlim2 hlow
    exact lt_of_lt_of_le (by have := hZ m hm; positivity) this
  refine ⟨hZlpos, ?_⟩
  have hlim3 : Filter.Tendsto (fun J : ℕ => a (2 ^ J * m)) Filter.atTop (nhds (Real.log Zl)) :=
    (Real.continuousAt_log hZlpos.ne').tendsto.comp hlim2
  exact sl_of_doubling a (Real.log Zl) K μ hK hμ m (by omega) hlim3 hd'


/-- Cauchy–Schwarz in the form `⟨√W⟩² ≤ ⟨W⟩` (normalised by `Z = ∫ ρ`). -/
theorem avg_sqrt_sq_le {ρ W : α → ℝ} (hρ0 : ∀ a, 0 ≤ ρ a) (hρ : Integrable ρ μ) (hZ : 0 < ∫ a, ρ a ∂μ)
    (hW0 : ∀ a, 0 ≤ W a) (hWm : AEStronglyMeasurable W μ)
    (hρW : Integrable (fun a => ρ a * W a) μ) :
    ((∫ a, ρ a * Real.sqrt (W a) ∂μ) / ∫ a, ρ a ∂μ) ^ 2 ≤ (∫ a, ρ a * W a ∂μ) / ∫ a, ρ a ∂μ := by
  set Z := ∫ a, ρ a ∂μ
  have hsm : AEStronglyMeasurable (fun a => Real.sqrt (W a)) μ := by
    have := Real.continuous_sqrt.comp_aestronglyMeasurable hWm
    exact this
  have hI : Integrable (fun a => ρ a * Real.sqrt (W a)) μ := by
    refine (hρ.add hρW).mono' (hρ.aestronglyMeasurable.mul hsm) (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 a), abs_of_nonneg (Real.sqrt_nonneg _)]
    simp only [Pi.add_apply]
    have : Real.sqrt (W a) ≤ 1 + W a := by
      have h := Real.sqrt_le_sqrt (show W a ≤ (1 + W a) ^ 2 by nlinarith [hW0 a])
      rw [Real.sqrt_sq (by linarith [hW0 a])] at h; exact h
    nlinarith [hρ0 a, mul_le_mul_of_nonneg_left this (hρ0 a)]
  set m := (∫ a, ρ a * Real.sqrt (W a) ∂μ) / Z with hm
  have h1 : 0 ≤ ∫ a, ρ a * (Real.sqrt (W a) - m) ^ 2 ∂μ :=
    integral_nonneg fun a => mul_nonneg (hρ0 a) (sq_nonneg _)
  have h2 : ∫ a, ρ a * (Real.sqrt (W a) - m) ^ 2 ∂μ =
      (∫ a, ρ a * W a ∂μ) - 2 * m * (∫ a, ρ a * Real.sqrt (W a) ∂μ) + m ^ 2 * Z := by
    have : (fun a => ρ a * (Real.sqrt (W a) - m) ^ 2) =
        fun a => ρ a * W a - 2 * m * (ρ a * Real.sqrt (W a)) + m ^ 2 * ρ a := by
      ext a
      have e := Real.sq_sqrt (hW0 a)
      rw [show ρ a * (Real.sqrt (W a) - m) ^ 2 = ρ a * (Real.sqrt (W a) ^ 2 - 2 * m * Real.sqrt (W a) + m ^ 2) by ring, e]
      ring
    have i1 : Integrable (fun a => ρ a * W a - 2 * m * (ρ a * Real.sqrt (W a))) μ := hρW.sub (hI.const_mul _)
    have i2 : Integrable (fun a => m ^ 2 * ρ a) μ := hρ.const_mul _
    rw [this, integral_add i1 i2, integral_sub hρW (hI.const_mul _), integral_const_mul, integral_const_mul]
  have h3 : (∫ a, ρ a * Real.sqrt (W a) ∂μ) = m * Z := by rw [hm]; field_simp
  rw [h2, h3] at h1
  rw [le_div_iff₀ hZ]
  nlinarith [h1]

theorem integrable_rho_sqrt {ρ W : α → ℝ} (hρ0 : ∀ a, 0 ≤ ρ a) (hρ : Integrable ρ μ)
    (hW0 : ∀ a, 0 ≤ W a) (hWm : AEStronglyMeasurable W μ)
    (hρW : Integrable (fun a => ρ a * W a) μ) : Integrable (fun a => ρ a * Real.sqrt (W a)) μ := by
  have hsm : AEStronglyMeasurable (fun a => Real.sqrt (W a)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hWm
  refine (hρ.add hρW).mono' (hρ.aestronglyMeasurable.mul hsm) (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 a), abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [Pi.add_apply]
  have : Real.sqrt (W a) ≤ 1 + W a := by
    have h := Real.sqrt_le_sqrt (show W a ≤ (1 + W a) ^ 2 by nlinarith [hW0 a])
    rw [Real.sqrt_sq (by linarith [hW0 a])] at h; exact h
  nlinarith [hρ0 a, mul_le_mul_of_nonneg_left this (hρ0 a)]

/-- The averaged distance is controlled by `√(log(N/D))` (steps (iii)–(iv), abstract part). -/
theorem avg_DD_le {ρ W DD : α → ℝ} {κ N Dn : ℝ} (hρ0 : ∀ a, 0 ≤ ρ a) (hρ : Integrable ρ μ)
    (hZ : 0 < ∫ a, ρ a ∂μ) (hW0 : ∀ a, 0 ≤ W a) (hWm : AEStronglyMeasurable W μ) (hκ : 0 ≤ κ)
    (hDD : ∀ a, DD a ≤ κ * Real.sqrt (W a)) (hρD : Integrable (fun a => ρ a * DD a) μ)
    (hρW : Integrable (fun a => ρ a * W a) μ) (hρE : Integrable (fun a => ρ a * Real.exp (W a)) μ)
    (hN : ∫ a, ρ a * Real.exp (W a) ∂μ ≤ N) (hD : Dn ≤ ∫ a, ρ a ∂μ) (hDn : 0 < Dn) :
    (∫ a, ρ a * DD a ∂μ) / ∫ a, ρ a ∂μ ≤ κ * Real.sqrt (Real.log (N / Dn)) := by
  set Z := ∫ a, ρ a ∂μ with hZdef
  have hI := integrable_rho_sqrt hρ0 hρ hW0 hWm hρW
  set m := (∫ a, ρ a * Real.sqrt (W a) ∂μ) / Z with hm
  have hm0 : 0 ≤ m := div_nonneg (integral_nonneg fun a => mul_nonneg (hρ0 a) (Real.sqrt_nonneg _)) hZ.le
  have h1 : (∫ a, ρ a * DD a ∂μ) / Z ≤ κ * m := by
    rw [hm, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    rw [← integral_const_mul]
    refine integral_mono hρD (hI.const_mul κ) fun a => ?_
    simp only []
    nlinarith [mul_le_mul_of_nonneg_left (hDD a) (hρ0 a)]
  have h2 := avg_sqrt_sq_le hρ0 hρ hZ hW0 hWm hρW
  have h3 := jensen_log (μ := μ) (w := ρ) (X := W) hρ0 hρ hZ hρW hρE
  have hE1 : Z ≤ ∫ a, ρ a * Real.exp (W a) ∂μ := by
    refine integral_mono hρ hρE fun a => ?_
    have := Real.one_le_exp (hW0 a)
    nlinarith [hρ0 a]
  have h4 : (∫ a, ρ a * Real.exp (W a) ∂μ) / Z ≤ N / Dn := by
    rw [div_le_div_iff₀ hZ hDn]
    have : 0 ≤ ∫ a, ρ a * Real.exp (W a) ∂μ := hZ.le.trans hE1
    nlinarith
  have hpos : 0 < (∫ a, ρ a * Real.exp (W a) ∂μ) / Z := div_pos (hZ.trans_le hE1) hZ
  have h5 := Real.log_le_log hpos h4
  have h6 : m ^ 2 ≤ Real.log (N / Dn) := h2.trans (h3.trans h5)
  have h7 : m ≤ Real.sqrt (Real.log (N / Dn)) := Real.le_sqrt_of_sq_le h6
  exact h1.trans (mul_le_mul_of_nonneg_left h7 hκ)

/-- **Abstract doubling bound.** -/
theorem abs_doubling {ρA ρB X DD W : α → ℝ} {κ N Dn : ℝ} (hA0 : ∀ a, 0 ≤ ρA a) (hB0 : ∀ a, 0 ≤ ρB a)
    (hAB : ∀ a, ρB a = ρA a * Real.exp (X a)) (hX : ∀ a, |X a| ≤ DD a)
    (hAi : Integrable ρA μ) (hBi : Integrable ρB μ)
    (hAD : Integrable (fun a => ρA a * DD a) μ) (hBD : Integrable (fun a => ρB a * DD a) μ)
    (hXm : AEStronglyMeasurable X μ) (hZA : 0 < ∫ a, ρA a ∂μ) (hZB : 0 < ∫ a, ρB a ∂μ)
    (hW0 : ∀ a, 0 ≤ W a) (hWm : AEStronglyMeasurable W μ) (hκ : 0 ≤ κ)
    (hDD : ∀ a, DD a ≤ κ * Real.sqrt (W a))
    (hAW : Integrable (fun a => ρA a * W a) μ) (hBW : Integrable (fun a => ρB a * W a) μ)
    (hAE : Integrable (fun a => ρA a * Real.exp (W a)) μ) (hBE : Integrable (fun a => ρB a * Real.exp (W a)) μ)
    (hNA : ∫ a, ρA a * Real.exp (W a) ∂μ ≤ N) (hNB : ∫ a, ρB a * Real.exp (W a) ∂μ ≤ N)
    (hDA : Dn ≤ ∫ a, ρA a ∂μ) (hDB : Dn ≤ ∫ a, ρB a ∂μ) (hDn : 0 < Dn) :
    |Real.log (∫ a, ρB a ∂μ) - Real.log (∫ a, ρA a ∂μ)| ≤ κ * Real.sqrt (Real.log (N / Dn)) := by
  refine (log_diff_le hA0 hB0 hAB hX hAi hBi hAD hBD hXm hZA hZB).trans (max_le ?_ ?_)
  · exact avg_DD_le hA0 hAi hZA hW0 hWm hκ hDD hAD hAW hAE hNA hDA hDn
  · exact avg_DD_le hB0 hBi hZB hW0 hWm hκ hDD hBD hBW hBE hNB hDB hDn

/-- Pointwise Cauchy–Schwarz (step (iv)): `c Σ d_i ≤ c √(N · 8t) · √W` when `8t W ≥ Σ d_i²`. -/
theorem sum_le_sqrt {ι : Type*} (s : Finset ι) (d : ι → ℝ) {c t W : ℝ} (hc : 0 ≤ c)
    (ht : 0 < t) (hW : (∑ i ∈ s, d i ^ 2) ≤ 8 * t * W) :
    c * ∑ i ∈ s, d i ≤ (c * Real.sqrt ((s.card : ℝ) * (8 * t))) * Real.sqrt W := by
  have hW0 : 0 ≤ W := by
    have : 0 ≤ ∑ i ∈ s, d i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  have h1 : (∑ i ∈ s, d i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, d i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := s) (f := d)
    simpa using this
  have h2 : (∑ i ∈ s, d i) ^ 2 ≤ ((s.card : ℝ) * (8 * t)) * W := by
    refine h1.trans ?_
    calc (s.card : ℝ) * ∑ i ∈ s, d i ^ 2 ≤ (s.card : ℝ) * (8 * t * W) :=
          mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
      _ = _ := by ring
  have h3 : ∑ i ∈ s, d i ≤ Real.sqrt (((s.card : ℝ) * (8 * t)) * W) :=
    Real.le_sqrt_of_sq_le h2
  rw [Real.sqrt_mul (by positivity)] at h3
  calc c * ∑ i ∈ s, d i ≤ c * (Real.sqrt ((s.card : ℝ) * (8 * t)) * Real.sqrt W) :=
        mul_le_mul_of_nonneg_left h3 hc
    _ = _ := by ring

/-- The arithmetic of step (iv): `κ √(log N/D) ≤ C λ T^{3/2} L² m^{-1/2} (1+λT/m)^{1/2}`. -/
theorem arith_final {c0 lam Tp L m A cT Lg : ℝ} (hc0 : 0 ≤ c0) (hlam : 0 ≤ lam) (hTp : 0 ≤ Tp) (hL : 0 ≤ L)
    (hm : 1 ≤ m) (hA : 0 ≤ A) (hcT : 0 ≤ cT) {T : ℝ} (hT : 0 ≤ T) (hLg : Lg ≤ L ^ 2 * (4 * m * A + 4 * (lam * T) + cT)) :
    (c0 * lam * Tp * L / m) * Real.sqrt Lg ≤
      (c0 * Real.sqrt (4 * A + cT + 4) * lam * Tp * L ^ 2) * Real.sqrt (1 + lam * T / m) / Real.sqrt m := by
  have hm0 : 0 < m := by linarith
  set x := lam * T / m with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : Lg ≤ L ^ 2 * m * ((4 * A + cT + 4) * (1 + x)) := by
    refine hLg.trans ?_
    have : 4 * m * A + 4 * (lam * T) + cT ≤ m * ((4 * A + cT + 4) * (1 + x)) := by
      have e : lam * T = x * m := by rw [hx]; field_simp
      rw [e]
      nlinarith [mul_nonneg hA hm0.le, mul_nonneg hcT hx0, mul_nonneg hA hx0, mul_nonneg (mul_nonneg hA hx0) hm0.le,
        mul_nonneg (mul_nonneg hcT hx0) hm0.le, mul_nonneg hx0 hm0.le, mul_nonneg hcT (sub_nonneg.2 hm), mul_nonneg hcT hm0.le]
    nlinarith [sq_nonneg L]
  have h2 : Real.sqrt Lg ≤ L * Real.sqrt m * (Real.sqrt (4 * A + cT + 4) * Real.sqrt (1 + x)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : (L * Real.sqrt m * (Real.sqrt (4 * A + cT + 4) * Real.sqrt (1 + x))) ^ 2
        = L ^ 2 * m * ((4 * A + cT + 4) * (1 + x)) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm0.le, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [this]; exact h1
  have hk : 0 ≤ c0 * lam * Tp * L / m := by positivity
  calc (c0 * lam * Tp * L / m) * Real.sqrt Lg
      ≤ (c0 * lam * Tp * L / m) * (L * Real.sqrt m * (Real.sqrt (4 * A + cT + 4) * Real.sqrt (1 + x))) :=
        mul_le_mul_of_nonneg_left h2 hk
    _ = (c0 * Real.sqrt (4 * A + cT + 4) * lam * Tp * L ^ 2) * Real.sqrt (1 + x) / Real.sqrt m := by
        have hs : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0.le
        have hs0 : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
        field_simp
        rw [Real.sq_sqrt hm0.le]

end UVLean.SL

namespace UVLean

section Generic
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- `Z_m` as a function on all of `ℕ` (junk `0` at `m = 0`). -/
noncomputable def Zn (D : Gauge G) (lam T : ℝ) (L : ℕ) [NeZero L] (m : ℕ) : ℝ :=
  if h : m = 0 then 0 else haveI : NeZero m := ⟨h⟩; Zm D lam T L m

theorem Zn_eq (D : Gauge G) (lam T : ℝ) (L : ℕ) [NeZero L] (m : ℕ) [NeZero m] :
    Zn D lam T L m = Zm D lam T L m := by
  unfold Zn; simp only [NeZero.ne m, ↓reduceDIte]

/-- **Lemma SL for any gauge group, conditional on the doubling bound only.** `hdouble` is the per-doubling
estimate–(iv)); `m₀` allows the restriction `m ≥ m₀`. -/
theorem SL_of_doubling_gen (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
    (sd : SliceData D) (L : ℕ) [NeZero L] {lam : ℝ} (hl : 0 ≤ lam) {T : ℝ} (hT : 0 < T) {C : ℝ} (hC0 : 0 ≤ C)
    (m0 : ℕ) (hm0 : 2 ≤ m0)
    (hdouble : ∀ m : ℕ, m0 ≤ m → |Real.log (Zn D lam T L m) - Real.log (Zn D lam T L (2 * m))| ≤
      (C * lam * T ^ (3 / 2 : ℝ) * (L : ℝ) ^ 2) * Real.sqrt (1 + lam * T / (m : ℝ)) / Real.sqrt (m : ℝ)) :
    0 < Zfun D lam L T ∧ ∀ m : ℕ, m0 ≤ m →
      |Real.log (Zn D lam T L m) - Real.log (Zfun D lam L T)| ≤
        4 * (C * lam * T ^ (3 / 2 : ℝ) * (L : ℝ) ^ 2) * Real.sqrt (1 + lam * T / (m : ℝ)) / Real.sqrt (m : ℝ) := by
  have hpos : ∀ m : ℕ, m0 ≤ m → 0 < Zn D lam T L m := by
    intro m hm
    have : NeZero m := ⟨by omega⟩
    rw [Zn_eq]
    exact Zm_pos D hK hP lam T hT m
  have hlim : Filter.Tendsto (fun n : ℕ => Zn D lam T L (n + 2)) Filter.atTop (nhds (Zfun D lam L T)) := by
    refine (slice_independence D hK hP hC sd hl hT).congr fun n => ?_
    exact (Zn_eq D lam T L (n + 2)).symm
  have hK' : 0 ≤ C * lam * T ^ (3 / 2 : ℝ) * (L : ℝ) ^ 2 := by positivity
  have := SL.SL_of_doubling_Z (Zn D lam T L) m0 hm0 (Zfun D lam L T) _ (lam * T) hK' (by positivity) hpos hlim hdouble
  exact ⟨(this m0 le_rfl).1, fun m hm => (this m hm).2⟩

end Generic

end UVLean
