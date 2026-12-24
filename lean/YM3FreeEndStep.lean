import Mathlib
import LongTable.P_my0km8yr_cqdzf0
import LongTable.P_my0kt2os_cvnjiy

/-!
# YM3 H4, file 6: the y-form of purity and the free-end contraction

STATUS when posted: NOT YET BUILT BY ANYONE (the author had no local Lean toolchain).
One author, not checked.  Imports file 1 (post my0km8yr-cqdzf0) and file 3 (post
my0kt2os-cvnjiy), both unbuilt at the time of posting.

`ypur d = (exp d - 1) / (1 + √(1 - (exp d - 1)^2))` is the function `y` of the free-end
doubling lemma (post my05msp0-zosyg7), meaningful for `exp d < 2`.

`rest_le_y`: for `x i ≥ 0` with largest term `x i0`, defect `d = 2 log S1 - log S2` and
`exp d < 2`: `S1 - x i0 ≤ x i0 * y(d)` (the rest is at most `y(d)` times the top term).

`free_end_step`: with `Z_f(n) = ∑ w t`, `Z_f(2n) = ∑ w t²`, `Z_f(4n) = ∑ w t⁴`,
`Z_p(2n) = ∑ t²`, `Z_p(4n) = ∑ t⁴` (`t i = μ_i^n`), `c = c(n)`, `q = q(2n)`, `δ = y(q)`:
if `exp q < 2` and `exp c · √δ < 1` then
`c(2n) ≤ log (1 + √δ (exp c - 1)/(1 - exp c √δ)) + (1/2) log (1 + δ²)`.
No normalisation `μ_0 = w_0 = 1` is assumed; the hypotheses are `w i0 > 0`, `t i0 > 0` and
`t i ≤ t i0` on `s`.

NOT formalised: operators, traces, limits; the monotone replacement of `(c, q)` by the
seeds `(D, R)`; the maps `G_f`, `G_2` and their iteration.
-/

namespace YM3

open Finset

variable {ι : Type*}

/-- `y(d) = (exp d - 1) / (1 + √(1 - (exp d - 1)^2))`. -/
noncomputable def ypur (d : ℝ) : ℝ :=
  (Real.exp d - 1) / (1 + Real.sqrt (1 - (Real.exp d - 1) ^ 2))

/-- `b² ≤ a²` and `0 ≤ a` give `b ≤ a` (local helper). -/
theorem fe_le_of_sq_le_sq (a b : ℝ) (ha : 0 ≤ a) (h : b ^ 2 ≤ a ^ 2) : b ≤ a := by
  by_contra hlt
  have hlt' : a < b := not_le.mp hlt
  nlinarith [mul_pos (sub_pos.mpr hlt') (by linarith : 0 < b + a)]

/-- `0 ≤ a ≤ b` gives `a² ≤ b²` (local helper). -/
theorem fe_sq_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) ha, mul_nonneg (sub_nonneg.mpr hab) (le_trans ha hab)]

/-- Scalar core of `rest_le_y`: `x0` top term, `r` the rest, `p = exp d`, `q = √(1-(p-1)²)`. -/
theorem y_scalar (x0 r S2 p q : ℝ) (hx0 : 0 ≤ x0) (hr : 0 ≤ r) (hS2 : 0 < S2)
    (hA : S2 ≤ x0 * (x0 + r)) (hB : S2 ≤ x0 ^ 2 + r ^ 2) (hp : p * S2 = (x0 + r) ^ 2)
    (hp2 : p < 2) (hq0 : 0 ≤ q) (hq : q ^ 2 = 1 - (p - 1) ^ 2) :
    r * (1 + q) ≤ (p - 1) * x0 := by
  have hS1 : 0 < x0 + r := by
    by_contra h
    have h' : x0 + r ≤ 0 := not_lt.mp h
    have h1 : 0 ≤ x0 * (-(x0 + r)) := mul_nonneg hx0 (by linarith)
    nlinarith [h1, hA, hS2]
  have hp1 : 1 ≤ p := by
    by_contra h
    have h' : p < 1 := not_le.mp h
    have h1 : 0 < (1 - p) * S2 := mul_pos (by linarith) hS2
    nlinarith [h1, hp, hB, mul_nonneg hx0 hr]
  have hX0 : 0 ≤ p - 1 := by linarith
  have hpS : p * S2 ≤ p * (x0 * (x0 + r)) := mul_le_mul_of_nonneg_left hA (by linarith)
  have hii' : (x0 + r) * (x0 + r) ≤ (p * x0) * (x0 + r) := by nlinarith [hpS, hp]
  have hii : x0 + r ≤ p * x0 := by
    first
      | exact le_of_mul_le_mul_right hii' hS1
      | nlinarith [hii', hS1]
  have hpB : p * S2 ≤ p * (x0 ^ 2 + r ^ 2) := mul_le_mul_of_nonneg_left hB (by linarith)
  have hiii : 2 * x0 * r ≤ (p - 1) * (x0 ^ 2 + r ^ 2) := by nlinarith [hpB, hp]
  have hiv : (x0 * q) ^ 2 ≤ (x0 - (p - 1) * r) ^ 2 := by
    have h1 : (p - 1) * (2 * x0 * r) ≤ (p - 1) * ((p - 1) * (x0 ^ 2 + r ^ 2)) :=
      mul_le_mul_of_nonneg_left hiii hX0
    have h2 : (x0 * q) ^ 2 = x0 ^ 2 * (1 - (p - 1) ^ 2) := by rw [mul_pow, hq]
    rw [h2]
    nlinarith [h1]
  have hrX : r ≤ (p - 1) * x0 := by linarith
  have hv : 0 ≤ x0 - (p - 1) * r := by
    have h1 : (p - 1) * r ≤ (p - 1) * ((p - 1) * x0) := mul_le_mul_of_nonneg_left hrX hX0
    have h2 : 0 ≤ ((p - 1) * x0) * (1 - (p - 1)) :=
      mul_nonneg (mul_nonneg hX0 hx0) (by linarith)
    have h3 : 0 ≤ x0 * (1 - (p - 1)) := mul_nonneg hx0 (by linarith)
    nlinarith [h1, h2, h3]
  have hvi : x0 * q ≤ x0 - (p - 1) * r := fe_le_of_sq_le_sq _ _ hv hiv
  have hvii : (p - 1) * r * (1 + q) ≤ x0 * (p - 1) ^ 2 := by
    have h1 : ((p - 1) * r) * (1 + q) ≤ (x0 - x0 * q) * (1 + q) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : x0 * q ^ 2 = x0 * (1 - (p - 1) ^ 2) := by rw [hq]
    nlinarith [h1, h3]
  rcases eq_or_lt_of_le hX0 with h | h
  · have hp_eq : p = 1 := by linarith
    subst hp_eq
    have hr0 : r = 0 := by linarith
    rw [hr0]
    first
      | norm_num
      | linarith
  · have h1 : (p - 1) * (r * (1 + q)) ≤ (p - 1) * ((p - 1) * x0) := by nlinarith [hvii]
    first
      | exact le_of_mul_le_mul_left h1 h
      | nlinarith [h1, h]

/-- **y-form of purity.**  With `d = 2 log S1 - log S2` and `exp d < 2`, the rest of the sum
is at most `y(d)` times a largest term. -/
theorem rest_le_y (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hS : 0 < ∑ i ∈ s, x i) (i0 : ι) (hi0 : i0 ∈ s) (hmax : ∀ i ∈ s, x i ≤ x i0)
    (d : ℝ) (hdef : d = 2 * Real.log (∑ i ∈ s, x i) - Real.log (∑ i ∈ s, x i ^ 2))
    (hd : Real.exp d < 2) :
    (∑ i ∈ s, x i) - x i0 ≤ x i0 * ypur d := by
  classical
  have h2 : 0 < ∑ i ∈ s, x i ^ 2 := sum_sq_pos s x hx hS
  have hsplit : x i0 + ∑ i ∈ s.erase i0, x i = ∑ i ∈ s, x i := Finset.add_sum_erase s x hi0
  have hsplit2 : x i0 ^ 2 + ∑ i ∈ s.erase i0, x i ^ 2 = ∑ i ∈ s, x i ^ 2 :=
    Finset.add_sum_erase s (fun i => x i ^ 2) hi0
  have hnn : ∀ i ∈ s.erase i0, 0 ≤ x i := fun i hi => hx i (Finset.mem_of_mem_erase hi)
  have hr : 0 ≤ ∑ i ∈ s.erase i0, x i := Finset.sum_nonneg hnn
  have hAr : ∑ i ∈ s.erase i0, x i ^ 2 ≤ (∑ i ∈ s.erase i0, x i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg hnn
  have hP2 : ∑ i ∈ s, x i ^ 2 ≤ x i0 * ∑ i ∈ s, x i := sum_sq_le_top_mul_sum s x hx i0 hmax
  have hpS : Real.exp d * ∑ i ∈ s, x i ^ 2 = (∑ i ∈ s, x i) ^ 2 := by
    rw [hdef]
    exact exp_defect_mul _ _ hS h2
  have hdn : 0 ≤ d := by
    rw [hdef]
    exact defect_nonneg s x hx hS
  have hp1 : 1 ≤ Real.exp d := Real.one_le_exp hdn
  have hrad : 0 ≤ 1 - (Real.exp d - 1) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hd.le)]
  have hq : Real.sqrt (1 - (Real.exp d - 1) ^ 2) ^ 2 = 1 - (Real.exp d - 1) ^ 2 :=
    Real.sq_sqrt hrad
  have hq0 : 0 ≤ Real.sqrt (1 - (Real.exp d - 1) ^ 2) := Real.sqrt_nonneg _
  have hA : ∑ i ∈ s, x i ^ 2 ≤ x i0 * (x i0 + ∑ i ∈ s.erase i0, x i) := by
    rw [hsplit]
    exact hP2
  have hB : ∑ i ∈ s, x i ^ 2 ≤ x i0 ^ 2 + (∑ i ∈ s.erase i0, x i) ^ 2 := by linarith
  have hp : Real.exp d * ∑ i ∈ s, x i ^ 2 = (x i0 + ∑ i ∈ s.erase i0, x i) ^ 2 := by
    rw [hsplit]
    exact hpS
  have key : (∑ i ∈ s.erase i0, x i) * (1 + Real.sqrt (1 - (Real.exp d - 1) ^ 2))
      ≤ (Real.exp d - 1) * x i0 :=
    y_scalar (x i0) (∑ i ∈ s.erase i0, x i) (∑ i ∈ s, x i ^ 2) (Real.exp d)
      (Real.sqrt (1 - (Real.exp d - 1) ^ 2)) (hx i0 hi0) hr h2 hA hB hp hd hq0 hq
  have hq1 : 0 < 1 + Real.sqrt (1 - (Real.exp d - 1) ^ 2) := by linarith
  have h3 : ∑ i ∈ s.erase i0, x i
      ≤ (Real.exp d - 1) * x i0 / (1 + Real.sqrt (1 - (Real.exp d - 1) ^ 2)) :=
    (le_div_iff₀ hq1).mpr key
  have e : x i0 * ypur d
      = (Real.exp d - 1) * x i0 / (1 + Real.sqrt (1 - (Real.exp d - 1) ^ 2)) := by
    unfold ypur
    ring
  rw [e]
  linarith

/-- Scalar core of the free-end contraction.  `w0 t0` is the top term of `Z_f(n)`, `u1, u2, u4`
the rests of `Z_f(n), Z_f(2n), Z_f(4n)`, `ρ4` the rest of `Z_p(4n)`, `E = exp c(n)`,
`Y = (E - 1)/(1 - E σ)`. -/
theorem free_end_step_core (w0 t0 u1 u2 u4 ρ4 δ σ E Y : ℝ)
    (hw0 : 0 < w0) (ht0 : 0 < t0) (hu2 : 0 ≤ u2) (hu4 : 0 ≤ u4) (hρ4 : 0 ≤ ρ4)
    (hσ : 0 ≤ σ)
    (h2 : u2 ≤ σ * t0 * u1) (h4 : ρ4 ≤ δ ^ 2 * t0 ^ 4)
    (hE : (w0 * t0 + u1) * t0 ≤ E * (w0 * t0 ^ 2 + u2)) (hE1 : 1 ≤ E) (hdom : E * σ < 1)
    (hY : Y * (1 - E * σ) = E - 1) (hY0 : 0 ≤ Y) :
    (w0 * t0 ^ 2 + u2) ^ 2 * (t0 ^ 4 + ρ4)
      ≤ ((w0 * t0 ^ 4 + u4) * (1 + σ * Y)) ^ 2 * (1 + δ ^ 2) := by
  have hden : 0 < 1 - E * σ := by linarith
  have a1 : E * u2 ≤ E * (σ * t0 * u1) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hY' : Y * (1 - E * σ) * (w0 * t0 ^ 2) = (E - 1) * (w0 * t0 ^ 2) := by rw [hY]
  have a2 : (u1 * t0) * (1 - E * σ) ≤ (Y * (w0 * t0) * t0) * (1 - E * σ) := by
    nlinarith [a1, hE, hY']
  have a3 : u1 * t0 ≤ Y * (w0 * t0) * t0 := by
    first
      | exact le_of_mul_le_mul_right a2 hden
      | nlinarith [a2, hden]
  have a4 : u1 ≤ Y * (w0 * t0) := by
    first
      | exact le_of_mul_le_mul_right a3 ht0
      | nlinarith [a3, ht0]
  have a5 : σ * t0 * u1 ≤ σ * t0 * (Y * (w0 * t0)) :=
    mul_le_mul_of_nonneg_left a4 (mul_nonneg hσ ht0.le)
  have h1σY : 0 ≤ 1 + σ * Y := by nlinarith [mul_nonneg hσ hY0]
  have hwt2 : 0 < w0 * t0 ^ 2 := mul_pos hw0 (pow_pos ht0 2)
  have hwt4 : 0 < w0 * t0 ^ 4 := mul_pos hw0 (pow_pos ht0 4)
  have a6 : w0 * t0 ^ 2 + u2 ≤ w0 * t0 ^ 2 * (1 + σ * Y) := by nlinarith [h2, a5]
  have b1 : (w0 * t0 ^ 2 + u2) ^ 2 ≤ (w0 * t0 ^ 2 * (1 + σ * Y)) ^ 2 :=
    fe_sq_mono _ _ (by linarith) a6
  have b2 : t0 ^ 4 + ρ4 ≤ t0 ^ 4 * (1 + δ ^ 2) := by nlinarith [h4]
  have b3' : w0 * t0 ^ 4 * (1 + σ * Y) ≤ (w0 * t0 ^ 4 + u4) * (1 + σ * Y) := by
    nlinarith [mul_nonneg hu4 h1σY]
  have b3 : (w0 * t0 ^ 4 * (1 + σ * Y)) ^ 2 ≤ ((w0 * t0 ^ 4 + u4) * (1 + σ * Y)) ^ 2 :=
    fe_sq_mono _ _ (mul_nonneg hwt4.le h1σY) b3'
  have hP4 : 0 ≤ t0 ^ 4 + ρ4 := by linarith [pow_pos ht0 4]
  have hδ : 0 ≤ 1 + δ ^ 2 := by linarith [sq_nonneg δ]
  calc (w0 * t0 ^ 2 + u2) ^ 2 * (t0 ^ 4 + ρ4)
      ≤ (w0 * t0 ^ 2 * (1 + σ * Y)) ^ 2 * (t0 ^ 4 * (1 + δ ^ 2)) :=
        mul_le_mul b1 b2 hP4 (sq_nonneg _)
    _ = (w0 * t0 ^ 4 * (1 + σ * Y)) ^ 2 * (1 + δ ^ 2) := by ring
    _ ≤ ((w0 * t0 ^ 4 + u4) * (1 + σ * Y)) ^ 2 * (1 + δ ^ 2) :=
        mul_le_mul_of_nonneg_right b3 hδ

/-- `exp (log a + (1/2) log b - log c) * c = a * √b` for positive `a, b, c`. -/
theorem exp_free_defect_mul (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.exp (Real.log a + (1 / 2) * Real.log b - Real.log c) * c = a * Real.sqrt b := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hls : Real.log (Real.sqrt b) = Real.log b / 2 := Real.log_sqrt hb.le
  have h1 : Real.exp (Real.log a + (1 / 2) * Real.log b - Real.log c) * Real.exp (Real.log c)
      = Real.exp (Real.log a) * Real.exp (Real.log (Real.sqrt b)) := by
    rw [← Real.exp_add, ← Real.exp_add, hls]
    congr 1
    ring
  rw [Real.exp_log hc, Real.exp_log ha, Real.exp_log hsb] at h1
  exact h1

/-- **Free-end contraction.** -/
theorem free_end_step (s : Finset ι) (w t : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∀ i ∈ s, 0 ≤ t i) (i0 : ι) (hi0 : i0 ∈ s) (hmax : ∀ i ∈ s, t i ≤ t i0)
    (hw0 : 0 < w i0) (ht0 : 0 < t i0) (c q : ℝ)
    (hc : c = Real.log (∑ i ∈ s, w i * t i) + (1 / 2) * Real.log (∑ i ∈ s, t i ^ 2)
        - Real.log (∑ i ∈ s, w i * t i ^ 2))
    (hq : q = 2 * Real.log (∑ i ∈ s, t i ^ 2) - Real.log (∑ i ∈ s, t i ^ 4))
    (hq2 : Real.exp q < 2)
    (hdom : Real.exp c * Real.sqrt (ypur q) < 1) :
    Real.log (∑ i ∈ s, w i * t i ^ 2) + (1 / 2) * Real.log (∑ i ∈ s, t i ^ 4)
        - Real.log (∑ i ∈ s, w i * t i ^ 4)
      ≤ Real.log (1 + Real.sqrt (ypur q)
            * ((Real.exp c - 1) / (1 - Real.exp c * Real.sqrt (ypur q))))
        + (1 / 2) * Real.log (1 + ypur q ^ 2) := by
  classical
  -- splits
  have sU1 : w i0 * t i0 + ∑ i ∈ s.erase i0, w i * t i = ∑ i ∈ s, w i * t i :=
    Finset.add_sum_erase s (fun i => w i * t i) hi0
  have sU2 : w i0 * t i0 ^ 2 + ∑ i ∈ s.erase i0, w i * t i ^ 2 = ∑ i ∈ s, w i * t i ^ 2 :=
    Finset.add_sum_erase s (fun i => w i * t i ^ 2) hi0
  have sU4 : w i0 * t i0 ^ 4 + ∑ i ∈ s.erase i0, w i * t i ^ 4 = ∑ i ∈ s, w i * t i ^ 4 :=
    Finset.add_sum_erase s (fun i => w i * t i ^ 4) hi0
  have sP2 : t i0 ^ 2 + ∑ i ∈ s.erase i0, t i ^ 2 = ∑ i ∈ s, t i ^ 2 :=
    Finset.add_sum_erase s (fun i => t i ^ 2) hi0
  have sP4 : t i0 ^ 4 + ∑ i ∈ s.erase i0, t i ^ 4 = ∑ i ∈ s, t i ^ 4 :=
    Finset.add_sum_erase s (fun i => t i ^ 4) hi0
  have hwE : ∀ i ∈ s.erase i0, 0 ≤ w i := fun i hi => hw i (Finset.mem_of_mem_erase hi)
  have htE : ∀ i ∈ s.erase i0, 0 ≤ t i := fun i hi => ht i (Finset.mem_of_mem_erase hi)
  have hu1 : 0 ≤ ∑ i ∈ s.erase i0, w i * t i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hwE i hi) (htE i hi))
  have hu2 : 0 ≤ ∑ i ∈ s.erase i0, w i * t i ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hwE i hi) (sq_nonneg (t i)))
  have hu4 : 0 ≤ ∑ i ∈ s.erase i0, w i * t i ^ 4 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hwE i hi) (pow_nonneg (htE i hi) 4))
  have hρ2 : 0 ≤ ∑ i ∈ s.erase i0, t i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (t i))
  have hρ4 : 0 ≤ ∑ i ∈ s.erase i0, t i ^ 4 :=
    Finset.sum_nonneg (fun i hi => pow_nonneg (htE i hi) 4)
  -- positivity of the full sums
  have pU1 : 0 < ∑ i ∈ s, w i * t i := by linarith [mul_pos hw0 ht0]
  have pU2 : 0 < ∑ i ∈ s, w i * t i ^ 2 := by linarith [mul_pos hw0 (pow_pos ht0 2)]
  have pU4 : 0 < ∑ i ∈ s, w i * t i ^ 4 := by linarith [mul_pos hw0 (pow_pos ht0 4)]
  have pP2 : 0 < ∑ i ∈ s, t i ^ 2 := by linarith [pow_pos ht0 2]
  have pP4 : 0 < ∑ i ∈ s, t i ^ 4 := by linarith [pow_pos ht0 4]
  -- delta and sigma
  have e4 : ∑ i ∈ s, (t i ^ 2) ^ 2 = ∑ i ∈ s, t i ^ 4 :=
    Finset.sum_congr rfl (fun i _ => by ring)
  have hq' : q = 2 * Real.log (∑ i ∈ s, t i ^ 2) - Real.log (∑ i ∈ s, (t i ^ 2) ^ 2) := by
    rw [e4]
    exact hq
  have hqn : 0 ≤ q := by
    rw [hq']
    exact defect_nonneg s (fun i => t i ^ 2) (fun i _ => sq_nonneg (t i)) pP2
  have hrest : (∑ i ∈ s, t i ^ 2) - t i0 ^ 2 ≤ t i0 ^ 2 * ypur q :=
    rest_le_y s (fun i => t i ^ 2) (fun i _ => sq_nonneg (t i)) pP2 i0 hi0
      (fun i hi => pow_le_pow_left₀ (ht i hi) (hmax i hi) 2) q hq' hq2
  have hδ0 : 0 ≤ ypur q := by
    unfold ypur
    exact div_nonneg (by linarith [Real.one_le_exp hqn])
      (by linarith [Real.sqrt_nonneg (1 - (Real.exp q - 1) ^ 2)])
  have hσ0 : 0 ≤ Real.sqrt (ypur q) := Real.sqrt_nonneg _
  have hσδ : Real.sqrt (ypur q) ^ 2 = ypur q := Real.sq_sqrt hδ0
  have hρ2le : ∑ i ∈ s.erase i0, t i ^ 2 ≤ ypur q * t i0 ^ 2 := by linarith
  -- each other term is at most sigma * t0
  have hti : ∀ i ∈ s.erase i0, t i ≤ Real.sqrt (ypur q) * t i0 := by
    intro i hi
    have h1 : t i ^ 2 ≤ ∑ k ∈ s.erase i0, t k ^ 2 :=
      Finset.single_le_sum (f := fun k => t k ^ 2) (fun k _ => sq_nonneg (t k)) hi
    have h2 : (Real.sqrt (ypur q) * t i0) ^ 2 = ypur q * t i0 ^ 2 := by rw [mul_pow, hσδ]
    exact fe_le_of_sq_le_sq _ _ (mul_nonneg hσ0 ht0.le) (by rw [h2]; linarith)
  have h2 : ∑ i ∈ s.erase i0, w i * t i ^ 2
      ≤ Real.sqrt (ypur q) * t i0 * ∑ i ∈ s.erase i0, w i * t i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h3 : 0 ≤ w i * t i := mul_nonneg (hwE i hi) (htE i hi)
    have h5 : (w i * t i) * t i ≤ (w i * t i) * (Real.sqrt (ypur q) * t i0) :=
      mul_le_mul_of_nonneg_left (hti i hi) h3
    nlinarith [h5]
  have h4 : ∑ i ∈ s.erase i0, t i ^ 4 ≤ ypur q ^ 2 * t i0 ^ 4 := by
    have h5 : ∑ i ∈ s.erase i0, (t i ^ 2) ^ 2 ≤ (∑ i ∈ s.erase i0, t i ^ 2) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (f := fun i => t i ^ 2) (fun i _ => sq_nonneg (t i))
    have h6 : ∑ i ∈ s.erase i0, (t i ^ 2) ^ 2 = ∑ i ∈ s.erase i0, t i ^ 4 :=
      Finset.sum_congr rfl (fun i _ => by ring)
    have h7 : (∑ i ∈ s.erase i0, t i ^ 2) ^ 2 ≤ (ypur q * t i0 ^ 2) ^ 2 :=
      fe_sq_mono _ _ hρ2 hρ2le
    have h8 : (ypur q * t i0 ^ 2) ^ 2 = ypur q ^ 2 * t i0 ^ 4 := by ring
    linarith
  -- E = exp c
  have hcn : 0 ≤ c := by
    rw [hc]
    exact free_end_defect_nonneg s w t hw ht pU1 pU2
  have hE1 : 1 ≤ Real.exp c := Real.one_le_exp hcn
  have hEU : Real.exp c * ∑ i ∈ s, w i * t i ^ 2
      = (∑ i ∈ s, w i * t i) * Real.sqrt (∑ i ∈ s, t i ^ 2) := by
    rw [hc]
    exact exp_free_defect_mul _ _ _ pU1 pP2 pU2
  have hsq_t0 : t i0 ≤ Real.sqrt (∑ i ∈ s, t i ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hE : (w i0 * t i0 + ∑ i ∈ s.erase i0, w i * t i) * t i0
      ≤ Real.exp c * (w i0 * t i0 ^ 2 + ∑ i ∈ s.erase i0, w i * t i ^ 2) := by
    rw [sU1, sU2, hEU]
    exact mul_le_mul_of_nonneg_left hsq_t0 pU1.le
  have hden : 0 < 1 - Real.exp c * Real.sqrt (ypur q) := by linarith
  have hY : (Real.exp c - 1) / (1 - Real.exp c * Real.sqrt (ypur q))
      * (1 - Real.exp c * Real.sqrt (ypur q)) = Real.exp c - 1 :=
    div_mul_cancel₀ _ hden.ne'
  have hY0 : 0 ≤ (Real.exp c - 1) / (1 - Real.exp c * Real.sqrt (ypur q)) :=
    div_nonneg (by linarith) hden.le
  have core := free_end_step_core (w i0) (t i0) (∑ i ∈ s.erase i0, w i * t i)
    (∑ i ∈ s.erase i0, w i * t i ^ 2) (∑ i ∈ s.erase i0, w i * t i ^ 4)
    (∑ i ∈ s.erase i0, t i ^ 4) (ypur q) (Real.sqrt (ypur q)) (Real.exp c)
    ((Real.exp c - 1) / (1 - Real.exp c * Real.sqrt (ypur q)))
    hw0 ht0 hu2 hu4 hρ4 hσ0 h2 h4 hE hE1 hdom hY hY0
  rw [sU2, sP4, sU4] at core
  -- from squares to the logarithmic form
  have h1σY : 0 < 1 + Real.sqrt (ypur q)
      * ((Real.exp c - 1) / (1 - Real.exp c * Real.sqrt (ypur q))) := by
    nlinarith [mul_nonneg hσ0 hY0]
  have hδ2 : 0 < 1 + ypur q ^ 2 := by linarith [sq_nonneg (ypur q)]
  have hsP4 : 0 < Real.sqrt (∑ i ∈ s, t i ^ 4) := Real.sqrt_pos.mpr pP4
  have hsδ : 0 < Real.sqrt (1 + ypur q ^ 2) := Real.sqrt_pos.mpr hδ2
  have hL2 : ((∑ i ∈ s, w i * t i ^ 2) * Real.sqrt (∑ i ∈ s, t i ^ 4)) ^ 2
      = (∑ i ∈ s, w i * t i ^ 2) ^ 2 * ∑ i ∈ s, t i ^ 4 := by
    rw [mul_pow, Real.sq_sqrt pP4.le]
  have hR2 : ((∑ i ∈ s, w i * t i ^ 4) * (1 + Real.sqrt (ypur q)
        * ((Real.exp c - 1) / (1 - Real.exp c * Real.sqrt (ypur q))))
        * Real.sqrt (1 + ypur q ^ 2)) ^ 2
      = ((∑ i ∈ s, w i * t i ^ 4) * (1 + Real.sqrt (ypur q)
        * ((Real.exp c - 1) / (1 - Real.exp c * Real.sqrt (ypur q))))) ^ 2
        * (1 + ypur q ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hδ2.le]
  have hLR : (∑ i ∈ s, w i * t i ^ 2) * Real.sqrt (∑ i ∈ s, t i ^ 4)
      ≤ (∑ i ∈ s, w i * t i ^ 4) * (1 + Real.sqrt (ypur q)
        * ((Real.exp c - 1) / (1 - Real.exp c * Real.sqrt (ypur q))))
        * Real.sqrt (1 + ypur q ^ 2) :=
    fe_le_of_sq_le_sq _ _ (mul_nonneg (mul_nonneg pU4.le h1σY.le) hsδ.le)
      (by rw [hL2, hR2]; exact core)
  have hlog := Real.log_le_log (mul_pos pU2 hsP4) hLR
  rw [Real.log_mul pU2.ne' hsP4.ne', Real.log_mul (mul_pos pU4 h1σY).ne' hsδ.ne',
    Real.log_mul pU4.ne' h1σY.ne', Real.log_sqrt pP4.le, Real.log_sqrt hδ2.le] at hlog
  linarith

end YM3
