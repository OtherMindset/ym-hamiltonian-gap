import Mathlib

/-!
# YM3 H4, file 3: free ends and log-convexity, for finite weighted sums

STATUS when posted: NOT YET BUILT BY ANYONE (the author had no local Lean toolchain).
One author, not checked.

Setting: a finite index set `s`, weights `w i ≥ 0`, and either `t i ≥ 0` (think
`t i = μ_i ^ n`) or `μ i ≥ 0`.  In the application
`Z_f(n) = ∑ w i * μ i ^ n` (free ends: `⟨b, A^n b⟩`) and `Z_p(n) = ∑ μ i ^ n` (ring: `Tr A^n`).

Proved here: the free-end defect `c(n) = log Z_f(n) + (1/2) log Z_p(2n) - log Z_f(2n)` is `≥ 0`;
the algebraic step of the free-end contraction; and `Z_f(n+1)^2 ≤ Z_f(n) Z_f(n+2)`
(log-convexity at consecutive integers).
NOT proved here: the full free-end contraction `c(2n) ≤ C(c(n), q(2n))` (only its algebraic
step `free_end_scalar`), the chord rules for sizes between dyadic ones, and everything about
operators and limits.
-/

namespace YM3

open Finset

variable {ι : Type*}

/-- `∑ w t² ≤ √(∑ t²) · ∑ w t` for non-negative `w`, `t`. -/
theorem free_end_core (s : Finset ι) (w t : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∀ i ∈ s, 0 ≤ t i) :
    ∑ i ∈ s, w i * t i ^ 2 ≤ Real.sqrt (∑ i ∈ s, t i ^ 2) * ∑ i ∈ s, w i * t i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h1 : t i ^ 2 ≤ ∑ k ∈ s, t k ^ 2 :=
    Finset.single_le_sum (f := fun k => t k ^ 2) (fun k _ => sq_nonneg (t k)) hi
  have h2 : t i ≤ Real.sqrt (∑ k ∈ s, t k ^ 2) := Real.le_sqrt_of_sq_le h1
  have h3 : 0 ≤ w i * t i := mul_nonneg (hw i hi) (ht i hi)
  have h4 : t i * (w i * t i) ≤ Real.sqrt (∑ k ∈ s, t k ^ 2) * (w i * t i) :=
    mul_le_mul_of_nonneg_right h2 h3
  nlinarith [h4]

/-- **Free-end defect is non-negative**:
`0 ≤ log (∑ w t) + (1/2) log (∑ t²) - log (∑ w t²)`. -/
theorem free_end_defect_nonneg (s : Finset ι) (w t : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∀ i ∈ s, 0 ≤ t i) (hU : 0 < ∑ i ∈ s, w i * t i)
    (hV : 0 < ∑ i ∈ s, w i * t i ^ 2) :
    0 ≤ Real.log (∑ i ∈ s, w i * t i) + (1 / 2) * Real.log (∑ i ∈ s, t i ^ 2)
        - Real.log (∑ i ∈ s, w i * t i ^ 2) := by
  have hcore : ∑ i ∈ s, w i * t i ^ 2
      ≤ Real.sqrt (∑ i ∈ s, t i ^ 2) * ∑ i ∈ s, w i * t i := free_end_core s w t hw ht
  have hP : 0 ≤ ∑ i ∈ s, t i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (t i))
  have hsq : 0 < Real.sqrt (∑ i ∈ s, t i ^ 2) := by
    by_contra h
    have h0 : Real.sqrt (∑ i ∈ s, t i ^ 2) ≤ 0 := not_lt.mp h
    have h5 : Real.sqrt (∑ i ∈ s, t i ^ 2) * ∑ i ∈ s, w i * t i ≤ 0 := by
      nlinarith [mul_nonneg (neg_nonneg.mpr h0) hU.le]
    linarith
  have h1 : Real.log (∑ i ∈ s, w i * t i ^ 2)
      ≤ Real.log (Real.sqrt (∑ i ∈ s, t i ^ 2) * ∑ i ∈ s, w i * t i) :=
    Real.log_le_log hV hcore
  rw [Real.log_mul hsq.ne' hU.ne', Real.log_sqrt hP] at h1
  linarith

/-- **Algebraic step of the free-end contraction.**  Think `a = ε_n`, `b = ε_{2n}`,
`σ = √δ`, `E = exp (c(n))`:  from `b ≤ σ a` and `1 + a ≤ E (1 + b)` with `E σ < 1`,
`a ≤ (E - 1)/(1 - E σ)` and `b ≤ σ (E - 1)/(1 - E σ)`. -/
theorem free_end_scalar (a b σ E : ℝ) (hσ : 0 ≤ σ) (hb : b ≤ σ * a)
    (hE : 1 + a ≤ E * (1 + b)) (hE1 : 1 ≤ E) (hdom : E * σ < 1) :
    a ≤ (E - 1) / (1 - E * σ) ∧ b ≤ σ * ((E - 1) / (1 - E * σ)) := by
  have hden : 0 < 1 - E * σ := by linarith
  have h1 : E * b ≤ E * (σ * a) := mul_le_mul_of_nonneg_left hb (by linarith)
  have h2 : a * (1 - E * σ) ≤ E - 1 := by nlinarith [h1, hE]
  have h3 : a ≤ (E - 1) / (1 - E * σ) := (le_div_iff₀ hden).mpr h2
  exact ⟨h3, le_trans hb (mul_le_mul_of_nonneg_left h3 hσ)⟩

/-- **Log-convexity at consecutive integers** (Cauchy–Schwarz):
`(∑ w μ^(n+1))² ≤ (∑ w μ^n) (∑ w μ^(n+2))`. -/
theorem moment_sq_le (s : Finset ι) (w μ : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (n : ℕ) :
    (∑ i ∈ s, w i * μ i ^ (n + 1)) ^ 2
      ≤ (∑ i ∈ s, w i * μ i ^ n) * ∑ i ∈ s, w i * μ i ^ (n + 2) := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i hi => ?_) (fun i hi => ?_)
    (fun i hi => ?_)
  · exact mul_nonneg (hw i hi) (pow_nonneg (hμ i hi) n)
  · exact mul_nonneg (hw i hi) (pow_nonneg (hμ i hi) (n + 2))
  · have h : (w i * μ i ^ (n + 1)) ^ 2 = w i * μ i ^ n * (w i * μ i ^ (n + 2)) := by ring
    exact h.le

/-- The same in logarithmic form: `2 log Z(n+1) ≤ log Z(n) + log Z(n+2)`. -/
theorem moment_log_midpoint (s : Finset ι) (w μ : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (n : ℕ)
    (h0 : 0 < ∑ i ∈ s, w i * μ i ^ n) (h1 : 0 < ∑ i ∈ s, w i * μ i ^ (n + 1))
    (h2 : 0 < ∑ i ∈ s, w i * μ i ^ (n + 2)) :
    2 * Real.log (∑ i ∈ s, w i * μ i ^ (n + 1))
      ≤ Real.log (∑ i ∈ s, w i * μ i ^ n) + Real.log (∑ i ∈ s, w i * μ i ^ (n + 2)) := by
  have h := moment_sq_le s w μ hw hμ n
  have hle : (∑ i ∈ s, w i * μ i ^ (n + 1)) * (∑ i ∈ s, w i * μ i ^ (n + 1))
      ≤ (∑ i ∈ s, w i * μ i ^ n) * ∑ i ∈ s, w i * μ i ^ (n + 2) := by nlinarith [h]
  have h3 := Real.log_le_log (mul_pos h1 h1) hle
  rw [Real.log_mul h1.ne' h1.ne', Real.log_mul h0.ne' h2.ne'] at h3
  linarith

end YM3
