import Mathlib

/-!
# YM3 H4, file 11: intermediate sizes (Lemma A) and the energy form of the gap

STATUS when posted: NOT YET BUILT BY ANYONE (the author had no local Lean toolchain).
One author, not checked.  Imports only Mathlib.

Source: Lemma A of post my0amcip-efeyq6 (from dyadic tori to all large tori).
For a finite family `μ i ≥ 0` with a largest member `μ i0 > 0` put
`ℓ(n) = log (∑ μ i ^ n) - n log (μ i0)` (`ell`).  Then `ℓ(n) ≥ 0` and `ℓ` is non-increasing.

`lemmaA`: two cross-sections, given by families `μ` (box `(·, b, c)`) and `ν` (the same box
with side `i` doubled).  With `D(a) = 2 log ∑ μ^a - log ∑ ν^a` (the defect in direction `i`
at length `a` of direction 1) and `D₁'(a) = 2 log ∑ ν^a - log ∑ ν^(2a)` (the direction-1
defect of the doubled box): for all natural `a`, `k`
`a · D(a + k) ≤ (a + k) · (D(a) + D₁'(a))`,
which is `D_i(a') ≤ (a'/a) [D_i(a) + D_1(2_i(a,b,c))]` for `a ≤ a'`.

`gap_energy_form`: `exp (-T E1) ≤ r exp (-T E0)` with `r > 0` gives `T (E1 - E0) ≥ -log r`.
With the conclusions `X i1 ≤ (4/5) X i0` of files 5 and 9 and `X = exp (-T E)`:
`T · gap ≥ log (5/4)`.

NOT formalised: that the two cross-sections of a gauge-theory box are given by such families
(positivity of the transfer operator in direction 1), and the limit to traces.
-/

namespace YM3

open Finset

variable {ι κ : Type*}

/-- `ℓ(n) = log (∑ μ i ^ n) - n log (μ i0)`. -/
noncomputable def ell (s : Finset ι) (μ : ι → ℝ) (i0 : ι) (n : ℕ) : ℝ :=
  Real.log (∑ i ∈ s, μ i ^ n) - (n : ℝ) * Real.log (μ i0)

/-- A moment sum with a positive member is positive (local copy). -/
theorem la_moment_pos (s : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (i0 : ι) (hi0 : i0 ∈ s) (h0 : 0 < μ i0) (n : ℕ) : 0 < ∑ i ∈ s, μ i ^ n := by
  have h : μ i0 ^ n ≤ ∑ i ∈ s, μ i ^ n :=
    Finset.single_le_sum (f := fun i => μ i ^ n) (fun i hi => pow_nonneg (hμ i hi) n) hi0
  exact lt_of_lt_of_le (pow_pos h0 n) h

/-- `ℓ(n) ≥ 0`. -/
theorem ell_nonneg (s : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (i0 : ι) (hi0 : i0 ∈ s) (h0 : 0 < μ i0) (n : ℕ) : 0 ≤ ell s μ i0 n := by
  have h : μ i0 ^ n ≤ ∑ i ∈ s, μ i ^ n :=
    Finset.single_le_sum (f := fun i => μ i ^ n) (fun i hi => pow_nonneg (hμ i hi) n) hi0
  have h1 : Real.log (μ i0 ^ n) ≤ Real.log (∑ i ∈ s, μ i ^ n) :=
    Real.log_le_log (pow_pos h0 n) h
  rw [Real.log_pow] at h1
  unfold ell
  linarith

/-- `Z(n+1) ≤ μ_top · Z(n)`. -/
theorem sum_pow_succ_le (s : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (i0 : ι) (hmax : ∀ i ∈ s, μ i ≤ μ i0) (n : ℕ) :
    ∑ i ∈ s, μ i ^ (n + 1) ≤ μ i0 * ∑ i ∈ s, μ i ^ n := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h1 : 0 ≤ μ i ^ n := pow_nonneg (hμ i hi) n
  have h2 : μ i ^ n * μ i ≤ μ i ^ n * μ i0 := mul_le_mul_of_nonneg_left (hmax i hi) h1
  have e : μ i ^ (n + 1) = μ i ^ n * μ i := by
    first
      | exact pow_succ (μ i) n
      | ring
  rw [e]
  nlinarith [h2]

/-- `ℓ(n+1) ≤ ℓ(n)`. -/
theorem ell_succ_le (s : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (i0 : ι) (hi0 : i0 ∈ s) (hmax : ∀ i ∈ s, μ i ≤ μ i0) (h0 : 0 < μ i0) (n : ℕ) :
    ell s μ i0 (n + 1) ≤ ell s μ i0 n := by
  have hZ : 0 < ∑ i ∈ s, μ i ^ n := la_moment_pos s μ hμ i0 hi0 h0 n
  have hZ1 : 0 < ∑ i ∈ s, μ i ^ (n + 1) := la_moment_pos s μ hμ i0 hi0 h0 (n + 1)
  have h : ∑ i ∈ s, μ i ^ (n + 1) ≤ μ i0 * ∑ i ∈ s, μ i ^ n :=
    sum_pow_succ_le s μ hμ i0 hmax n
  have h1 : Real.log (∑ i ∈ s, μ i ^ (n + 1)) ≤ Real.log (μ i0 * ∑ i ∈ s, μ i ^ n) :=
    Real.log_le_log hZ1 h
  rw [Real.log_mul h0.ne' hZ.ne'] at h1
  have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
    first
      | exact Nat.cast_succ n
      | push_cast
      | simp
  unfold ell
  rw [hc]
  nlinarith [h1]

/-- `ℓ` is non-increasing. -/
theorem ell_antitone (s : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (i0 : ι) (hi0 : i0 ∈ s) (hmax : ∀ i ∈ s, μ i ≤ μ i0) (h0 : 0 < μ i0) :
    ∀ n k : ℕ, ell s μ i0 (n + k) ≤ ell s μ i0 n := by
  intro n k
  induction k with
  | zero =>
    first
      | exact le_refl _
      | simp
  | succ k ih =>
    have h := ell_succ_le s μ hμ i0 hi0 hmax h0 (n + k)
    show ell s μ i0 (n + k + 1) ≤ ell s μ i0 n
    exact le_trans h ih

/-- **Lemma A (intermediate sizes).** -/
theorem lemmaA (s : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (i0 : ι) (hi0 : i0 ∈ s) (hmaxμ : ∀ i ∈ s, μ i ≤ μ i0) (h0 : 0 < μ i0)
    (t : Finset κ) (ν : κ → ℝ) (hν : ∀ j ∈ t, 0 ≤ ν j)
    (j0 : κ) (hj0 : j0 ∈ t) (hmaxν : ∀ j ∈ t, ν j ≤ ν j0) (g0 : 0 < ν j0) (a k : ℕ) :
    (a : ℝ) * (2 * Real.log (∑ i ∈ s, μ i ^ (a + k)) - Real.log (∑ j ∈ t, ν j ^ (a + k)))
      ≤ ((a : ℝ) + (k : ℝ))
        * ((2 * Real.log (∑ i ∈ s, μ i ^ a) - Real.log (∑ j ∈ t, ν j ^ a))
          + (2 * Real.log (∑ j ∈ t, ν j ^ a) - Real.log (∑ j ∈ t, ν j ^ (a + a)))) := by
  have l1 : ell s μ i0 (a + k) ≤ ell s μ i0 a := ell_antitone s μ hμ i0 hi0 hmaxμ h0 a k
  have l2 : 0 ≤ ell s μ i0 a := ell_nonneg s μ hμ i0 hi0 h0 a
  have l3 : 0 ≤ ell t ν j0 (a + k) := ell_nonneg t ν hν j0 hj0 g0 (a + k)
  have l4 : ell t ν j0 (a + a) ≤ ell t ν j0 a := ell_antitone t ν hν j0 hj0 hmaxν g0 a a
  unfold ell at l1 l2 l3 l4
  push_cast at l1 l3 l4
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left l1 ha, mul_nonneg ha l3,
    mul_le_mul_of_nonneg_left l4 (add_nonneg ha hk), mul_nonneg hk l2]

/-- **Energy form of the gap.** -/
theorem gap_energy_form (T E0 E1 r : ℝ) (hr : 0 < r)
    (h : Real.exp (-(T * E1)) ≤ r * Real.exp (-(T * E0))) :
    -Real.log r ≤ T * (E1 - E0) := by
  have h1 : Real.exp (-(T * E1)) ≤ Real.exp (Real.log r + -(T * E0)) := by
    rw [Real.exp_add, Real.exp_log hr]
    exact h
  have h2 : -(T * E1) ≤ Real.log r + -(T * E0) := Real.exp_le_exp.mp h1
  nlinarith [h2]

end YM3
