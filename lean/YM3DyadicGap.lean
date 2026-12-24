import Mathlib
import LongTable.P_my0km8yr_cqdzf0
import LongTable.P_my0kr6xx_4jxf0x
import LongTable.P_my0l5y6k_kr9jxv

/-!
# YM3 H4, file 5: moments satisfy `Purity`; the gap along the dyadic sequence

STATUS when posted: NOT YET BUILT BY ANYONE (the author had no local Lean toolchain).
One author, not checked.  Imports files 1, 2, 4 (posts my0km8yr-cqdzf0, my0kr6xx-4jxf0x,
my0l5y6k-kr9jxv), all unbuilt at the time of posting.

`purity_of_moments`: for a finite family `μ i ≥ 0` with one positive member,
`g n = log ∑ i, μ i ^ n` satisfies `Purity`.  This is the link between file 1 (Fact B for
finite sums) and the hypothesis of the doubling step in files 2 and 4.

`dyadic_gap`: the end of the chain, in finite-spectrum form.  `F a b c` stands for `log Z` of
the torus `(a L, b L)` at time `c T`.  Hypotheses: `Purity` of `F` in each argument; seed
`8 F(1,1,1) - F(2,2,2) ≤ 1/25`; and, for the one size `2^(j+1)` under consideration, the time
direction is given by a finite family `X i ≥ 0` (think `X i = exp (-T E_i)`), i.e.
`F(2^(j+1), 2^(j+1), 2^j) = log ∑ X i ^ (2^j)` and the same with `2^(j+1)`.
Conclusion: `X i1 ≤ (4/5) X i0` for a largest `X i0` and any other `i1`, i.e.
`exp (-T (E_1 - E_0)) ≤ 4/5`, a gap `≥ log (5/4) / T`, uniformly in `j`.

NOT formalised: that a gauge theory satisfies these hypotheses (positivity of the transfer
operators in the three directions, infinite spectra, the Trotter limit).
-/

namespace YM3

open Finset

variable {ι : Type*}

/-- A moment sum with one positive `μ` is positive. -/
theorem moment_pos (s : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (i0 : ι) (hi0 : i0 ∈ s) (h0 : 0 < μ i0) (n : ℕ) : 0 < ∑ i ∈ s, μ i ^ n := by
  have h : μ i0 ^ n ≤ ∑ i ∈ s, μ i ^ n :=
    Finset.single_le_sum (f := fun i => μ i ^ n) (fun i hi => pow_nonneg (hμ i hi) n) hi0
  exact lt_of_lt_of_le (pow_pos h0 n) h

/-- **Moments satisfy `Purity`.** -/
theorem purity_of_moments (s : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (i0 : ι) (hi0 : i0 ∈ s) (h0 : 0 < μ i0) :
    Purity (fun n => Real.log (∑ i ∈ s, μ i ^ n)) := by
  constructor
  · intro n m _ hm
    subst hm
    have h : 0 ≤ 2 * Real.log (∑ i ∈ s, μ i ^ n) - Real.log (∑ i ∈ s, (μ i ^ n) ^ 2) :=
      defect_nonneg s (fun i => μ i ^ n) (fun i hi => pow_nonneg (hμ i hi) n)
        (moment_pos s μ hμ i0 hi0 h0 n)
    have e : ∑ i ∈ s, (μ i ^ n) ^ 2 = ∑ i ∈ s, μ i ^ (2 * n) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [e] at h
    exact h
  · intro n m k _ hm hk
    subst hm
    subst hk
    have h : 1 - Real.exp (-(2 * Real.log (∑ i ∈ s, (μ i ^ n) ^ 2)
          - Real.log (∑ i ∈ s, (μ i ^ n) ^ 4)))
        ≤ (1 / 2) * (Real.exp (2 * Real.log (∑ i ∈ s, μ i ^ n)
          - Real.log (∑ i ∈ s, (μ i ^ n) ^ 2)) - 1) ^ 2 :=
      factB s (fun i => μ i ^ n) (fun i hi => pow_nonneg (hμ i hi) n)
        (moment_pos s μ hμ i0 hi0 h0 n)
    have e2 : ∑ i ∈ s, (μ i ^ n) ^ 2 = ∑ i ∈ s, μ i ^ (2 * n) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    have e4 : ∑ i ∈ s, (μ i ^ n) ^ 4 = ∑ i ∈ s, μ i ^ (2 * (2 * n)) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [e2, e4] at h
    exact h

/-- If `0 ≤ Δ`, `20 Δ ≤ q ≤ 4/5` then `exp Δ - 1 ≤ q`. -/
theorem exp_sub_one_le (Δ q : ℝ) (h0 : 0 ≤ Δ) (hq : 20 * Δ ≤ q) (hq1 : q ≤ 4 / 5) :
    Real.exp Δ - 1 ≤ q := by
  have h1 : (1 - Δ) * Real.exp Δ ≤ 1 := one_sub_mul_exp_le Δ
  have h2 : 1 ≤ Real.exp Δ := Real.one_le_exp h0
  have h3 : 0 ≤ (Real.exp Δ - 1) * (1 / 25 - Δ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [h1, h3]

/-- From `a^n ≤ b^n (E - 1)` and `E - 1 ≤ (4/5)^n` to `a ≤ (4/5) b`. -/
theorem gap_from_defect (a b E : ℝ) (n : ℕ) (hn : n ≠ 0) (hb : 0 ≤ b)
    (htop : a ^ n ≤ b ^ n * (E - 1)) (hE : E - 1 ≤ (4 / 5 : ℝ) ^ n) : a ≤ (4 / 5) * b := by
  have hbn : 0 ≤ b ^ n := pow_nonneg hb n
  have h1 : b ^ n * (E - 1) ≤ b ^ n * (4 / 5 : ℝ) ^ n := mul_le_mul_of_nonneg_left hE hbn
  have h2 : a ^ n ≤ ((4 / 5) * b) ^ n := by
    rw [mul_pow]
    nlinarith [h1, htop]
  exact le_of_pow_le_pow_left₀ hn (mul_nonneg (by norm_num) hb) h2

/-- **Gap along the dyadic sequence** (finite-spectrum form). -/
theorem dyadic_gap (F : ℕ → ℕ → ℕ → ℝ)
    (h1 : ∀ b c, Purity (fun n => F n b c))
    (h2 : ∀ a c, Purity (fun n => F a n c))
    (h3 : ∀ a b, Purity (fun n => F a b n))
    (hseed : 8 * F 1 1 1 - F 2 2 2 ≤ 1 / 25)
    (j : ℕ) (s : Finset ι) (X : ι → ℝ) (hX : ∀ i ∈ s, 0 ≤ X i)
    (i0 i1 : ι) (hi0 : i0 ∈ s) (hi1 : i1 ∈ s) (hne : i1 ≠ i0)
    (hmax : ∀ i ∈ s, X i ≤ X i0) (hpos : 0 < X i0)
    (hF1 : F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ j) = Real.log (∑ i ∈ s, X i ^ (2 ^ j)))
    (hF2 : F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))
      = Real.log (∑ i ∈ s, X i ^ (2 ^ (j + 1)))) :
    X i1 ≤ (4 / 5) * X i0 := by
  have hn0 : (2 : ℕ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have hn : 1 ≤ 2 ^ j := Nat.pos_of_ne_zero hn0
  have hm : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have hdy : 20 * (8 * F (2 ^ j) (2 ^ j) (2 ^ j)
      - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))) ≤ (4 / 5 : ℝ) ^ (2 ^ j) :=
    dyadic_defects F h1 h2 h3 hseed j
  have hq1 : (4 / 5 : ℝ) ^ (2 ^ j) ≤ 4 / 5 :=
    pow_le_of_le_one (by norm_num) (by norm_num) hn0
  have n1 : 0 ≤ 2 * F (2 ^ j) (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ j) (2 ^ j) :=
    (h1 (2 ^ j) (2 ^ j)).nonneg (2 ^ j) (2 ^ (j + 1)) hn hm
  have n2 : 0 ≤ 2 * F (2 ^ (j + 1)) (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ j) :=
    (h2 (2 ^ (j + 1)) (2 ^ j)).nonneg (2 ^ j) (2 ^ (j + 1)) hn hm
  have n3 : 0 ≤ 2 * F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ j)
      - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1)) :=
    (h3 (2 ^ (j + 1)) (2 ^ (j + 1))).nonneg (2 ^ j) (2 ^ (j + 1)) hn hm
  have hΔ0 : 0 ≤ 8 * F (2 ^ j) (2 ^ j) (2 ^ j)
      - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1)) := by linarith
  have hle : 2 * F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ j)
      - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))
      ≤ 8 * F (2 ^ j) (2 ^ j) (2 ^ j)
        - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1)) := by linarith
  have hE := Real.exp_le_exp.mpr hle
  have hq := exp_sub_one_le _ _ hΔ0 hdy hq1
  have hbd : Real.exp (2 * F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ j)
      - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))) - 1 ≤ (4 / 5 : ℝ) ^ (2 ^ j) := by
    linarith
  have hS : 0 < ∑ i ∈ s, X i ^ (2 ^ j) := moment_pos s X hX i0 hi0 hpos (2 ^ j)
  have htop : X i1 ^ (2 ^ j) ≤ X i0 ^ (2 ^ j)
      * (Real.exp (2 * Real.log (∑ i ∈ s, X i ^ (2 ^ j))
          - Real.log (∑ i ∈ s, (X i ^ (2 ^ j)) ^ 2)) - 1) :=
    top_ratio_le s (fun i => X i ^ (2 ^ j)) (fun i hi => pow_nonneg (hX i hi) _) hS
      i0 i1 hi0 hi1 hne (fun i hi => pow_le_pow_left₀ (hX i hi) (hmax i hi) _)
  have e2 : ∑ i ∈ s, (X i ^ (2 ^ j)) ^ 2 = ∑ i ∈ s, X i ^ (2 ^ (j + 1)) :=
    Finset.sum_congr rfl (fun i _ => by
      first
        | (rw [← pow_mul, pow_succ])
        | ring)
  rw [e2, ← hF1, ← hF2] at htop
  exact gap_from_defect (X i1) (X i0) _ (2 ^ j) hn0 hpos.le htop hbd

end YM3
