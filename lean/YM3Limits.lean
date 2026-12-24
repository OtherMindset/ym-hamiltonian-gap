import Mathlib
import LongTable.P_my0km8yr_cqdzf0
import LongTable.P_my0kr6xx_4jxf0x
import LongTable.P_my0l5y6k_kr9jxv
import LongTable.P_my0lc295_rylnu3

/-!
# YM3 H4, file 9: limits.  Infinite spectra and pointwise limits of partition functions

STATUS when posted: NOT YET BUILT BY ANYONE (the author had no local Lean toolchain).
One author, not checked.  Imports files 1, 2, 4, 5 (posts my0km8yr-cqdzf0 [built by the
runner], my0kr6xx-4jxf0x, my0l5y6k-kr9jxv, my0lc295-rylnu3 [unbuilt at the time of posting]).

Files 1 to 8 are about finite sums.  The partition functions of the doubling lemma are traces
(infinite sums) and limits of time-discretised traces.  This file removes the first restriction
and gives the tool for the second.

`Purity.of_tendsto` : `Purity` is closed under pointwise limits (at every `n ≥ 1`).
`purity_of_series`  : if `μ i ≥ 0` (`i : ℕ`), `μ 0 > 0` and for each `n ≥ 1` the partial sums
  `∑_{i<K} μ i ^ n` converge to `Z n`, then `n ↦ log (Z n)` satisfies `Purity`.
`top_ratio_le_series` : the gap step for an infinite family: if `x i ≥ 0`, `x i ≤ x 0`,
  `x 0 > 0`, and the partial sums of `x` and of `x²` converge to `S1`, `S2`, then for `j ≠ 0`
  `x j ≤ x 0 (exp (2 log S1 - log S2) - 1)`.
`dyadic_gap_series` : `YM3.dyadic_gap` of file 5 with an infinite family `X i` in the time
  direction.

Convergence of partial sums over `Finset.range K` is stated directly with `Filter.Tendsto`;
for non-negative terms this is the usual sum of the series.
NOT formalised: that a gauge theory satisfies the hypotheses (positivity of the transfer
operators, trace class, the Trotter limit as a pointwise limit).
-/

namespace YM3

open Filter Topology

/-- **`Purity` is closed under pointwise limits.** -/
theorem Purity.of_tendsto (g : ℕ → ℕ → ℝ) (G : ℕ → ℝ) (hg : ∀ K, Purity (g K))
    (hlim : ∀ n, 1 ≤ n → Tendsto (fun K => g K n) atTop (𝓝 (G n))) : Purity G := by
  constructor
  · intro n m hn hm
    have hm1 : 1 ≤ m := by omega
    have t : Tendsto (fun K => 2 * g K n - g K m) atTop (𝓝 (2 * G n - G m)) :=
      ((hlim n hn).const_mul 2).sub (hlim m hm1)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds t
      (fun K => (hg K).nonneg n m hn hm)
  · intro n m k hn hm hk
    have hm1 : 1 ≤ m := by omega
    have hk1 : 1 ≤ k := by omega
    have t1 : Tendsto (fun K => 2 * g K m - g K k) atTop (𝓝 (2 * G m - G k)) :=
      ((hlim m hm1).const_mul 2).sub (hlim k hk1)
    have t2 : Tendsto (fun K => 2 * g K n - g K m) atTop (𝓝 (2 * G n - G m)) :=
      ((hlim n hn).const_mul 2).sub (hlim m hm1)
    have e1 : Tendsto (fun K => Real.exp (-(2 * g K m - g K k))) atTop
        (𝓝 (Real.exp (-(2 * G m - G k)))) :=
      (Real.continuous_exp.tendsto _).comp t1.neg
    have e2 : Tendsto (fun K => Real.exp (2 * g K n - g K m)) atTop
        (𝓝 (Real.exp (2 * G n - G m))) :=
      (Real.continuous_exp.tendsto _).comp t2
    have L : Tendsto (fun K => 1 - Real.exp (-(2 * g K m - g K k))) atTop
        (𝓝 (1 - Real.exp (-(2 * G m - G k)))) :=
      tendsto_const_nhds.sub e1
    have R : Tendsto (fun K => (1 / 2) * (Real.exp (2 * g K n - g K m) - 1) ^ 2) atTop
        (𝓝 ((1 / 2) * (Real.exp (2 * G n - G m) - 1) ^ 2)) :=
      ((e2.sub tendsto_const_nhds).pow 2).const_mul (1 / 2)
    exact le_of_tendsto_of_tendsto' L R (fun K => (hg K).contract n m k hn hm hk)

/-- **Infinite spectra satisfy `Purity`.** -/
theorem purity_of_series (μ : ℕ → ℝ) (hμ : ∀ i, 0 ≤ μ i) (h0 : 0 < μ 0) (Z : ℕ → ℝ)
    (hZ : ∀ n, 1 ≤ n →
      Tendsto (fun K => ∑ i ∈ Finset.range K, μ i ^ n) atTop (𝓝 (Z n))) :
    Purity (fun n => Real.log (Z n)) := by
  have hT : ∀ n, 1 ≤ n →
      Tendsto (fun K => ∑ i ∈ Finset.range (K + 1), μ i ^ n) atTop (𝓝 (Z n)) :=
    fun n hn => (hZ n hn).comp (tendsto_add_atTop_nat 1)
  have hZpos : ∀ n, 1 ≤ n → 0 < Z n := by
    intro n hn
    have hle : μ 0 ^ n ≤ Z n :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (hT n hn) (fun K =>
        Finset.single_le_sum (f := fun i => μ i ^ n) (fun i _ => pow_nonneg (hμ i) n)
          (Finset.mem_range.mpr (Nat.succ_pos K)))
    exact lt_of_lt_of_le (pow_pos h0 n) hle
  refine Purity.of_tendsto (fun K n => Real.log (∑ i ∈ Finset.range (K + 1), μ i ^ n))
    (fun n => Real.log (Z n)) (fun K => ?_) (fun n hn => ?_)
  · exact purity_of_moments (Finset.range (K + 1)) μ (fun i _ => hμ i) 0
      (Finset.mem_range.mpr (Nat.succ_pos K)) h0
  · exact (Real.continuousAt_log (hZpos n hn).ne').tendsto.comp (hT n hn)

/-- Division-free gap step for an infinite family. -/
theorem second_le_series (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (hmax : ∀ i, x i ≤ x 0)
    (j : ℕ) (hj : j ≠ 0) (S1 S2 : ℝ)
    (h1 : Tendsto (fun K => ∑ i ∈ Finset.range K, x i) atTop (𝓝 S1))
    (h2 : Tendsto (fun K => ∑ i ∈ Finset.range K, x i ^ 2) atTop (𝓝 S2)) :
    x j * S2 ≤ x 0 * (S1 ^ 2 - S2) := by
  have T1 : Tendsto (fun K => ∑ i ∈ Finset.range (K + (j + 1)), x i) atTop (𝓝 S1) :=
    h1.comp (tendsto_add_atTop_nat (j + 1))
  have T2 : Tendsto (fun K => ∑ i ∈ Finset.range (K + (j + 1)), x i ^ 2) atTop (𝓝 S2) :=
    h2.comp (tendsto_add_atTop_nat (j + 1))
  have A : Tendsto (fun K => x j * ∑ i ∈ Finset.range (K + (j + 1)), x i ^ 2) atTop
      (𝓝 (x j * S2)) :=
    T2.const_mul (x j)
  have B : Tendsto (fun K => x 0 * ((∑ i ∈ Finset.range (K + (j + 1)), x i) ^ 2
      - ∑ i ∈ Finset.range (K + (j + 1)), x i ^ 2)) atTop (𝓝 (x 0 * (S1 ^ 2 - S2))) :=
    ((T1.pow 2).sub T2).const_mul (x 0)
  refine le_of_tendsto_of_tendsto' A B (fun K => ?_)
  exact second_le (Finset.range (K + (j + 1))) x (fun i _ => hx i) 0 j
    (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hj
    (fun i _ => hmax i)

/-- **Gap step for an infinite family.** -/
theorem top_ratio_le_series (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (hmax : ∀ i, x i ≤ x 0)
    (h0 : 0 < x 0) (j : ℕ) (hj : j ≠ 0) (S1 S2 : ℝ)
    (h1 : Tendsto (fun K => ∑ i ∈ Finset.range K, x i) atTop (𝓝 S1))
    (h2 : Tendsto (fun K => ∑ i ∈ Finset.range K, x i ^ 2) atTop (𝓝 S2)) :
    x j ≤ x 0 * (Real.exp (2 * Real.log S1 - Real.log S2) - 1) := by
  have T1 : Tendsto (fun K => ∑ i ∈ Finset.range (K + 1), x i) atTop (𝓝 S1) :=
    h1.comp (tendsto_add_atTop_nat 1)
  have T2 : Tendsto (fun K => ∑ i ∈ Finset.range (K + 1), x i ^ 2) atTop (𝓝 S2) :=
    h2.comp (tendsto_add_atTop_nat 1)
  have hle1 : x 0 ≤ S1 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds T1 (fun K =>
      Finset.single_le_sum (f := x) (fun i _ => hx i)
        (Finset.mem_range.mpr (Nat.succ_pos K)))
  have hle2 : x 0 ^ 2 ≤ S2 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds T2 (fun K =>
      Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i))
        (Finset.mem_range.mpr (Nat.succ_pos K)))
  have hS1 : 0 < S1 := lt_of_lt_of_le h0 hle1
  have hS2 : 0 < S2 := lt_of_lt_of_le (pow_pos h0 2) hle2
  exact gap_aux (x j) (x 0) _ S1 S2 hS2 (exp_defect_mul S1 S2 hS1 hS2)
    (second_le_series x hx hmax j hj S1 S2 h1 h2)

/-- The time defect on the torus of side `2^(j+1)` at time `2^j`, from the seed. -/
theorem dyadic_time_defect (F : ℕ → ℕ → ℕ → ℝ)
    (h1 : ∀ b c, Purity (fun n => F n b c))
    (h2 : ∀ a c, Purity (fun n => F a n c))
    (h3 : ∀ a b, Purity (fun n => F a b n))
    (hseed : 8 * F 1 1 1 - F 2 2 2 ≤ 1 / 25) (j : ℕ) :
    Real.exp (2 * F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ j)
      - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))) - 1 ≤ (4 / 5 : ℝ) ^ (2 ^ j) := by
  have hn0 : (2 : ℕ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have hn : 1 ≤ 2 ^ j := by
    first
      | exact Nat.one_le_iff_ne_zero.mpr hn0
      | exact Nat.pos_of_ne_zero hn0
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
  linarith

/-- **Gap along the dyadic sequence, infinite spectrum in the time direction.** -/
theorem dyadic_gap_series (F : ℕ → ℕ → ℕ → ℝ)
    (h1 : ∀ b c, Purity (fun n => F n b c))
    (h2 : ∀ a c, Purity (fun n => F a n c))
    (h3 : ∀ a b, Purity (fun n => F a b n))
    (hseed : 8 * F 1 1 1 - F 2 2 2 ≤ 1 / 25)
    (j : ℕ) (X : ℕ → ℝ) (hX : ∀ i, 0 ≤ X i) (hmax : ∀ i, X i ≤ X 0) (hpos : 0 < X 0)
    (i1 : ℕ) (hi1 : i1 ≠ 0) (Z1 Z2 : ℝ)
    (hZ1 : Tendsto (fun K => ∑ i ∈ Finset.range K, X i ^ (2 ^ j)) atTop (𝓝 Z1))
    (hZ2 : Tendsto (fun K => ∑ i ∈ Finset.range K, X i ^ (2 ^ (j + 1))) atTop (𝓝 Z2))
    (hF1 : F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ j) = Real.log Z1)
    (hF2 : F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1)) = Real.log Z2) :
    X i1 ≤ (4 / 5) * X 0 := by
  have hn0 : (2 : ℕ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have hbd := dyadic_time_defect F h1 h2 h3 hseed j
  have e : (fun K => ∑ i ∈ Finset.range K, (X i ^ (2 ^ j)) ^ 2)
      = (fun K => ∑ i ∈ Finset.range K, X i ^ (2 ^ (j + 1))) := by
    funext K
    exact Finset.sum_congr rfl (fun i _ => by
      first
        | (rw [← pow_mul, pow_succ])
        | ring)
  have hZ2' : Tendsto (fun K => ∑ i ∈ Finset.range K, (X i ^ (2 ^ j)) ^ 2) atTop (𝓝 Z2) := by
    rw [e]
    exact hZ2
  have htop : X i1 ^ (2 ^ j)
      ≤ X 0 ^ (2 ^ j) * (Real.exp (2 * Real.log Z1 - Real.log Z2) - 1) :=
    top_ratio_le_series (fun i => X i ^ (2 ^ j)) (fun i => pow_nonneg (hX i) _)
      (fun i => pow_le_pow_left₀ (hX i) (hmax i) _) (pow_pos hpos _) i1 hi1 Z1 Z2 hZ1 hZ2'
  rw [← hF1, ← hF2] at htop
  exact gap_from_defect (X i1) (X 0) _ (2 ^ j) hn0 hpos.le htop hbd

end YM3
