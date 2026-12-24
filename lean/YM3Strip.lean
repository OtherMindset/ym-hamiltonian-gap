import Mathlib
import LongTable.P_my0km8yr_cqdzf0
import LongTable.P_my0kr6xx_4jxf0x
import LongTable.P_my0l5y6k_kr9jxv
import LongTable.P_my0lc295_rylnu3

/-!
# YM3 H4, file 10: the two-direction (strip / ring) doubling step

STATUS when posted: NOT YET BUILT BY ANYONE (the author had no local Lean toolchain).
One author, not checked.  Imports files 1, 2, 4 (built by the runner) and 5 (unbuilt at the
time of posting).

Source: the cylinder lemma of post my044gh8-j5ugw8 (rings of a strip: periodic in direction 1,
free in direction 2, time as second doubling direction).  `F a c` stands for `log Z` of the
ring of `a L` cells at time `c T`; `Δ₂ = 4 F(n,n) - F(2n,2n)`;
`G₂(ε) = 2 f(ε) + f(2ε + f(ε))` with the `f = fpur` of file 2.

Proved: the doubling step at any scale (`doubling_step_2d_at`); an explicit threshold
(`G2map_le_quadratic`: for `0 ≤ ε ≤ 1/8`, `G₂(ε) ≤ 6 ε²`; the paper's sharp threshold is
`0.1996`, so seeds in `(0.125, 0.1996]` are NOT covered); the decay `6 Δ_j ≤ (3/4)^(2^j)`
(`dyadic_defects_2d`); and the gap in finite-spectrum form (`dyadic_gap_2d`):
`X i1 ≤ (3/4) X i0`, i.e. `exp (-T gap) ≤ 3/4` on every ring of `2^(j+1) L` cells.
`quad_decay` is the general recursion lemma behind both this file and file 4.
-/

namespace YM3

open Finset

variable {ι : Type*}

/-- `G₂(ε) = 2 f(ε) + f(2ε + f(ε))`. -/
noncomputable def G2map (e : ℝ) : ℝ := 2 * fpur e + fpur (arg2 e)

/-- **Explicit threshold for the strip map.**  For `0 ≤ ε ≤ 1/8` both arguments of `f` are in
its domain and `G₂(ε) ≤ 6 ε²`. -/
theorem G2map_le_quadratic (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 8) :
    (Real.exp ε - 1) ^ 2 < 2 ∧ (Real.exp (arg2 ε) - 1) ^ 2 < 2 ∧ G2map ε ≤ 6 * ε ^ 2 := by
  have hsq : ε ^ 2 ≤ ε / 8 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hsq0 : 0 ≤ ε ^ 2 := sq_nonneg ε
  obtain ⟨hd1, hf1⟩ := fpur_quad ε (1 / 8) (2 / 3) h0 h1
    (by norm_num) (by norm_num) (by norm_num)
  have hf1n : 0 ≤ fpur ε := fpur_nonneg ε hd1
  have hA2 : arg2 ε = 2 * ε + fpur ε := rfl
  have hA2n : 0 ≤ arg2 ε := by linarith
  have hA2le : arg2 ε ≤ (25 / 12) * ε := by linarith
  have hA2d : arg2 ε ≤ 27 / 100 := by linarith
  obtain ⟨hd2, hf2⟩ := fpur_quad (arg2 ε) (27 / 100) (51 / 50) hA2n hA2d
    (by norm_num) (by norm_num) (by norm_num)
  have hA2sq : arg2 ε ^ 2 ≤ ((25 / 12) * ε) ^ 2 :=
    sq_le_sq_of_le (arg2 ε) ((25 / 12) * ε) hA2n hA2le
  have hf2' : fpur (arg2 ε) ≤ (9 / 2) * ε ^ 2 := by nlinarith [hf2, hA2sq, hsq0]
  have hG : G2map ε = 2 * fpur ε + fpur (arg2 ε) := rfl
  refine ⟨hd1, hd2, ?_⟩
  linarith

/-- Non-negativity of the strip seed at any scale. -/
theorem seed_nonneg_2d_at (F : ℕ → ℕ → ℝ)
    (h1 : ∀ c, Purity (fun x => F x c)) (h2 : ∀ a, Purity (fun x => F a x))
    (n m : ℕ) (hn : 1 ≤ n) (hm : m = 2 * n) :
    0 ≤ 4 * F n n - F m m := by
  have p1 : 0 ≤ 2 * F n n - F m n := (h1 n).nonneg n m hn hm
  have p2 : 0 ≤ 2 * F m n - F m m := (h2 m).nonneg n m hn hm
  linarith

/-- **Two-direction doubling step at any scale** `n → m = 2n → k = 4n`. -/
theorem doubling_step_2d_at (F : ℕ → ℕ → ℝ)
    (h1 : ∀ c, Purity (fun x => F x c)) (h2 : ∀ a, Purity (fun x => F a x))
    (n m k : ℕ) (hn : 1 ≤ n) (hm : m = 2 * n) (hk : k = 2 * m)
    (ε : ℝ) (hε : ε = 4 * F n n - F m m)
    (hd1 : (Real.exp ε - 1) ^ 2 < 2)
    (hd2 : (Real.exp (arg2 ε) - 1) ^ 2 < 2) :
    4 * F m m - F k k ≤ G2map ε := by
  have hm1 : 1 ≤ m := by omega
  have p1 : 0 ≤ 2 * F n n - F m n := (h1 n).nonneg n m hn hm
  have p3 : 0 ≤ 2 * F n n - F n m := (h2 n).nonneg n m hn hm
  have p4 : 0 ≤ 2 * F n m - F m m := (h1 m).nonneg n m hn hm
  have p5 : 0 ≤ 2 * F m n - F k n := (h1 n).nonneg m k hm1 hk
  have p6 : 0 ≤ 2 * F k n - F k m := (h2 k).nonneg n m hn hm
  have c1 : 1 - Real.exp (-(2 * F m m - F k m))
      ≤ (1 / 2) * (Real.exp (2 * F n m - F m m) - 1) ^ 2 :=
    (h1 m).contract n m k hn hm hk
  have c2 : 1 - Real.exp (-(2 * F k m - F k k))
      ≤ (1 / 2) * (Real.exp (2 * F k n - F k m) - 1) ^ 2 :=
    (h2 k).contract n m k hn hm hk
  have z1 : 2 * F n m - F m m ≤ ε := by linarith
  have z2 : 2 * F m n - F m m ≤ ε := by linarith
  have hA2 : arg2 ε = 2 * ε + fpur ε := rfl
  have hG : G2map ε = 2 * fpur ε + fpur (arg2 ε) := rfl
  have sa : 2 * F m m - F k m ≤ fpur ε :=
    step_le (2 * F n m - F m m) (2 * F m m - F k m) ε p4 z1 hd1 c1
  have hb_arg : 2 * F k n - F k m ≤ arg2 ε := by linarith
  have sb : 2 * F k m - F k k ≤ fpur (arg2 ε) :=
    step_le (2 * F k n - F k m) (2 * F k m - F k k) (arg2 ε) p6 hb_arg hd2 c2
  linarith

/-- **General quadratic decay.**  If `G(ε) ≤ C ε²` on `[0, e0]`, `0 ≤ q ≤ 1`, `q ≤ C e0`,
`Δ k ≥ 0`, `Δ (k+1) ≤ G(Δ k)` whenever `Δ k ≤ e0`, and `C Δ 0 ≤ q`, then
`C Δ k ≤ q^(2^k) ≤ q` for all `k`. -/
theorem quad_decay (Δ : ℕ → ℝ) (G : ℝ → ℝ) (e0 C q : ℝ) (hC : 0 < C) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hqe : q ≤ C * e0)
    (hG : ∀ ε, 0 ≤ ε → ε ≤ e0 → G ε ≤ C * ε ^ 2)
    (hnn : ∀ k, 0 ≤ Δ k) (hstep : ∀ k, Δ k ≤ e0 → Δ (k + 1) ≤ G (Δ k))
    (h0 : C * Δ 0 ≤ q) :
    ∀ k, C * Δ k ≤ q ^ (2 ^ k) ∧ q ^ (2 ^ k) ≤ q := by
  intro k
  induction k with
  | zero =>
    have e0' : q ^ (2 ^ 0) = q := by norm_num
    first
      | (rw [e0']; exact ⟨h0, le_refl _⟩)
      | exact ⟨by simpa using h0, by simp⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hqk0 : 0 ≤ q ^ (2 ^ k) := pow_nonneg hq0 _
    have hle : C * Δ k ≤ C * e0 := by linarith
    have hΔ : Δ k ≤ e0 := by
      first
        | exact le_of_mul_le_mul_left hle hC
        | nlinarith [hle, hC]
    have hGk : G (Δ k) ≤ C * Δ k ^ 2 := hG (Δ k) (hnn k) hΔ
    have hs : Δ (k + 1) ≤ G (Δ k) := hstep k hΔ
    have h4 : q ^ (2 ^ (k + 1)) = (q ^ (2 ^ k)) ^ 2 := by
      first
        | (rw [← pow_mul, pow_succ])
        | ring
    rw [h4]
    have ha : 0 ≤ C * Δ k := mul_nonneg hC.le (hnn k)
    have hsq : (C * Δ k) ^ 2 ≤ (q ^ (2 ^ k)) ^ 2 :=
      sq_le_sq_of_le (C * Δ k) (q ^ (2 ^ k)) ha ih1
    have hmul : C * Δ (k + 1) ≤ C * (C * Δ k ^ 2) :=
      mul_le_mul_of_nonneg_left (le_trans hs hGk) hC.le
    constructor
    · nlinarith [hsq, hmul]
    · nlinarith [mul_nonneg hqk0 (sub_nonneg.mpr ih2), mul_nonneg hqk0 (sub_nonneg.mpr hq1)]

/-- **Strip: decay of the defects along the dyadic sequence.**  Seed
`4 F(1,1) - F(2,2) ≤ 1/8` gives `6 (4 F(2^j,2^j) - F(2^(j+1),2^(j+1))) ≤ (3/4)^(2^j)`. -/
theorem dyadic_defects_2d (F : ℕ → ℕ → ℝ)
    (h1 : ∀ c, Purity (fun x => F x c)) (h2 : ∀ a, Purity (fun x => F a x))
    (hseed : 4 * F 1 1 - F 2 2 ≤ 1 / 8) :
    ∀ j : ℕ, 6 * (4 * F (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1)))
      ≤ (3 / 4 : ℝ) ^ (2 ^ j) := by
  have hpow : ∀ j : ℕ, 1 ≤ 2 ^ j := fun j => by
    first
      | exact Nat.one_le_two_pow
      | exact Nat.one_le_pow _ _ (by norm_num)
  have hdbl : ∀ j : ℕ, 2 ^ (j + 1) = 2 * 2 ^ j := fun j => by ring
  have hnn : ∀ j : ℕ, 0 ≤ 4 * F (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1)) :=
    fun j => seed_nonneg_2d_at F h1 h2 (2 ^ j) (2 ^ (j + 1)) (hpow j) (hdbl j)
  have hstep : ∀ j : ℕ, 4 * F (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1)) ≤ 1 / 8 →
      4 * F (2 ^ (j + 1)) (2 ^ (j + 1)) - F (2 ^ (j + 1 + 1)) (2 ^ (j + 1 + 1))
      ≤ G2map (4 * F (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1))) := by
    intro j hj
    obtain ⟨hd1, hd2, _⟩ := G2map_le_quadratic _ (hnn j) hj
    exact doubling_step_2d_at F h1 h2 (2 ^ j) (2 ^ (j + 1)) (2 ^ (j + 1 + 1)) (hpow j)
      (hdbl j) (hdbl (j + 1)) _ rfl hd1 hd2
  have h0 : 6 * (4 * F (2 ^ 0) (2 ^ 0) - F (2 ^ (0 + 1)) (2 ^ (0 + 1))) ≤ 3 / 4 := by
    have h0' : 4 * F (2 ^ 0) (2 ^ 0) - F (2 ^ (0 + 1)) (2 ^ (0 + 1)) ≤ 1 / 8 := by
      first
        | exact hseed
        | simpa using hseed
    linarith
  intro j
  exact (quad_decay
    (fun j => 4 * F (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1))) G2map (1 / 8) 6 (3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun ε he0 he1 => (G2map_le_quadratic ε he0 he1).2.2) hnn hstep h0 j).1

/-- If `0 ≤ Δ`, `6 Δ ≤ q ≤ 3/4` then `exp Δ - 1 ≤ q`. -/
theorem exp_sub_one_le_2d (Δ q : ℝ) (h0 : 0 ≤ Δ) (hq : 6 * Δ ≤ q) (hq1 : q ≤ 3 / 4) :
    Real.exp Δ - 1 ≤ q := by
  have h1 : (1 - Δ) * Real.exp Δ ≤ 1 := one_sub_mul_exp_le Δ
  have h2 : 1 ≤ Real.exp Δ := Real.one_le_exp h0
  have h3 : 0 ≤ (Real.exp Δ - 1) * (1 / 8 - Δ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [h1, h3]

/-- From `a^n ≤ b^n (E - 1)` and `E - 1 ≤ r^n` (`r ≥ 0`, `n ≠ 0`, `b ≥ 0`) to `a ≤ r b`. -/
theorem gap_from_defect_gen (a b E r : ℝ) (n : ℕ) (hn : n ≠ 0) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (htop : a ^ n ≤ b ^ n * (E - 1)) (hE : E - 1 ≤ r ^ n) : a ≤ r * b := by
  have hbn : 0 ≤ b ^ n := pow_nonneg hb n
  have h1 : b ^ n * (E - 1) ≤ b ^ n * r ^ n := mul_le_mul_of_nonneg_left hE hbn
  have h2 : a ^ n ≤ (r * b) ^ n := by
    rw [mul_pow]
    nlinarith [h1, htop]
  exact le_of_pow_le_pow_left₀ hn (mul_nonneg hr hb) h2

/-- **Strip: gap along the dyadic sequence** (finite-spectrum form).  On the ring of
`2^(j+1) L` cells, with `X i = exp (-T E_i)`: `X i1 ≤ (3/4) X i0`. -/
theorem dyadic_gap_2d (F : ℕ → ℕ → ℝ)
    (h1 : ∀ c, Purity (fun x => F x c)) (h2 : ∀ a, Purity (fun x => F a x))
    (hseed : 4 * F 1 1 - F 2 2 ≤ 1 / 8)
    (j : ℕ) (s : Finset ι) (X : ι → ℝ) (hX : ∀ i ∈ s, 0 ≤ X i)
    (i0 i1 : ι) (hi0 : i0 ∈ s) (hi1 : i1 ∈ s) (hne : i1 ≠ i0)
    (hmax : ∀ i ∈ s, X i ≤ X i0) (hpos : 0 < X i0)
    (hF1 : F (2 ^ (j + 1)) (2 ^ j) = Real.log (∑ i ∈ s, X i ^ (2 ^ j)))
    (hF2 : F (2 ^ (j + 1)) (2 ^ (j + 1)) = Real.log (∑ i ∈ s, X i ^ (2 ^ (j + 1)))) :
    X i1 ≤ (3 / 4) * X i0 := by
  have hn0 : (2 : ℕ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have hn : 1 ≤ 2 ^ j := by
    first
      | exact Nat.one_le_iff_ne_zero.mpr hn0
      | exact Nat.pos_of_ne_zero hn0
  have hm : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have hdy : 6 * (4 * F (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1)))
      ≤ (3 / 4 : ℝ) ^ (2 ^ j) := dyadic_defects_2d F h1 h2 hseed j
  have hq1 : (3 / 4 : ℝ) ^ (2 ^ j) ≤ 3 / 4 :=
    pow_le_of_le_one (by norm_num) (by norm_num) hn0
  have p1 : 0 ≤ 2 * F (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ j) :=
    (h1 (2 ^ j)).nonneg (2 ^ j) (2 ^ (j + 1)) hn hm
  have p2 : 0 ≤ 2 * F (2 ^ (j + 1)) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1)) :=
    (h2 (2 ^ (j + 1))).nonneg (2 ^ j) (2 ^ (j + 1)) hn hm
  have hΔ0 : 0 ≤ 4 * F (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1)) := by linarith
  have hle : 2 * F (2 ^ (j + 1)) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1))
      ≤ 4 * F (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1)) := by linarith
  have hE := Real.exp_le_exp.mpr hle
  have hq := exp_sub_one_le_2d _ _ hΔ0 hdy hq1
  have hbd : Real.exp (2 * F (2 ^ (j + 1)) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1))) - 1
      ≤ (3 / 4 : ℝ) ^ (2 ^ j) := by linarith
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
  exact gap_from_defect_gen (X i1) (X i0) _ (3 / 4) (2 ^ j) hn0 hpos.le (by norm_num) htop hbd

end YM3
