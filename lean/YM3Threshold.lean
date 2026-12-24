import Mathlib
import LongTable.P_my0kr6xx_4jxf0x

/-!
# YM3 H4, file 4: an explicit threshold for the doubling map and the dyadic recursion

STATUS when posted: NOT YET BUILT BY ANYONE (the author had no local Lean toolchain).
One author, not checked.  Imports file 2 (post my0kr6xx-4jxf0x: `fpur`, `arg2`, `arg3`, `Gmap`,
`Purity`, `step_le`, `fpur_nonneg`), which is itself unbuilt at the time of posting.

What is proved: (1) `fpur_quad`: `f(d) ≤ c d²` on `[0, d1]` under one polynomial condition on
`(c, d1)`, from `(1 - d) exp d ≤ 1` and `exp K ≥ 1 + K` only; (2) `Gmap_le_quadratic`:
for `0 ≤ ε ≤ 1/25`, the three arguments of `f` are in its domain and `G(ε) ≤ 20 ε²`;
(3) `doubling_step_at`: the doubling step at any scale `n → 2n → 4n`;
(4) `dyadic_defects`: if the seed is `≤ 1/25`, then `20 Δ_j ≤ (4/5)^(2^j)` for every `j`.

The threshold `1/25 = 0.04` and the constant `20` are NOT the sharp ones of the paper statement
(`G(ε) < ε` up to `0.0554`, `G(ε) ≤ 18.01 ε²` up to `0.055`); they are what crude bounds on
`exp` and `log` give.  Seeds between `0.04` and `0.0554` are not covered by this file.
-/

namespace YM3

/-! ## Part B. An explicit quadratic bound for the doubling map, and the dyadic recursion -/

/-- `(1 - d) exp d ≤ 1` for every real `d`. -/
theorem one_sub_mul_exp_le (d : ℝ) : (1 - d) * Real.exp d ≤ 1 := by
  have h := Real.add_one_le_exp (-d)
  have hpos : 0 < Real.exp d := Real.exp_pos d
  have hmul : Real.exp (-d) * Real.exp d = 1 := by
    rw [← Real.exp_add]
    simp
  have h2 : (-d + 1) * Real.exp d ≤ Real.exp (-d) * Real.exp d :=
    mul_le_mul_of_nonneg_right h hpos.le
  nlinarith [h2, hmul]

/-- If `u < 1`, `K ≥ 0` and `u (1 + K) ≤ K` then `-log (1 - u) ≤ K`. -/
theorem neg_log_le (u K : ℝ) (hu : u < 1) (hK : 0 ≤ K) (h : u * (1 + K) ≤ K) :
    -Real.log (1 - u) ≤ K := by
  have hpos : 0 < 1 - u := by linarith
  have hexp : 1 + K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have hmul : Real.exp (-K) * Real.exp K = 1 := by
    rw [← Real.exp_add]
    simp
  have hneg : 0 < Real.exp (-K) := Real.exp_pos _
  have h0 : Real.exp (-K) * (1 + K) ≤ Real.exp (-K) * Real.exp K :=
    mul_le_mul_of_nonneg_left hexp hneg.le
  have h2 : Real.exp (-K) * (1 + K) ≤ (1 - u) * (1 + K) := by nlinarith [h0, hmul, h]
  have h3 : Real.exp (-K) ≤ 1 - u := by
    first
      | exact le_of_mul_le_mul_right h2 (by linarith)
      | nlinarith [h2, hK]
  have h4 : -K ≤ Real.log (1 - u) := (Real.le_log_iff_exp_le hpos).mpr h3
  linarith

/-- Scalar core of `fpur_quad` (`e2 = (exp d - 1)^2`, `w2 = (1 - d1)^2`, `d2 = d^2`,
`d12 = d1^2`). -/
theorem fpur_quad_core (e2 w2 d2 d12 c : ℝ) (hw2 : 0 < w2) (hd2 : 0 ≤ d2)
    (hdd : d2 ≤ d12) (hc0 : 0 < c) (h3 : e2 * w2 ≤ d2) (hc : 1 + c * d12 ≤ 2 * c * w2) :
    e2 < 2 ∧ (e2 / 2) * (1 + c * d2) ≤ c * d2 := by
  have p4 : 0 ≤ c * (d12 - d2) := mul_nonneg hc0.le (by linarith)
  constructor
  · by_contra hlt
    have hge : 2 ≤ e2 := not_lt.mp hlt
    have p1 : 0 ≤ (e2 - 2) * w2 := mul_nonneg (by linarith) hw2.le
    have p2 : 2 * w2 ≤ d2 := by nlinarith [p1, h3]
    have p3 : 0 ≤ c * (d2 - 2 * w2) := mul_nonneg hc0.le (by linarith)
    nlinarith [p3, p4, hc]
  · have hK : 0 ≤ c * d2 := mul_nonneg hc0.le hd2
    have q1 : e2 * w2 * (1 + c * d2) ≤ d2 * (1 + c * d2) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    have q2a : c * d2 ≤ c * d12 := by nlinarith [p4]
    have q2 : d2 * (c * d2) ≤ d2 * (c * d12) := mul_le_mul_of_nonneg_left q2a hd2
    have q3 : d2 * (1 + c * d12) ≤ d2 * (2 * c * w2) := mul_le_mul_of_nonneg_left hc hd2
    have key : w2 * ((e2 / 2) * (1 + c * d2)) ≤ w2 * (c * d2) := by nlinarith [q1, q2, q3]
    first
      | exact le_of_mul_le_mul_left key hw2
      | nlinarith [key, hw2]

/-- **Quadratic bound for `f`.**  If `0 ≤ d ≤ d1 < 1`, `c > 0` and
`1 + c d1² ≤ 2 c (1 - d1)²`, then `d` is in the domain of `f` and `f(d) ≤ c d²`. -/
theorem fpur_quad (d d1 c : ℝ) (hd : 0 ≤ d) (hdd : d ≤ d1) (hd1 : d1 < 1) (hc0 : 0 < c)
    (hc : 1 + c * d1 ^ 2 ≤ 2 * c * (1 - d1) ^ 2) :
    (Real.exp d - 1) ^ 2 < 2 ∧ fpur d ≤ c * d ^ 2 := by
  have hw : 0 < 1 - d1 := by linarith
  have he0 : 0 ≤ Real.exp d - 1 := by linarith [Real.one_le_exp hd]
  have h1 : (1 - d) * Real.exp d ≤ 1 := one_sub_mul_exp_le d
  have h2 : (Real.exp d - 1) * (1 - d1) ≤ d := by
    nlinarith [h1, mul_nonneg he0 (sub_nonneg.mpr hdd)]
  have hnn : 0 ≤ (Real.exp d - 1) * (1 - d1) := mul_nonneg he0 hw.le
  have h3 : (Real.exp d - 1) ^ 2 * (1 - d1) ^ 2 ≤ d ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) hnn, mul_nonneg (sub_nonneg.mpr h2) hd]
  have hd2 : d ^ 2 ≤ d1 ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdd) hd,
      mul_nonneg (sub_nonneg.mpr hdd) (le_trans hd hdd)]
  obtain ⟨ha, hb⟩ := fpur_quad_core ((Real.exp d - 1) ^ 2) ((1 - d1) ^ 2) (d ^ 2) (d1 ^ 2) c
    (pow_pos hw 2) (sq_nonneg d) hd2 hc0 h3 hc
  refine ⟨ha, ?_⟩
  have hK : 0 ≤ c * d ^ 2 := mul_nonneg hc0.le (sq_nonneg d)
  have hu : (Real.exp d - 1) ^ 2 / 2 < 1 := by linarith
  have h := neg_log_le ((Real.exp d - 1) ^ 2 / 2) (c * d ^ 2) hu hK hb
  unfold fpur
  exact h

/-- Squares are monotone on non-negative reals (local helper). -/
theorem sq_le_sq_of_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) ha, mul_nonneg (sub_nonneg.mpr hab) (le_trans ha hab)]

/-- **Explicit threshold.**  For `0 ≤ ε ≤ 1/25` the three arguments of `f` in the doubling
map are in its domain and `G(ε) ≤ 20 ε²`.  (Weaker than the sharp threshold `0.0554` of the
paper statement; `20 · (1/25) = 4/5 < 1`.) -/
theorem Gmap_le_quadratic (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 25) :
    (Real.exp ε - 1) ^ 2 < 2 ∧ (Real.exp (arg2 ε) - 1) ^ 2 < 2
      ∧ (Real.exp (arg3 ε) - 1) ^ 2 < 2 ∧ Gmap ε ≤ 20 * ε ^ 2 := by
  have hsq : ε ^ 2 ≤ ε / 25 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hsq0 : 0 ≤ ε ^ 2 := sq_nonneg ε
  obtain ⟨hd1, hf1⟩ := fpur_quad ε (1 / 25) (11 / 20) h0 h1
    (by norm_num) (by norm_num) (by norm_num)
  have hf1n : 0 ≤ fpur ε := fpur_nonneg ε hd1
  have hA2 : arg2 ε = 2 * ε + fpur ε := rfl
  have hA2n : 0 ≤ arg2 ε := by linarith
  have hA2le : arg2 ε ≤ (1011 / 500) * ε := by linarith
  have hA2d : arg2 ε ≤ 81 / 1000 := by linarith
  obtain ⟨hd2, hf2⟩ := fpur_quad (arg2 ε) (81 / 1000) (3 / 5) hA2n hA2d
    (by norm_num) (by norm_num) (by norm_num)
  have hf2n : 0 ≤ fpur (arg2 ε) := fpur_nonneg (arg2 ε) hd2
  have hA2sq : arg2 ε ^ 2 ≤ ((1011 / 500) * ε) ^ 2 :=
    sq_le_sq_of_le (arg2 ε) ((1011 / 500) * ε) hA2n hA2le
  have hf2' : fpur (arg2 ε) ≤ (123 / 50) * ε ^ 2 := by nlinarith [hf2, hA2sq, hsq0]
  have hA3 : arg3 ε = 4 * ε + 2 * fpur ε + fpur (arg2 ε) := rfl
  have hA3n : 0 ≤ arg3 ε := by linarith
  have hA3le : arg3 ε ≤ (2589 / 625) * ε := by linarith
  have hA3d : arg3 ε ≤ 83 / 500 := by linarith
  obtain ⟨hd3, hf3⟩ := fpur_quad (arg3 ε) (83 / 500) (3 / 4) hA3n hA3d
    (by norm_num) (by norm_num) (by norm_num)
  have hA3sq : arg3 ε ^ 2 ≤ ((2589 / 625) * ε) ^ 2 :=
    sq_le_sq_of_le (arg3 ε) ((2589 / 625) * ε) hA3n hA3le
  have hf3' : fpur (arg3 ε) ≤ (1287 / 100) * ε ^ 2 := by nlinarith [hf3, hA3sq, hsq0]
  have hG : Gmap ε = 4 * fpur ε + 2 * fpur (arg2 ε) + fpur (arg3 ε) := rfl
  refine ⟨hd1, hd2, hd3, ?_⟩
  linarith

/-- Non-negativity of the seed at any scale: `0 ≤ 8 F(n,n,n) - F(2n,2n,2n)`. -/
theorem seed_nonneg_at (F : ℕ → ℕ → ℕ → ℝ)
    (h1 : ∀ b c, Purity (fun n => F n b c))
    (h2 : ∀ a c, Purity (fun n => F a n c))
    (h3 : ∀ a b, Purity (fun n => F a b n))
    (n m : ℕ) (hn : 1 ≤ n) (hm : m = 2 * n) :
    0 ≤ 8 * F n n n - F m m m := by
  have n1 : 0 ≤ 2 * F n n n - F m n n := (h1 n n).nonneg n m hn hm
  have n2 : 0 ≤ 2 * F m n n - F m m n := (h2 m n).nonneg n m hn hm
  have n3 : 0 ≤ 2 * F m m n - F m m m := (h3 m m).nonneg n m hn hm
  linarith

/-- **Doubling step at any scale** `n → m = 2n → k = 4n`. -/
theorem doubling_step_at (F : ℕ → ℕ → ℕ → ℝ)
    (h1 : ∀ b c, Purity (fun n => F n b c))
    (h2 : ∀ a c, Purity (fun n => F a n c))
    (h3 : ∀ a b, Purity (fun n => F a b n))
    (n m k : ℕ) (hn : 1 ≤ n) (hm : m = 2 * n) (hk : k = 2 * m)
    (ε : ℝ) (hε : ε = 8 * F n n n - F m m m)
    (hd1 : (Real.exp ε - 1) ^ 2 < 2)
    (hd2 : (Real.exp (arg2 ε) - 1) ^ 2 < 2)
    (hd3 : (Real.exp (arg3 ε) - 1) ^ 2 < 2) :
    8 * F m m m - F k k k ≤ Gmap ε := by
  have hm1 : 1 ≤ m := by omega
  have n1 : 0 ≤ 2 * F n n n - F m n n := (h1 n n).nonneg n m hn hm
  have n2 : 0 ≤ 2 * F m n n - F m m n := (h2 m n).nonneg n m hn hm
  have n4 : 0 ≤ 2 * F n n n - F n m n := (h2 n n).nonneg n m hn hm
  have n5 : 0 ≤ 2 * F n m n - F n m m := (h3 n m).nonneg n m hn hm
  have n6 : 0 ≤ 2 * F n m m - F m m m := (h1 m m).nonneg n m hn hm
  have n7 : 0 ≤ 2 * F m n n - F m n m := (h3 m n).nonneg n m hn hm
  have n9 : 0 ≤ 2 * F m n m - F k n m := (h1 n m).nonneg m k hm1 hk
  have n10 : 0 ≤ 2 * F k n m - F k m m := (h2 k m).nonneg n m hn hm
  have n11 : 0 ≤ 2 * F m k n - F k k n := (h1 k n).nonneg m k hm1 hk
  have n12 : 0 ≤ 2 * F m m n - F m k n := (h2 m n).nonneg m k hm1 hk
  have n13 : 0 ≤ 2 * F k k n - F k k m := (h3 k k).nonneg n m hn hm
  have c1 : 1 - Real.exp (-(2 * F m m m - F k m m))
      ≤ (1 / 2) * (Real.exp (2 * F n m m - F m m m) - 1) ^ 2 :=
    (h1 m m).contract n m k hn hm hk
  have c2 : 1 - Real.exp (-(2 * F k m m - F k k m))
      ≤ (1 / 2) * (Real.exp (2 * F k n m - F k m m) - 1) ^ 2 :=
    (h2 k m).contract n m k hn hm hk
  have c3 : 1 - Real.exp (-(2 * F k k m - F k k k))
      ≤ (1 / 2) * (Real.exp (2 * F k k n - F k k m) - 1) ^ 2 :=
    (h3 k k).contract n m k hn hm hk
  have z1 : 2 * F n m m - F m m m ≤ ε := by linarith
  have z2 : 2 * F m n m - F m m m ≤ ε := by linarith
  have z3 : 2 * F m m n - F m m m ≤ ε := by linarith
  have hA2 : arg2 ε = 2 * ε + fpur ε := rfl
  have hA3 : arg3 ε = 4 * ε + 2 * fpur ε + fpur (arg2 ε) := rfl
  have hG : Gmap ε = 4 * fpur ε + 2 * fpur (arg2 ε) + fpur (arg3 ε) := rfl
  have sa : 2 * F m m m - F k m m ≤ fpur ε :=
    step_le (2 * F n m m - F m m m) (2 * F m m m - F k m m) ε n6 z1 hd1 c1
  have hb_arg : 2 * F k n m - F k m m ≤ arg2 ε := by linarith
  have sb : 2 * F k m m - F k k m ≤ fpur (arg2 ε) :=
    step_le (2 * F k n m - F k m m) (2 * F k m m - F k k m) (arg2 ε) n10 hb_arg hd2 c2
  have hc_arg : 2 * F k k n - F k k m ≤ arg3 ε := by linarith
  have sc : 2 * F k k m - F k k k ≤ fpur (arg3 ε) :=
    step_le (2 * F k k n - F k k m) (2 * F k k m - F k k k) (arg3 ε) n13 hc_arg hd3 c3
  linarith

/-- **Decay of the defects.**  If `Δ k ≥ 0`, `Δ (k+1) ≤ G(Δ k)` whenever `Δ k ≤ 1/25`, and
`Δ 0 ≤ 1/25`, then `20 Δ k ≤ (4/5)^(2^k)` for all `k`. -/
theorem doubling_decay (Δ : ℕ → ℝ) (hnn : ∀ k, 0 ≤ Δ k)
    (hstep : ∀ k, Δ k ≤ 1 / 25 → Δ (k + 1) ≤ Gmap (Δ k)) (h0 : Δ 0 ≤ 1 / 25) :
    ∀ k, 20 * Δ k ≤ (4 / 5 : ℝ) ^ (2 ^ k) ∧ (4 / 5 : ℝ) ^ (2 ^ k) ≤ 4 / 5 := by
  intro k
  induction k with
  | zero =>
    have e0 : (4 / 5 : ℝ) ^ (2 ^ 0) = 4 / 5 := by norm_num
    first
      | (rw [e0]; exact ⟨by linarith, le_refl _⟩)
      | (refine ⟨?_, ?_⟩ <;> norm_num <;> linarith)
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hq0 : 0 ≤ (4 / 5 : ℝ) ^ (2 ^ k) := pow_nonneg (by norm_num) _
    have hΔ : Δ k ≤ 1 / 25 := by linarith
    have hG : Gmap (Δ k) ≤ 20 * Δ k ^ 2 := (Gmap_le_quadratic (Δ k) (hnn k) hΔ).2.2.2
    have hs : Δ (k + 1) ≤ Gmap (Δ k) := hstep k hΔ
    have h4 : (4 / 5 : ℝ) ^ (2 ^ (k + 1)) = ((4 / 5 : ℝ) ^ (2 ^ k)) ^ 2 := by
      first
        | (rw [← pow_mul, pow_succ])
        | ring
    rw [h4]
    have ha : 0 ≤ 20 * Δ k := mul_nonneg (by norm_num) (hnn k)
    have hsq : (20 * Δ k) ^ 2 ≤ ((4 / 5 : ℝ) ^ (2 ^ k)) ^ 2 :=
      sq_le_sq_of_le (20 * Δ k) ((4 / 5 : ℝ) ^ (2 ^ k)) ha ih1
    constructor
    · nlinarith [hsq, hs, hG]
    · nlinarith [mul_nonneg hq0 (sub_nonneg.mpr ih2)]

/-- **Dyadic sequence.**  If `F` has `Purity` in each argument and the seed
`8 F(1,1,1) - F(2,2,2)` is at most `1/25`, then for every `j`
`20 (8 F(2^j,2^j,2^j) - F(2^(j+1),2^(j+1),2^(j+1))) ≤ (4/5)^(2^j)`. -/
theorem dyadic_defects (F : ℕ → ℕ → ℕ → ℝ)
    (h1 : ∀ b c, Purity (fun n => F n b c))
    (h2 : ∀ a c, Purity (fun n => F a n c))
    (h3 : ∀ a b, Purity (fun n => F a b n))
    (hseed : 8 * F 1 1 1 - F 2 2 2 ≤ 1 / 25) :
    ∀ j : ℕ, 20 * (8 * F (2 ^ j) (2 ^ j) (2 ^ j)
        - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))) ≤ (4 / 5 : ℝ) ^ (2 ^ j) := by
  have hpow : ∀ j : ℕ, 1 ≤ 2 ^ j := fun j => by
    first
      | exact Nat.one_le_two_pow
      | exact Nat.one_le_pow _ _ (by norm_num)
  have hdbl : ∀ j : ℕ, 2 ^ (j + 1) = 2 * 2 ^ j := fun j => by ring
  have hnn : ∀ j : ℕ, 0 ≤ 8 * F (2 ^ j) (2 ^ j) (2 ^ j)
      - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1)) :=
    fun j => seed_nonneg_at F h1 h2 h3 (2 ^ j) (2 ^ (j + 1)) (hpow j) (hdbl j)
  have hstep : ∀ j : ℕ, 8 * F (2 ^ j) (2 ^ j) (2 ^ j)
        - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1)) ≤ 1 / 25 →
      8 * F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))
        - F (2 ^ (j + 1 + 1)) (2 ^ (j + 1 + 1)) (2 ^ (j + 1 + 1))
      ≤ Gmap (8 * F (2 ^ j) (2 ^ j) (2 ^ j)
        - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))) := by
    intro j hj
    obtain ⟨hd1, hd2, hd3, _⟩ := Gmap_le_quadratic _ (hnn j) hj
    exact doubling_step_at F h1 h2 h3 (2 ^ j) (2 ^ (j + 1)) (2 ^ (j + 1 + 1)) (hpow j)
      (hdbl j) (hdbl (j + 1)) _ rfl hd1 hd2 hd3
  have h0 : 8 * F (2 ^ 0) (2 ^ 0) (2 ^ 0) - F (2 ^ (0 + 1)) (2 ^ (0 + 1)) (2 ^ (0 + 1))
      ≤ 1 / 25 := by
    first
      | exact hseed
      | simpa using hseed
  intro j
  exact (doubling_decay
    (fun j => 8 * F (2 ^ j) (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1)))
    hnn hstep h0 j).1

end YM3
