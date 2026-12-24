import Mathlib
import LongTable.P_my0km8yr_cqdzf0
import LongTable.P_my0kr6xx_4jxf0x
import LongTable.P_my0l5y6k_kr9jxv
import LongTable.P_my0lc295_rylnu3

/-!
# YM3 H4, file 14: the threshold 0.055 for the three-direction doubling map

STATUS when posted: NOT YET BUILT BY ANYONE (the author had no local Lean toolchain).
One author, not checked.  Imports files 1, 2, 4, 5 (posts my0km8yr-cqdzf0, my0kr6xx-4jxf0x,
my0l5y6k-kr9jxv, my0lc295-rylnu3), all built by the runner.

File 4 proved `G(ε) ≤ 20 ε²` for `ε ≤ 1/25` from crude bounds.  This file uses two sharper
Mathlib facts, `exp x ≤ (2 + x)/(2 - x)` on `[0, 2)` and `1 + x + x²/2 ≤ exp x` on `[0, ∞)`,
and gets the threshold of the doubling lemma (post my040zbr-7vpb8o):

`Gmap_le_sharp` : for `0 ≤ ε ≤ 11/200 = 0.055`, the three arguments of `f` are in its
  domain and `G(ε) ≤ (907/50) ε² = 18.14 ε²`   (paper: `18.01 ε²`; `18.14 · 0.055 = 0.9977 < 1`).
`dyadic_defects_sharp` : if `18.14 · seed ≤ q ≤ 0.9977` then `18.14 Δ_j ≤ q^(2^j)` for all `j`.
`dyadic_gap_sharp` : then, in finite-spectrum form, `X i1 ≤ q · X i0` on every torus of side
  `2^(j+1) L`, i.e. `exp (-T gap) ≤ q`; for a small seed take `q = 18.14 · seed`.

The paper's `0.0554` (the fixed point of `G` is `0.055421`) is NOT reached: seeds in
`(0.055, 0.0554]` are not covered.  The rational constants in `Gmap_le_sharp` were found and
checked in exact arithmetic before posting; Lean checks them again by `norm_num`.
-/

namespace YM3

open Finset

variable {ι : Type*}

/-- `(exp d - 1)(2 - d) ≤ 2 d` for `0 ≤ d < 2`. -/
theorem exp_sub_one_mul_le (d : ℝ) (hd : 0 ≤ d) (hd2 : d < 2) :
    (Real.exp d - 1) * (2 - d) ≤ 2 * d := by
  have h : Real.exp d ≤ (2 + d) / (2 - d) := Real.exp_le_two_add_div_two_sub hd hd2
  have hpos : 0 < 2 - d := by linarith
  have h1 : Real.exp d * (2 - d) ≤ 2 + d := (le_div_iff₀ hpos).mp h
  nlinarith [h1]

/-- If `u < 1`, `K ≥ 0` and `1 ≤ (1 - u)(1 + K + K²/2)` then `-log (1 - u) ≤ K`. -/
theorem neg_log_le_quad (u K : ℝ) (hu : u < 1) (hK : 0 ≤ K)
    (h : 1 ≤ (1 - u) * (1 + K + K ^ 2 / 2)) : -Real.log (1 - u) ≤ K := by
  have hpos : 0 < 1 - u := by linarith
  have hq : 1 + K + K ^ 2 / 2 ≤ Real.exp K := Real.quadratic_le_exp_of_nonneg hK
  have hmul : Real.exp (-K) * Real.exp K = 1 := by
    rw [← Real.exp_add]
    simp
  have hneg : 0 < Real.exp (-K) := Real.exp_pos _
  have hQ : 0 < 1 + K + K ^ 2 / 2 := by linarith [sq_nonneg K]
  have h0 : Real.exp (-K) * (1 + K + K ^ 2 / 2) ≤ Real.exp (-K) * Real.exp K :=
    mul_le_mul_of_nonneg_left hq hneg.le
  have h2 : Real.exp (-K) * (1 + K + K ^ 2 / 2) ≤ (1 - u) * (1 + K + K ^ 2 / 2) := by
    linarith
  have h3 : Real.exp (-K) ≤ 1 - u := by
    first
      | exact le_of_mul_le_mul_right h2 hQ
      | nlinarith [h2, hQ]
  have h4 : -K ≤ Real.log (1 - u) := (Real.le_log_iff_exp_le hpos).mpr h3
  linarith

/-- Scalar core of `fpur_quad2` (`e2 = (exp d - 1)²`, `w2 = (2 - d1)²`, `d2 = d²`,
`d12 = d1²`). -/
theorem fpur_quad2_core (e2 w2 d2 d12 c : ℝ) (hw2 : 0 < w2) (hd2 : 0 ≤ d2)
    (hdd : d2 ≤ d12) (hc0 : 0 < c) (h3 : e2 * w2 ≤ 4 * d2) (hB : w2 * c ≤ 4)
    (hcond : 0 ≤ (w2 * c - 2) - d12 * (2 * c - w2 * c ^ 2 / 2) - c ^ 2 * d12 ^ 2) :
    e2 < 2 ∧ 1 ≤ (1 - e2 / 2) * (1 + c * d2 + (c * d2) ^ 2 / 2) := by
  have hd12 : 0 ≤ d12 := le_trans hd2 hdd
  have hBc : 0 ≤ 2 * c - w2 * c ^ 2 / 2 := by
    nlinarith [mul_nonneg hc0.le (sub_nonneg.mpr hB)]
  constructor
  · by_contra hlt
    have hge : 2 ≤ e2 := not_lt.mp hlt
    have p1 : 0 ≤ (e2 - 2) * w2 := mul_nonneg (by linarith) hw2.le
    have p2 : w2 ≤ 2 * d12 := by nlinarith [p1, h3]
    have p0 : 0 ≤ c + c ^ 2 * d12 / 2 := by
      nlinarith [mul_nonneg (sq_nonneg c) hd12, hc0.le]
    have p3 : 0 ≤ (2 * d12 - w2) * (c + c ^ 2 * d12 / 2) := mul_nonneg (by linarith) p0
    nlinarith [p3, hcond]
  · have hK : 0 ≤ c * d2 := mul_nonneg hc0.le hd2
    have hQ : 0 ≤ 1 + c * d2 + (c * d2) ^ 2 / 2 := by nlinarith [sq_nonneg (c * d2)]
    have m1 : 0 ≤ (2 * c - w2 * c ^ 2 / 2) * (d12 - d2) := mul_nonneg hBc (by linarith)
    have m2 : 0 ≤ c ^ 2 * ((d12 - d2) * (d12 + d2)) :=
      mul_nonneg (sq_nonneg c) (mul_nonneg (by linarith) (by linarith))
    have hbr : 0 ≤ (w2 * c - 2) - d2 * (2 * c - w2 * c ^ 2 / 2) - c ^ 2 * d2 ^ 2 := by
      nlinarith [m1, m2, hcond]
    have hbr2 : 0 ≤ d2 * ((w2 * c - 2) - d2 * (2 * c - w2 * c ^ 2 / 2) - c ^ 2 * d2 ^ 2) :=
      mul_nonneg hd2 hbr
    have q1 : (e2 * w2) * (1 + c * d2 + (c * d2) ^ 2 / 2)
        ≤ (4 * d2) * (1 + c * d2 + (c * d2) ^ 2 / 2) := mul_le_mul_of_nonneg_right h3 hQ
    have key : w2 * 1 ≤ w2 * ((1 - e2 / 2) * (1 + c * d2 + (c * d2) ^ 2 / 2)) := by
      nlinarith [q1, hbr2]
    first
      | exact le_of_mul_le_mul_left key hw2
      | nlinarith [key, hw2]

/-- **Sharper quadratic bound for `f`.**  If `0 ≤ d ≤ d1 < 2`, `c > 0`, `(2 - d1)² c ≤ 4` and
`0 ≤ ((2 - d1)² c - 2) - d1² (2c - (2 - d1)² c²/2) - c² d1⁴`, then `d` is in the domain of
`f` and `f(d) ≤ c d²`. -/
theorem fpur_quad2 (d d1 c : ℝ) (hd : 0 ≤ d) (hdd : d ≤ d1) (hd1 : d1 < 2) (hc0 : 0 < c)
    (hB : (2 - d1) ^ 2 * c ≤ 4)
    (hcond : 0 ≤ ((2 - d1) ^ 2 * c - 2) - d1 ^ 2 * (2 * c - (2 - d1) ^ 2 * c ^ 2 / 2)
      - c ^ 2 * (d1 ^ 2) ^ 2) :
    (Real.exp d - 1) ^ 2 < 2 ∧ fpur d ≤ c * d ^ 2 := by
  have hw : 0 < 2 - d1 := by linarith
  have he0 : 0 ≤ Real.exp d - 1 := by linarith [Real.one_le_exp hd]
  have h1 : (Real.exp d - 1) * (2 - d) ≤ 2 * d := exp_sub_one_mul_le d hd (by linarith)
  have h2 : (Real.exp d - 1) * (2 - d1) ≤ 2 * d := by
    nlinarith [h1, mul_nonneg he0 (sub_nonneg.mpr hdd)]
  have hnn : 0 ≤ (Real.exp d - 1) * (2 - d1) := mul_nonneg he0 hw.le
  have h3' : ((Real.exp d - 1) * (2 - d1)) ^ 2 ≤ (2 * d) ^ 2 :=
    sq_le_sq_of_le ((Real.exp d - 1) * (2 - d1)) (2 * d) hnn h2
  have h3 : (Real.exp d - 1) ^ 2 * (2 - d1) ^ 2 ≤ 4 * d ^ 2 := by nlinarith [h3']
  have hd2 : d ^ 2 ≤ d1 ^ 2 := sq_le_sq_of_le d d1 hd hdd
  obtain ⟨ha, hb⟩ := fpur_quad2_core ((Real.exp d - 1) ^ 2) ((2 - d1) ^ 2) (d ^ 2) (d1 ^ 2) c
    (pow_pos hw 2) (sq_nonneg d) hd2 hc0 h3 hB hcond
  refine ⟨ha, ?_⟩
  have hK : 0 ≤ c * d ^ 2 := mul_nonneg hc0.le (sq_nonneg d)
  have hu : (Real.exp d - 1) ^ 2 / 2 < 1 := by linarith
  have h := neg_log_le_quad ((Real.exp d - 1) ^ 2 / 2) (c * d ^ 2) hu hK hb
  unfold fpur
  exact h

/-- **Threshold 0.055.**  For `0 ≤ ε ≤ 11/200` the three arguments of `f` in the doubling map
are in its domain and `G(ε) ≤ (907/50) ε²`. -/
theorem Gmap_le_sharp (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 11 / 200) :
    (Real.exp ε - 1) ^ 2 < 2 ∧ (Real.exp (arg2 ε) - 1) ^ 2 < 2
      ∧ (Real.exp (arg3 ε) - 1) ^ 2 < 2 ∧ Gmap ε ≤ (907 / 50) * ε ^ 2 := by
  have hsq : ε ^ 2 ≤ (11 / 200) * ε := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hsq0 : 0 ≤ ε ^ 2 := sq_nonneg ε
  obtain ⟨hd1, hf1⟩ := fpur_quad2 ε (11 / 200) (52911 / 100000) h0 h1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf1n : 0 ≤ fpur ε := fpur_nonneg ε hd1
  have hA2 : arg2 ε = 2 * ε + fpur ε := rfl
  have hA2n : 0 ≤ arg2 ε := by linarith
  have hA2le : arg2 ε ≤ (1014551 / 500000) * ε := by linarith
  have hA2d : arg2 ε ≤ 11161 / 100000 := by linarith
  obtain ⟨hd2, hf2⟩ := fpur_quad2 (arg2 ε) (11161 / 100000) (56283 / 100000) hA2n hA2d
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf2n : 0 ≤ fpur (arg2 ε) := fpur_nonneg (arg2 ε) hd2
  have hA2sq : arg2 ε ^ 2 ≤ ((1014551 / 500000) * ε) ^ 2 :=
    sq_le_sq_of_le (arg2 ε) ((1014551 / 500000) * ε) hA2n hA2le
  have hf2' : fpur (arg2 ε) ≤ (57933 / 25000) * ε ^ 2 := by nlinarith [hf2, hA2sq, hsq0]
  have hA3 : arg3 ε = 4 * ε + 2 * fpur ε + fpur (arg2 ε) := rfl
  have hA3n : 0 ≤ arg3 ε := by linarith
  have hA3le : arg3 ε ≤ (837131 / 200000) * ε := by linarith
  have hA3d : arg3 ε ≤ 11511 / 50000 := by linarith
  obtain ⟨hd3, hf3⟩ := fpur_quad2 (arg3 ε) (11511 / 50000) (64973 / 100000) hA3n hA3d
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA3sq : arg3 ε ^ 2 ≤ ((837131 / 200000) * ε) ^ 2 :=
    sq_le_sq_of_le (arg3 ε) ((837131 / 200000) * ε) hA3n hA3le
  have hf3' : fpur (arg3 ε) ≤ (113831 / 10000) * ε ^ 2 := by nlinarith [hf3, hA3sq, hsq0]
  have hG : Gmap ε = 4 * fpur ε + 2 * fpur (arg2 ε) + fpur (arg3 ε) := rfl
  refine ⟨hd1, hd2, hd3, ?_⟩
  linarith

/-- General quadratic decay (the same statement as `YM3.quad_decay` of file 10, repeated here
so that this file depends only on files the runner has built). -/
theorem qdecay (Δ : ℕ → ℝ) (G : ℝ → ℝ) (e0 C q : ℝ) (hC : 0 < C) (hq0 : 0 ≤ q)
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

/-- **Decay of the defects from a seed up to 0.055.** -/
theorem dyadic_defects_sharp (F : ℕ → ℕ → ℕ → ℝ)
    (h1 : ∀ b c, Purity (fun n => F n b c))
    (h2 : ∀ a c, Purity (fun n => F a n c))
    (h3 : ∀ a b, Purity (fun n => F a b n))
    (q : ℝ) (hq : (907 / 50) * (8 * F 1 1 1 - F 2 2 2) ≤ q) (hq1 : q ≤ 9977 / 10000) :
    ∀ j : ℕ, (907 / 50) * (8 * F (2 ^ j) (2 ^ j) (2 ^ j)
        - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))) ≤ q ^ (2 ^ j) ∧ q ^ (2 ^ j) ≤ q := by
  have hpow : ∀ j : ℕ, 1 ≤ 2 ^ j := fun j => by
    first
      | exact Nat.one_le_two_pow
      | exact Nat.one_le_pow _ _ (by norm_num)
  have hdbl : ∀ j : ℕ, 2 ^ (j + 1) = 2 * 2 ^ j := fun j => by ring
  have hnn : ∀ j : ℕ, 0 ≤ 8 * F (2 ^ j) (2 ^ j) (2 ^ j)
      - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1)) :=
    fun j => seed_nonneg_at F h1 h2 h3 (2 ^ j) (2 ^ (j + 1)) (hpow j) (hdbl j)
  have hseed0 : 0 ≤ 8 * F 1 1 1 - F 2 2 2 :=
    seed_nonneg_at F h1 h2 h3 1 2 (by norm_num) (by norm_num)
  have hq0 : 0 ≤ q := by linarith
  have hstep : ∀ j : ℕ, 8 * F (2 ^ j) (2 ^ j) (2 ^ j)
        - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1)) ≤ 11 / 200 →
      8 * F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))
        - F (2 ^ (j + 1 + 1)) (2 ^ (j + 1 + 1)) (2 ^ (j + 1 + 1))
      ≤ Gmap (8 * F (2 ^ j) (2 ^ j) (2 ^ j)
        - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))) := by
    intro j hj
    obtain ⟨hd1, hd2, hd3, _⟩ := Gmap_le_sharp _ (hnn j) hj
    exact doubling_step_at F h1 h2 h3 (2 ^ j) (2 ^ (j + 1)) (2 ^ (j + 1 + 1)) (hpow j)
      (hdbl j) (hdbl (j + 1)) _ rfl hd1 hd2 hd3
  have h0 : (907 / 50) * (8 * F (2 ^ 0) (2 ^ 0) (2 ^ 0)
      - F (2 ^ (0 + 1)) (2 ^ (0 + 1)) (2 ^ (0 + 1))) ≤ q := by
    first
      | exact hq
      | simpa using hq
  intro j
  exact qdecay
    (fun j => 8 * F (2 ^ j) (2 ^ j) (2 ^ j) - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1)))
    Gmap (11 / 200) (907 / 50) q (by norm_num) hq0 (by linarith) (by linarith)
    (fun ε he0 he1 => (Gmap_le_sharp ε he0 he1).2.2.2) hnn hstep h0 j

/-- If `0 ≤ Δ`, `(907/50) Δ ≤ Q ≤ 1` then `exp Δ - 1 ≤ Q`. -/
theorem exp_sub_one_le_sharp (Δ Q : ℝ) (h0 : 0 ≤ Δ) (hQ : (907 / 50) * Δ ≤ Q) (hQ1 : Q ≤ 1) :
    Real.exp Δ - 1 ≤ Q := by
  have h1 : (1 - Δ) * Real.exp Δ ≤ 1 := one_sub_mul_exp_le Δ
  have h2 : 1 ≤ Real.exp Δ := Real.one_le_exp h0
  have h3 : 0 ≤ (Real.exp Δ - 1) * (1 / 10 - Δ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [h1, h3]

/-- From `a^n ≤ b^n (E - 1)` and `E - 1 ≤ r^n` (`r ≥ 0`, `n ≠ 0`, `b ≥ 0`) to `a ≤ r b`
(the same statement as `YM3.gap_from_defect_gen` of file 10). -/
theorem gap_from_defect_r (a b E r : ℝ) (n : ℕ) (hn : n ≠ 0) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (htop : a ^ n ≤ b ^ n * (E - 1)) (hE : E - 1 ≤ r ^ n) : a ≤ r * b := by
  have hbn : 0 ≤ b ^ n := pow_nonneg hb n
  have h1 : b ^ n * (E - 1) ≤ b ^ n * r ^ n := mul_le_mul_of_nonneg_left hE hbn
  have h2 : a ^ n ≤ (r * b) ^ n := by
    rw [mul_pow]
    nlinarith [h1, htop]
  exact le_of_pow_le_pow_left₀ hn (mul_nonneg hr hb) h2

/-- **Gap along the dyadic sequence from a seed up to 0.055** (finite-spectrum form). -/
theorem dyadic_gap_sharp (F : ℕ → ℕ → ℕ → ℝ)
    (h1 : ∀ b c, Purity (fun n => F n b c))
    (h2 : ∀ a c, Purity (fun n => F a n c))
    (h3 : ∀ a b, Purity (fun n => F a b n))
    (q : ℝ) (hq : (907 / 50) * (8 * F 1 1 1 - F 2 2 2) ≤ q) (hq1 : q ≤ 9977 / 10000)
    (j : ℕ) (s : Finset ι) (X : ι → ℝ) (hX : ∀ i ∈ s, 0 ≤ X i)
    (i0 i1 : ι) (hi0 : i0 ∈ s) (hi1 : i1 ∈ s) (hne : i1 ≠ i0)
    (hmax : ∀ i ∈ s, X i ≤ X i0) (hpos : 0 < X i0)
    (hF1 : F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ j) = Real.log (∑ i ∈ s, X i ^ (2 ^ j)))
    (hF2 : F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))
      = Real.log (∑ i ∈ s, X i ^ (2 ^ (j + 1)))) :
    X i1 ≤ q * X i0 := by
  have hn0 : (2 : ℕ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have hn : 1 ≤ 2 ^ j := by
    first
      | exact Nat.one_le_iff_ne_zero.mpr hn0
      | exact Nat.pos_of_ne_zero hn0
  have hm : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  obtain ⟨hdy, hqj⟩ := dyadic_defects_sharp F h1 h2 h3 q hq hq1 j
  have hseed0 : 0 ≤ 8 * F 1 1 1 - F 2 2 2 :=
    seed_nonneg_at F h1 h2 h3 1 2 (by norm_num) (by norm_num)
  have hq0 : 0 ≤ q := by linarith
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
  have hQ1 : q ^ (2 ^ j) ≤ 1 := by linarith
  have hqq := exp_sub_one_le_sharp _ _ hΔ0 hdy hQ1
  have hbd : Real.exp (2 * F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ j)
      - F (2 ^ (j + 1)) (2 ^ (j + 1)) (2 ^ (j + 1))) - 1 ≤ q ^ (2 ^ j) := by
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
  exact gap_from_defect_r (X i1) (X i0) _ q (2 ^ j) hn0 hpos.le hq0 htop hbd

end YM3
