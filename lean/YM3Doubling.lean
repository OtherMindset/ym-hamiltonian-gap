import Mathlib

/-!
# YM3 H4, file 2: the three-direction doubling step, as bookkeeping on real numbers

STATUS when posted: NOT YET BUILT BY ANYONE (the author had no local Lean toolchain).
One author, not checked.

`fpur d = -log (1 - (exp d - 1)^2 / 2)` is the function `f` of the doubling lemma
(post my040zbr-7vpb8o).  It is meaningful for `(exp d - 1)^2 < 2`, i.e. `d < log (1 + √2)`;
every lemma below carries that domain condition as an explicit hypothesis.

`Purity g` says that the sequence `g : ℕ → ℝ` (think `g n = log Z(n units)` in one direction)
satisfies the two conclusions of Fact B along doubling: for `n ≥ 1`, `m = 2n`, `k = 2m`,
`0 ≤ 2 g n - g m` and `1 - exp (-(2 g m - g k)) ≤ (1/2) (exp (2 g n - g m) - 1)^2`.
File 1 (`YM3.defect_nonneg`, `YM3.factB`) proves these two inequalities for
`g n = log ∑ i, μ i ^ n` over a finite index set; that link, the limit to traces and the
positivity of the transfer operators are NOT formalised here.

`doubling_step` is then pure bookkeeping: for `F : ℕ → ℕ → ℕ → ℝ` with `Purity` in each of the
three arguments, `ε = 8 F(1,1,1) - F(2,2,2) ≥ 0` and `8 F(2,2,2) - F(4,4,4) ≤ Gmap ε`,
provided the three arguments of `fpur` that occur lie in its domain.
No numerical threshold is proved in this file.
-/

namespace YM3

/-- `f(d) = -log (1 - (exp d - 1)^2 / 2)`. -/
noncomputable def fpur (d : ℝ) : ℝ := -Real.log (1 - (Real.exp d - 1) ^ 2 / 2)

/-- Second argument of `f` in the doubling map: `2ε + f(ε)`. -/
noncomputable def arg2 (e : ℝ) : ℝ := 2 * e + fpur e

/-- Third argument of `f` in the doubling map: `4ε + 2 f(ε) + f(2ε + f(ε))`. -/
noncomputable def arg3 (e : ℝ) : ℝ := 4 * e + 2 * fpur e + fpur (arg2 e)

/-- The doubling map `G(ε) = 4 f(ε) + 2 f(2ε + f(ε)) + f(4ε + 2 f(ε) + f(2ε + f(ε)))`. -/
noncomputable def Gmap (e : ℝ) : ℝ := 4 * fpur e + 2 * fpur (arg2 e) + fpur (arg3 e)

/-- The domain condition is inherited by smaller non-negative arguments. -/
theorem dom_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hdom : (Real.exp b - 1) ^ 2 < 2) :
    (Real.exp a - 1) ^ 2 < 2 := by
  have ea : 1 ≤ Real.exp a := Real.one_le_exp ha
  have eab : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h0 : 0 ≤ (Real.exp b - Real.exp a) * ((Real.exp b - 1) + (Real.exp a - 1)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [h0]

/-- `f ≥ 0` on its domain. -/
theorem fpur_nonneg (a : ℝ) (hdom : (Real.exp a - 1) ^ 2 < 2) : 0 ≤ fpur a := by
  have hpos : 0 ≤ 1 - (Real.exp a - 1) ^ 2 / 2 := by linarith
  have hle : 1 - (Real.exp a - 1) ^ 2 / 2 ≤ 1 := by
    have := sq_nonneg (Real.exp a - 1)
    linarith
  have h := Real.log_nonpos hpos hle
  unfold fpur
  linarith

/-- `f` is non-decreasing on `[0, log (1 + √2))`. -/
theorem fpur_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hdom : (Real.exp b - 1) ^ 2 < 2) :
    fpur a ≤ fpur b := by
  have ea : 1 ≤ Real.exp a := Real.one_le_exp ha
  have eab : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h0 : 0 ≤ (Real.exp b - Real.exp a) * ((Real.exp b - 1) + (Real.exp a - 1)) :=
    mul_nonneg (by linarith) (by linarith)
  have hsq : (Real.exp a - 1) ^ 2 ≤ (Real.exp b - 1) ^ 2 := by nlinarith [h0]
  have hpos : 0 < 1 - (Real.exp b - 1) ^ 2 / 2 := by linarith
  have hle : 1 - (Real.exp b - 1) ^ 2 / 2 ≤ 1 - (Real.exp a - 1) ^ 2 / 2 := by linarith
  have h := Real.log_le_log hpos hle
  unfold fpur
  linarith

/-- From the exponential form of Fact B to `d' ≤ f(d)`. -/
theorem le_fpur (d d' : ℝ) (hdom : (Real.exp d - 1) ^ 2 < 2)
    (h : 1 - Real.exp (-d') ≤ (1 / 2) * (Real.exp d - 1) ^ 2) : d' ≤ fpur d := by
  have hpos : 0 < 1 - (Real.exp d - 1) ^ 2 / 2 := by linarith
  have h1 : 1 - (Real.exp d - 1) ^ 2 / 2 ≤ Real.exp (-d') := by linarith
  have h2 : Real.log (1 - (Real.exp d - 1) ^ 2 / 2) ≤ -d' :=
    (Real.log_le_iff_le_exp hpos).mpr h1
  unfold fpur
  linarith

/-- One-step consequence used three times: if `0 ≤ d ≤ D`, `D` in the domain, and Fact B
holds for the pair `(d, d')`, then `d' ≤ f(D)`. -/
theorem step_le (d d' D : ℝ) (hd : 0 ≤ d) (hdD : d ≤ D) (hdom : (Real.exp D - 1) ^ 2 < 2)
    (h : 1 - Real.exp (-d') ≤ (1 / 2) * (Real.exp d - 1) ^ 2) : d' ≤ fpur D :=
  le_trans (le_fpur d d' (dom_mono d D hd hdD hdom) h) (fpur_mono d D hd hdD hdom)

/-- The two conclusions of Fact B along doubling, for a sequence `g`. -/
structure Purity (g : ℕ → ℝ) : Prop where
  nonneg : ∀ n m : ℕ, 1 ≤ n → m = 2 * n → 0 ≤ 2 * g n - g m
  contract : ∀ n m k : ℕ, 1 ≤ n → m = 2 * n → k = 2 * m →
    1 - Real.exp (-(2 * g m - g k)) ≤ (1 / 2) * (Real.exp (2 * g n - g m) - 1) ^ 2

/-- **Three-direction doubling step.**  `F a b c` stands for `log Z` of the box
`(a L, b L, c T)`. -/
theorem doubling_step (F : ℕ → ℕ → ℕ → ℝ)
    (h1 : ∀ b c, Purity (fun n => F n b c))
    (h2 : ∀ a c, Purity (fun n => F a n c))
    (h3 : ∀ a b, Purity (fun n => F a b n))
    (ε : ℝ) (hε : ε = 8 * F 1 1 1 - F 2 2 2)
    (hd1 : (Real.exp ε - 1) ^ 2 < 2)
    (hd2 : (Real.exp (arg2 ε) - 1) ^ 2 < 2)
    (hd3 : (Real.exp (arg3 ε) - 1) ^ 2 < 2) :
    0 ≤ ε ∧ 8 * F 2 2 2 - F 4 4 4 ≤ Gmap ε := by
  have n1 : 0 ≤ 2 * F 1 1 1 - F 2 1 1 := (h1 1 1).nonneg 1 2 (by norm_num) (by norm_num)
  have n2 : 0 ≤ 2 * F 2 1 1 - F 2 2 1 := (h2 2 1).nonneg 1 2 (by norm_num) (by norm_num)
  have n3 : 0 ≤ 2 * F 2 2 1 - F 2 2 2 := (h3 2 2).nonneg 1 2 (by norm_num) (by norm_num)
  have n4 : 0 ≤ 2 * F 1 1 1 - F 1 2 1 := (h2 1 1).nonneg 1 2 (by norm_num) (by norm_num)
  have n5 : 0 ≤ 2 * F 1 2 1 - F 1 2 2 := (h3 1 2).nonneg 1 2 (by norm_num) (by norm_num)
  have n6 : 0 ≤ 2 * F 1 2 2 - F 2 2 2 := (h1 2 2).nonneg 1 2 (by norm_num) (by norm_num)
  have n7 : 0 ≤ 2 * F 2 1 1 - F 2 1 2 := (h3 2 1).nonneg 1 2 (by norm_num) (by norm_num)
  have n9 : 0 ≤ 2 * F 2 1 2 - F 4 1 2 := (h1 1 2).nonneg 2 4 (by norm_num) (by norm_num)
  have n10 : 0 ≤ 2 * F 4 1 2 - F 4 2 2 := (h2 4 2).nonneg 1 2 (by norm_num) (by norm_num)
  have n11 : 0 ≤ 2 * F 2 4 1 - F 4 4 1 := (h1 4 1).nonneg 2 4 (by norm_num) (by norm_num)
  have n12 : 0 ≤ 2 * F 2 2 1 - F 2 4 1 := (h2 2 1).nonneg 2 4 (by norm_num) (by norm_num)
  have n13 : 0 ≤ 2 * F 4 4 1 - F 4 4 2 := (h3 4 4).nonneg 1 2 (by norm_num) (by norm_num)
  have c1 : 1 - Real.exp (-(2 * F 2 2 2 - F 4 2 2))
      ≤ (1 / 2) * (Real.exp (2 * F 1 2 2 - F 2 2 2) - 1) ^ 2 :=
    (h1 2 2).contract 1 2 4 (by norm_num) (by norm_num) (by norm_num)
  have c2 : 1 - Real.exp (-(2 * F 4 2 2 - F 4 4 2))
      ≤ (1 / 2) * (Real.exp (2 * F 4 1 2 - F 4 2 2) - 1) ^ 2 :=
    (h2 4 2).contract 1 2 4 (by norm_num) (by norm_num) (by norm_num)
  have c3 : 1 - Real.exp (-(2 * F 4 4 2 - F 4 4 4))
      ≤ (1 / 2) * (Real.exp (2 * F 4 4 1 - F 4 4 2) - 1) ^ 2 :=
    (h3 4 4).contract 1 2 4 (by norm_num) (by norm_num) (by norm_num)
  have hε0 : 0 ≤ ε := by linarith
  have z1 : 2 * F 1 2 2 - F 2 2 2 ≤ ε := by linarith
  have z2 : 2 * F 2 1 2 - F 2 2 2 ≤ ε := by linarith
  have z3 : 2 * F 2 2 1 - F 2 2 2 ≤ ε := by linarith
  have hA2 : arg2 ε = 2 * ε + fpur ε := rfl
  have hA3 : arg3 ε = 4 * ε + 2 * fpur ε + fpur (arg2 ε) := rfl
  have hG : Gmap ε = 4 * fpur ε + 2 * fpur (arg2 ε) + fpur (arg3 ε) := rfl
  -- step 2
  have sa : 2 * F 2 2 2 - F 4 2 2 ≤ fpur ε :=
    step_le (2 * F 1 2 2 - F 2 2 2) (2 * F 2 2 2 - F 4 2 2) ε n6 z1 hd1 c1
  -- step 3
  have hb_arg : 2 * F 4 1 2 - F 4 2 2 ≤ arg2 ε := by linarith
  have sb : 2 * F 4 2 2 - F 4 4 2 ≤ fpur (arg2 ε) :=
    step_le (2 * F 4 1 2 - F 4 2 2) (2 * F 4 2 2 - F 4 4 2) (arg2 ε) n10 hb_arg hd2 c2
  -- step 4
  have hc_arg : 2 * F 4 4 1 - F 4 4 2 ≤ arg3 ε := by linarith
  have sc : 2 * F 4 4 2 - F 4 4 4 ≤ fpur (arg3 ε) :=
    step_le (2 * F 4 4 1 - F 4 4 2) (2 * F 4 4 2 - F 4 4 4) (arg3 ε) n13 hc_arg hd3 c3
  refine ⟨hε0, ?_⟩
  linarith

/-- **Quadratic recursion.**  If `0 ≤ Δ k`, `Δ (k+1) ≤ C Δ k ^ 2` and `C Δ 0 ≤ q`, then
`C Δ k ≤ q ^ (2 ^ k)` for all `k`. -/
theorem quad_recursion (Δ : ℕ → ℝ) (C q : ℝ) (hC : 0 ≤ C) (hΔ : ∀ k, 0 ≤ Δ k)
    (hrec : ∀ k, Δ (k + 1) ≤ C * Δ k ^ 2) (h0 : C * Δ 0 ≤ q) :
    ∀ k, C * Δ k ≤ q ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have h1 : C * Δ (k + 1) ≤ C * (C * Δ k ^ 2) := mul_le_mul_of_nonneg_left (hrec k) hC
    have h2 : 0 ≤ C * Δ k := mul_nonneg hC (hΔ k)
    have h3 : (C * Δ k) ^ 2 ≤ (q ^ (2 ^ k)) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ih) h2,
        mul_nonneg (sub_nonneg.mpr ih) (le_trans h2 ih)]
    have h4 : (q ^ (2 ^ k)) ^ 2 = q ^ (2 ^ (k + 1)) := by
      first
        | (rw [← pow_mul, pow_succ])
        | ring
    calc C * Δ (k + 1) ≤ C * (C * Δ k ^ 2) := h1
      _ = (C * Δ k) ^ 2 := by ring
      _ ≤ (q ^ (2 ^ k)) ^ 2 := h3
      _ = q ^ (2 ^ (k + 1)) := h4

end YM3
