/- Session C, job C1 (part 3): a finite Jacobi triple product and its limit:
   `θ(x)/θ(0) = ∏ f_n(x)/f_n(0)`, `f_n(x) = 1 + 2 a_n cos x + a_n²`, `a_n = q^{2n+1}`.  No `sorry`. -/
import LongTable.Gauss
import LongTable.Rp2
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Summable

open Polynomial Filter Topology Finset

namespace UVLean.Rp

noncomputable def an (q : ℝ) (n : ℕ) : ℝ := q ^ (2 * n + 1)

noncomputable def fn (q : ℝ) (n : ℕ) (x : ℝ) : ℝ := 1 + 2 * an q n * Real.cos x + an q n ^ 2

/-- `z^N ∏_{n<N} (1 + a_n z)(1 + a_n/z)` as a polynomial. -/
noncomputable def PN (q : ℝ) (N : ℕ) : ℝ[X] := ∏ n ∈ range N, (1 + C (an q n) * X) * (X + C (an q n))

theorem an_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < an q n := pow_pos hq _

theorem PN_eval_shift (q : ℝ) (N : ℕ) (z : ℝ) :
    (PN q N).eval (q ^ 2 * z) * (q * z + q ^ (2 * N)) =
      q ^ (2 * N) * (PN q N).eval z * (1 + q ^ (2 * N + 1) * z) := by
  unfold PN an
  simp only [eval_prod, eval_mul, eval_add, eval_one, eval_C, eval_X, prod_mul_distrib]
  have hA : (∏ n ∈ range N, (1 + q ^ (2 * n + 1) * (q ^ 2 * z))) * (1 + q * z)
      = (∏ n ∈ range N, (1 + q ^ (2 * n + 1) * z)) * (1 + q ^ (2 * N + 1) * z) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [prod_range_succ, prod_range_succ]
      have e : 1 + q ^ (2 * N + 1) * (q ^ 2 * z) = 1 + q ^ (2 * (N + 1) + 1) * z := by ring
      rw [e]
      linear_combination (1 + q ^ (2 * (N + 1) + 1) * z) * ih
  have hB : (∏ n ∈ range N, (q ^ 2 * z + q ^ (2 * n + 1))) * (q * z + q ^ (2 * N))
      = q ^ (2 * N) * (∏ n ∈ range N, (z + q ^ (2 * n + 1))) * (q * z + 1) := by
    clear hA
    induction N with
    | zero => simp
    | succ N ih =>
      rw [prod_range_succ, prod_range_succ]
      have e : q ^ 2 * z + q ^ (2 * N + 1) = q * (q * z + q ^ (2 * N)) := by ring
      have e2 : q * z + q ^ (2 * (N + 1)) = q * (z + q ^ (2 * N + 1)) := by ring
      rw [e, e2]
      linear_combination (q ^ 2 * (z + q ^ (2 * N + 1))) * ih
  calc _ = (∏ n ∈ range N, (1 + q ^ (2 * n + 1) * (q ^ 2 * z))) *
        ((∏ n ∈ range N, (q ^ 2 * z + q ^ (2 * n + 1))) * (q * z + q ^ (2 * N))) := by ring
    _ = q ^ (2 * N) * (∏ n ∈ range N, (z + q ^ (2 * n + 1))) *
        ((∏ n ∈ range N, (1 + q ^ (2 * n + 1) * (q ^ 2 * z))) * (1 + q * z)) := by rw [hB]; ring
    _ = _ := by rw [hA]; ring

theorem PN_shift (q : ℝ) (N : ℕ) :
    (PN q N).comp (C (q ^ 2) * X) * (C q * X + C (q ^ (2 * N))) =
      C (q ^ (2 * N)) * PN q N * (1 + C (q ^ (2 * N + 1)) * X) := by
  refine Polynomial.funext fun z => ?_
  simp only [eval_mul, eval_comp, eval_add, eval_C, eval_X, eval_one]
  exact PN_eval_shift q N z

/-- The recursion of the coefficients. -/
theorem coeff_rec (q : ℝ) (N k : ℕ) :
    (PN q N).coeff (k + 1) * q ^ (2 * N) * (1 - q ^ (2 * k + 2)) =
      (PN q N).coeff k * (q ^ (2 * k + 1) - q ^ (4 * N + 1)) := by
  have h := congrArg (fun p : ℝ[X] => p.coeff (k + 1)) (PN_shift q N)
  have l : (PN q N).comp (C (q ^ 2) * X) * (C q * X + C (q ^ (2 * N)))
      = C q * ((PN q N).comp (C (q ^ 2) * X) * X)
        + C (q ^ (2 * N)) * (PN q N).comp (C (q ^ 2) * X) := by ring
  have r : C (q ^ (2 * N)) * PN q N * (1 + C (q ^ (2 * N + 1)) * X)
      = C (q ^ (2 * N)) * PN q N + C (q ^ (2 * N) * q ^ (2 * N + 1)) * (PN q N * X) := by
    rw [C_mul]; ring
  rw [l, r] at h
  simp only [coeff_add, coeff_C_mul, coeff_mul_X, comp_C_mul_X_coeff] at h
  linear_combination -h

theorem PN_reflect (q : ℝ) (N : ℕ) :
    reflect (2 * N) (PN q N) = PN q N ∧ (PN q N).natDegree ≤ 2 * N := by
  have h1 : ∀ a : ℝ, (1 + C a * X : ℝ[X]).natDegree ≤ 1 := by
    intro a
    refine natDegree_add_le_of_degree_le (by simp) ?_
    exact (natDegree_C_mul_X_pow_le a 1).trans_eq' (by rw [pow_one])
  have h2 : ∀ a : ℝ, (X + C a : ℝ[X]).natDegree ≤ 1 := by
    intro a; rw [natDegree_X_add_C]
  have hf : ∀ a : ℝ, reflect 2 ((1 + C a * X) * (X + C a)) = (1 + C a * X) * (X + C a) := by
    intro a
    have e1 : reflect 1 (1 + C a * X : ℝ[X]) = X + C a := by
      rw [reflect_add, reflect_one, reflect_C_mul, reflect_one_X]
      simp
    have e2 : reflect 1 (X + C a : ℝ[X]) = 1 + C a * X := by
      rw [reflect_add, reflect_one_X, reflect_C]
      simp
    have := reflect_mul (1 + C a * X) (X + C a) (h1 a) (h2 a)
    rw [show (1 : ℕ) + 1 = 2 from rfl] at this
    rw [this, e1, e2, mul_comm]
  induction N with
  | zero =>
    constructor
    · simp [PN, reflect_one]
    · simp [PN]
  | succ N ih =>
    have hd : ((1 + C (an q N) * X) * (X + C (an q N)) : ℝ[X]).natDegree ≤ 2 :=
      natDegree_mul_le_of_le (h1 _) (h2 _)
    have e : PN q (N + 1) = PN q N * ((1 + C (an q N) * X) * (X + C (an q N))) := by
      unfold PN; rw [prod_range_succ]
    have e2 : 2 * (N + 1) = 2 * N + 2 := by ring
    refine ⟨?_, ?_⟩
    · rw [e, e2, reflect_mul _ _ ih.2 hd, ih.1, hf]
    · rw [e, e2]; exact natDegree_mul_le_of_le ih.2 hd

theorem coeff_symm (q : ℝ) {N k : ℕ} (hk : k ≤ 2 * N) :
    (PN q N).coeff (2 * N - k) = (PN q N).coeff k := by
  have h := congrArg (fun p : ℝ[X] => p.coeff k) (PN_reflect q N).1
  simpa only [coeff_reflect, revAt_le hk] using h

/-- `c_{N+j}/c_N`, without the factor `q^{j²}`. -/
noncomputable def wN (q : ℝ) (N j : ℕ) : ℝ :=
  ∏ i ∈ range j, (1 - q ^ (2 * (N - i))) / (1 - q ^ (2 * (N + i + 1)))

theorem one_sub_pow_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : m ≠ 0) : 0 < 1 - q ^ m :=
  sub_pos.2 (pow_lt_one₀ hq.le hq1 hm)

theorem wN_nonneg {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (N j : ℕ) : 0 ≤ wN q N j := by
  refine prod_nonneg fun i _ => div_nonneg ?_ (one_sub_pow_pos hq hq1 (by omega)).le
  exact sub_nonneg.2 (pow_le_one₀ hq.le hq1.le)

theorem wN_le_one {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (N j : ℕ) : wN q N j ≤ 1 := by
  refine prod_le_one₀ (fun i _ => div_nonneg (sub_nonneg.2 (pow_le_one₀ hq.le hq1.le))
    (one_sub_pow_pos hq hq1 (by omega)).le) fun i _ => ?_
  rw [div_le_one (one_sub_pow_pos hq hq1 (by omega))]
  have : q ^ (2 * (N + i + 1)) ≤ q ^ (2 * (N - i)) :=
    pow_le_pow_of_le_one hq.le hq1.le (by omega)
  linarith

theorem coeff_center {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (N : ℕ) :
    ∀ j ≤ N, (PN q N).coeff (N + j) = (PN q N).coeff N * (q ^ (j ^ 2) * wN q N j) := by
  intro j
  induction j with
  | zero => intro _; simp [wN]
  | succ j ih =>
    intro hj
    have hr := coeff_rec q N (N + j)
    have hA : (0 : ℝ) < 1 - q ^ (2 * (N + j + 1)) := one_sub_pow_pos hq hq1 (by omega)
    have e1 : 2 * (N + j) + 2 = 2 * (N + j + 1) := by ring
    have e2 : q ^ (2 * (N + j) + 1) - q ^ (4 * N + 1)
        = q ^ (2 * N) * q ^ (2 * j + 1) * (1 - q ^ (2 * (N - j))) := by
      rw [mul_sub, mul_one, ← pow_add, ← pow_add]
      congr 2 <;> omega
    rw [e1, e2] at hr
    have h2 : (PN q N).coeff (N + j + 1) * (1 - q ^ (2 * (N + j + 1)))
        = (PN q N).coeff (N + j) * q ^ (2 * j + 1) * (1 - q ^ (2 * (N - j))) := by
      have hQ : q ^ (2 * N) ≠ 0 := (pow_pos hq _).ne'
      refine mul_left_cancel₀ hQ ?_
      linear_combination hr
    have e3 : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
    have e4 : wN q N (j + 1)
        = wN q N j * ((1 - q ^ (2 * (N - j))) / (1 - q ^ (2 * (N + j + 1)))) := by
      unfold wN; rw [prod_range_succ]
    rw [← Nat.add_assoc, eq_div_iff hA.ne' |>.2 h2, ih (by omega), e3, pow_add, e4]
    ring

/-- The normalised coefficient, zero beyond `N`. -/
noncomputable def RN (q : ℝ) (N j : ℕ) : ℝ := if j ≤ N then q ^ (j ^ 2) * wN q N j else 0

theorem RN_tendsto {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (j : ℕ) :
    Tendsto (fun N => RN q N j) atTop (𝓝 (q ^ (j ^ 2))) := by
  have h0 : Tendsto (fun m : ℕ => 1 - q ^ m) atTop (𝓝 1) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_sub 1
  have hw : Tendsto (fun N => wN q N j) atTop (𝓝 (∏ _i ∈ range j, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have h1 : Tendsto (fun N : ℕ => 2 * (N - i)) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b + i, fun a ha => by omega⟩
    have h2 : Tendsto (fun N : ℕ => 2 * (N + i + 1)) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
    have h3 := (h0.comp h1).div (h0.comp h2) one_ne_zero
    rw [div_one] at h3
    exact h3
  rw [prod_const_one] at hw
  have := hw.const_mul (q ^ (j ^ 2))
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop j] with N hN
  unfold RN; rw [if_pos hN]

theorem RN_le {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (N j : ℕ) : |RN q N j| ≤ q ^ j := by
  unfold RN
  split
  · rw [abs_of_nonneg (mul_nonneg (pow_nonneg hq.le _) (wN_nonneg hq hq1 N j))]
    refine (mul_le_of_le_one_right (pow_nonneg hq.le _) (wN_le_one hq hq1 N j)).trans ?_
    exact pow_le_pow_of_le_one hq.le hq1.le (Nat.le_self_pow two_ne_zero j)
  · rw [abs_zero]; exact pow_nonneg hq.le _

theorem summable_qabs {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Summable fun m : ℤ => q ^ m.natAbs := by
  have h := summable_geometric_of_lt_one hq.le hq1
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

/-- The theta series in `q`. -/
noncomputable def thq (q x : ℝ) : ℝ := ∑' m : ℤ, q ^ (m.natAbs ^ 2) * Real.cos (m * x)

noncomputable def FN (q : ℝ) (N : ℕ) (x : ℝ) : ℝ := ∏ n ∈ range N, fn q n x

open Complex in
/-- `F_N(x) = Re (e^{-iNx} P_N(e^{ix}))`. -/
theorem FN_eq_sum (q : ℝ) (N : ℕ) (x : ℝ) :
    FN q N x = ∑ k ∈ range (2 * N + 1), (PN q N).coeff k * Real.cos (((k : ℝ) - N) * x) := by
  set z : ℂ := Complex.exp (x * I) with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hzz : z + z⁻¹ = 2 * (Real.cos x : ℂ) := by
    rw [hz, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos, neg_mul]; ring
  have hP : aeval z (PN q N) = z ^ N * (FN q N x : ℂ) := by
    unfold PN FN
    rw [map_prod, Complex.ofReal_prod, show z ^ N = ∏ _n ∈ range N, z by
      rw [prod_const, card_range], ← prod_mul_distrib]
    refine prod_congr rfl fun n _ => ?_
    simp only [map_mul, map_add, map_one, aeval_C, aeval_X, Complex.coe_algebraMap, fn]
    have h1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    push_cast
    push_cast at hzz
    linear_combination ((an q n : ℂ) * z) * hzz - (an q n : ℂ) * h1
  have hS : aeval z (PN q N) = ∑ k ∈ range (2 * N + 1), ((PN q N).coeff k : ℂ) * z ^ k := by
    rw [aeval_eq_sum_range' (lt_of_le_of_lt (PN_reflect q N).2 (Nat.lt_succ_self _))]
    exact sum_congr rfl fun k _ => by rw [Complex.real_smul]
  have h : (FN q N x : ℂ) =
      ∑ k ∈ range (2 * N + 1), ((PN q N).coeff k : ℂ) * Complex.exp ((((k : ℝ) - N) * x : ℝ) * I) := by
    have e : ∀ k : ℕ, Complex.exp ((((k : ℝ) - N) * x : ℝ) * I) = z ^ k * (z ^ N)⁻¹ := by
      intro k
      rw [hz, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [e, ← mul_assoc]
    rw [← sum_mul, ← hS, hP]
    field_simp
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_sum] at h2
  rw [h2]
  exact sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The sum over `k = 0..2N` as a sum over `j ∈ ℤ`. -/
theorem FN_eq_tsum {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (N : ℕ) (x : ℝ) :
    FN q N x = (PN q N).coeff N * ∑' m : ℤ, RN q N m.natAbs * Real.cos (m * x) := by
  have hsupp : ∀ m : ℤ, m ∉ (range (2 * N + 1)).image (fun k : ℕ => (k : ℤ) - N) →
      RN q N m.natAbs * Real.cos (m * x) = 0 := by
    intro m hm
    have : ¬ m.natAbs ≤ N := by
      intro h
      refine hm (mem_image.2 ⟨(m + N).toNat, mem_range.2 (by omega), by omega⟩)
    unfold RN; rw [if_neg this, zero_mul]
  rw [tsum_eq_sum hsupp, sum_image (fun a _ b _ h => by omega), mul_sum, FN_eq_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have hR : (PN q N).coeff k = (PN q N).coeff N * RN q N ((k : ℤ) - N).natAbs := by
    have hj : ((k : ℤ) - N).natAbs ≤ N := by omega
    unfold RN
    rw [if_pos hj, ← coeff_center hq hq1 N _ hj]
    rcases le_or_gt N k with h | h
    · congr 1; omega
    · have e : N + ((k : ℤ) - N).natAbs = 2 * N - k := by omega
      rw [e, coeff_symm q (by omega)]
  have ec : (((k : ℤ) - N : ℤ) : ℝ) = (k : ℝ) - N := by push_cast; ring
  rw [hR, ec, mul_assoc]

theorem tendsto_RN_sum {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (x : ℝ) :
    Tendsto (fun N => ∑' m : ℤ, RN q N m.natAbs * Real.cos (m * x)) atTop (𝓝 (thq q x)) := by
  refine tendsto_tsum_of_dominated_convergence (summable_qabs hq hq1)
    (fun m => (RN_tendsto hq hq1 _).mul_const _) (Eventually.of_forall fun N m => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (RN_le hq hq1 _ _)

/-! ### The infinite product -/

theorem one_sub_sq_le_fn {q : ℝ} (hq : 0 < q) (n : ℕ) (x : ℝ) : (1 - an q n) ^ 2 ≤ fn q n x := by
  have h := mul_nonneg (an_pos hq n).le (by linarith [Real.neg_one_le_cos x] : 0 ≤ 1 + Real.cos x)
  unfold fn; nlinarith

theorem an_le {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : an q n ≤ q :=
  (pow_le_pow_of_le_one hq.le hq1.le (by omega : 1 ≤ 2 * n + 1)).trans_eq (pow_one q)

theorem fn_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) (x : ℝ) : 0 < fn q n x :=
  lt_of_lt_of_le (pow_pos (by linarith [an_le hq hq1 n]) 2) (one_sub_sq_le_fn hq n x)

theorem summable_an {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : Summable (an q) := by
  have h := (summable_geometric_of_lt_one (sq_nonneg q)
    (pow_lt_one₀ hq.le hq1 two_ne_zero)).mul_left q
  refine h.congr fun n => ?_
  unfold an; rw [pow_add, pow_mul, pow_one, mul_comm]

theorem summable_logfn {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (x : ℝ) :
    Summable fun n => Real.log (fn q n x) := by
  have e : ∀ n, Real.log (fn q n x) = Real.log (1 + (2 * an q n * Real.cos x + an q n ^ 2)) := by
    intro n; unfold fn; ring_nf
  simp_rw [e]
  refine Real.summable_log_one_add_of_summable ?_
  refine Summable.of_norm_bounded ((summable_an hq hq1).mul_left 3) fun n => ?_
  have h0 := (an_pos hq n).le
  have h1 : an q n ≤ 1 := (an_le hq hq1 n).trans hq1.le
  have hc := Real.abs_cos_le_one x
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * an q n), abs_of_nonneg (sq_nonneg (an q n))]
  nlinarith

noncomputable def Lq (q x : ℝ) : ℝ := ∑' n, Real.log (fn q n x)

theorem tendsto_FN {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (x : ℝ) :
    Tendsto (fun N => FN q N x) atTop (𝓝 (Real.exp (Lq q x))) := by
  have h := (summable_logfn hq hq1 x).hasSum.tendsto_sum_nat
  refine ((Real.continuous_exp.tendsto _).comp h).congr fun N => ?_
  simp only [Function.comp, FN, Real.exp_sum]
  exact prod_congr rfl fun n _ => Real.exp_log (fn_pos hq hq1 n x)

/-- **Triple product, ratio form.** -/
theorem thq_mul_exp {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (x y : ℝ) :
    thq q x * Real.exp (Lq q y) = thq q y * Real.exp (Lq q x) := by
  have h1 := (tendsto_RN_sum hq hq1 x).mul (tendsto_FN hq hq1 y)
  have h2 := (tendsto_RN_sum hq hq1 y).mul (tendsto_FN hq hq1 x)
  refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
  rw [FN_eq_tsum hq hq1 N x, FN_eq_tsum hq hq1 N y]; ring

end UVLean.Rp
