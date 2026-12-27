/- Reply 14, section 3.3: `tail_exists`. For small `a`, one tail `tl` with `TailFor2`, and heads of both
   theories over the SAME `tl`, with `HeadFor`; all sides of the levels `≤ k` are `≥ a^{-26ν}`, and the
   number of cells of every torus of the tail is `≤ a^{-4}`. -/
import LongTable.Module8Stmts2
import LongTable.Params2
import LongTable.TailNum

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- the exponent `r₁ + min(i, k-1)·r` of the level `i + 1`. -/
def tt (r1 rr k i : ℕ) : ℕ := r1 + min i (k - 1) * rr

/-- The tail of the tori: `m i = 2^{j - tt i} · (L₀, L₀, M₀)`, block `2^r` for `i+1 < k`, `1` after. -/
def mkTail (j r1 rr k L₀ M₀ : ℕ) (hL : 0 < L₀) (hM : 0 < M₀) (hr : r1 + (k - 1) * rr ≤ j) : Chain.Tail where
  m i μ := 2 ^ (j - tt r1 rr k i) * (![L₀, L₀, M₀] : Fin 3 → ℕ) μ
  N i := if i + 1 < k then 2 ^ rr else 1
  h i μ := by
    by_cases hi : i + 1 < k
    · have e1 : min i (k - 1) = i := min_eq_left (by omega)
      have e2 : min (i + 1) (k - 1) = i + 1 := min_eq_left (by omega)
      have h1 : (i + 1) * rr ≤ (k - 1) * rr := Nat.mul_le_mul_right _ (by omega)
      have h2 : (i + 1) * rr = i * rr + rr := by ring
      have : j - tt r1 rr k i = rr + (j - tt r1 rr k (i + 1)) := by
        simp only [tt, e1, e2]; omega
      simp only [hi, if_true, this, pow_add]; ring
    · have e1 : min i (k - 1) = k - 1 := min_eq_right (by omega)
      have e2 : min (i + 1) (k - 1) = k - 1 := min_eq_right (by omega)
      simp only [hi, if_false, tt, e1, e2]; ring
  ne i μ := ⟨by
    have : 0 < (![L₀, L₀, M₀] : Fin 3 → ℕ) μ := by fin_cases μ <;> simp [hL, hM]
    exact (Nat.mul_pos (by positivity) this).ne'⟩

theorem mkTail_TailFor (j r1 rr k L₀ M₀ hL hM hr) (a : ℝ) (hk : k = Params.kk a) (hrr : rr = Params.rr a) :
    TailFor2 a (mkTail j r1 rr k L₀ M₀ hL hM hr) := by
  intro i
  subst hk hrr
  simp only [mkTail, Params.NN]

/-- The head of theory `θ` over `mkTail`. -/
def mkHead (j r1 rr k L₀ M₀ : ℕ) (hL : 0 < L₀) (hM : 0 < M₀) (hr : r1 + (k - 1) * rr ≤ j) (θ : Bool) :
    Chain.Head (mkTail j r1 rr k L₀ M₀ hL hM hr) where
  L := 2 ^ (j + θ.toNat) * L₀
  Nt := 2 ^ (j + θ.toNat) * M₀
  N0 := (if θ then 2 else 1) * 2 ^ r1
  hL := ⟨by positivity⟩
  hNt := ⟨by positivity⟩
  h0 μ := by
    have hr1 : r1 ≤ j := by
      have : r1 ≤ r1 + (k - 1) * rr := Nat.le_add_right _ _
      omega
    have e0 : tt r1 rr k 0 = r1 := by simp [tt]
    have e1 : (2:ℕ) ^ j = 2 ^ r1 * 2 ^ (j - r1) := by rw [← pow_add]; congr 1; omega
    fin_cases μ <;> cases θ <;>
      simp [Chain.n3, mkTail, e0, e1, pow_succ, Bool.toNat] <;> ring

theorem mkHead_HeadFor (j r1 rr k L₀ M₀ hL hM hr) (θ : Bool) (c l0 : ℝ) (hr1 : r1 = Params.r1 (tau c l0 j)) :
    HeadFor c l0 L₀ M₀ j θ (mkHead j r1 rr k L₀ M₀ hL hM hr θ) := by
  refine ⟨rfl, rfl, ?_⟩
  subst hr1
  simp [mkHead, Params.N1]

/-- **`tail_exists`.** -/
theorem tail_exists (L₀ M₀ : ℕ) (hL : 0 < L₀) (hM : 0 < M₀) (c : ℝ) (hc : 0 < c) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ →
      ∃ (tl : Chain.Tail) (hdI hdII : Chain.Head tl), TailFor2 (tau c l0 j) tl ∧
        HeadFor c l0 L₀ M₀ j false hdI ∧ HeadFor c l0 L₀ M₀ j true hdII ∧
        (∀ i, ∀ μ, (tau c l0 j) ^ (-(26 * (nn : ℝ))) ≤ (tl.m i μ : ℝ)) ∧
        (∀ i, (cells (tl.m i) : ℝ) ≤ (tau c l0 j) ^ (-4 : ℤ)) := by
  have hδ : (0 : ℝ) < (eps : ℝ) - 26 * nn := by
    have : (26 * (nn : ℝ)) < eps := by exact_mod_cast J1_sides
    linarith
  set δ : ℝ := (eps : ℝ) - 26 * nn with hδdef
  set L : ℝ := Real.logb 2 (4 / c) / δ with hLdef
  have hW : (0 : ℝ) < c ^ 3 * L₀ ^ 2 * M₀ + 1 := by positivity
  refine ⟨min (min 1 ((2 : ℝ) ^ (-L))) (1 / (c ^ 3 * L₀ ^ 2 * M₀ + 1)), by positivity, ?_⟩
  intro l0 hl0 j ha
  have hl1 : (1 : ℝ) ≤ l0 := hl0.1
  have hs0 : 0 < Real.sqrt l0 := Real.sqrt_pos.2 (by linarith)
  have hs1 : 1 ≤ Real.sqrt l0 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hl1
  set a := tau c l0 j with hadef
  have haj : a = c / Real.sqrt l0 / 2 ^ j := rfl
  have hapos : 0 < a := by rw [haj]; positivity
  have ha1 : a < 1 := lt_of_lt_of_le ha ((min_le_left _ _).trans (min_le_left _ _))
  have ha2 : a < (2 : ℝ) ^ (-L) := lt_of_lt_of_le ha ((min_le_left _ _).trans (min_le_right _ _))
  have ha3 : a < 1 / (c ^ 3 * L₀ ^ 2 * M₀ + 1) := lt_of_lt_of_le ha (min_le_right _ _)
  have hℓ0 := Params.ell_pos hapos ha1
  set ℓ := Params.ell a with hℓdef
  have hℓ : (2 : ℝ) ^ ℓ = 1 / a := by
    rw [hℓdef, Params.ell]; exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hLℓ : L ≤ ℓ := by
    have : (2 : ℝ) ^ L ≤ 1 / a := by
      rw [le_div_iff₀ hapos]
      have h3 : a * 2 ^ L ≤ 2 ^ (-L) * 2 ^ L := mul_le_mul_of_nonneg_right ha2.le (by positivity)
      rw [← Real.rpow_add (by norm_num)] at h3
      nlinarith [h3, show (2:ℝ)^(-L) * 2^L = 1 by rw [← Real.rpow_add (by norm_num)]; simp]
    rw [← hℓ] at this
    exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 this
  have hδℓ : 4 / c ≤ (2 : ℝ) ^ (δ * ℓ) := by
    have h1 : (2 : ℝ) ^ (δ * L) ≤ 2 ^ (δ * ℓ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hLℓ hδ.le)
    have h2 : δ * L = Real.logb 2 (4 / c) := by rw [hLdef]; field_simp
    rw [h2, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
    exact h1
  have hbe := Params.block_exp_le hapos ha1
  set t : ℕ := Params.r1 a + (Params.kk a - 1) * Params.rr a with htdef
  have hki := Params.key_ineq (t := t) hc hl0 hapos haj hℓ hℓ0 hδℓ (by simpa [htdef] using hbe)
  have hnn0 : (0 : ℝ) ≤ nn := by norm_num [nn, eps, n1]
  have hge1 : (1 : ℝ) ≤ 2 ^ (26 * (nn : ℝ) * ℓ) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have htj : t ≤ j := by
    have : (2 : ℝ) ^ t ≤ 2 ^ j := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t]
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  have hr : Params.r1 a + (Params.kk a - 1) * Params.rr a ≤ j := htj
  refine ⟨mkTail j (Params.r1 a) (Params.rr a) (Params.kk a) L₀ M₀ hL hM hr,
    mkHead j (Params.r1 a) (Params.rr a) (Params.kk a) L₀ M₀ hL hM hr false,
    mkHead j (Params.r1 a) (Params.rr a) (Params.kk a) L₀ M₀ hL hM hr true,
    mkTail_TailFor _ _ _ _ _ _ _ _ _ a rfl rfl,
    mkHead_HeadFor _ _ _ _ _ _ _ _ _ _ c l0 rfl, mkHead_HeadFor _ _ _ _ _ _ _ _ _ _ c l0 rfl, ?_, ?_⟩
  · intro i μ
    have hneg : a ^ (-(26 * (nn : ℝ))) = (2 : ℝ) ^ (26 * (nn : ℝ) * ℓ) := by
      rw [Real.rpow_neg hapos.le, ← Real.inv_rpow hapos.le, ← one_div, ← hℓ, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hneg]
    have hti : tt (Params.r1 a) (Params.rr a) (Params.kk a) i ≤ t := by
      simp only [tt, htdef]
      have : min i (Params.kk a - 1) ≤ Params.kk a - 1 := min_le_right _ _
      have := Nat.mul_le_mul_right (Params.rr a) this
      omega
    have h2t : (0 : ℝ) < 2 ^ t := by positivity
    have hjt : (2 : ℝ) ^ j = 2 ^ (j - t) * 2 ^ t := by rw [← pow_add]; congr 1; omega
    have h4 : (2 : ℝ) ^ (26 * (nn : ℝ) * ℓ) ≤ 2 ^ (j - t) := by
      rw [hjt] at hki
      exact le_of_mul_le_mul_right hki h2t
    have h5 : (2 : ℝ) ^ (j - t) ≤ 2 ^ (j - tt (Params.r1 a) (Params.rr a) (Params.kk a) i) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hb : (1 : ℝ) ≤ (((![L₀, L₀, M₀] : Fin 3 → ℕ) μ : ℕ) : ℝ) := by
      have : 0 < (![L₀, L₀, M₀] : Fin 3 → ℕ) μ := by fin_cases μ <;> simp [hL, hM]
      exact_mod_cast this
    simp only [mkTail]
    push_cast
    calc (2 : ℝ) ^ (26 * (nn : ℝ) * ℓ) ≤ 2 ^ (j - tt (Params.r1 a) (Params.rr a) (Params.kk a) i) := h4.trans h5
      _ = 2 ^ (j - tt (Params.r1 a) (Params.rr a) (Params.kk a) i) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  · intro i
    have h2j : (2 : ℝ) ^ j ≤ c / a := by
      have : (2 : ℝ) ^ j = c / Real.sqrt l0 / a := by rw [haj]; field_simp
      rw [this]
      calc c / Real.sqrt l0 / a ≤ c / 1 / a := by
            gcongr
      _ = c / a := by simp
    have hm : ∀ μ, (((mkTail j (Params.r1 a) (Params.rr a) (Params.kk a) L₀ M₀ hL hM hr).m i μ : ℕ) : ℝ) ≤
        2 ^ j * (((![L₀, L₀, M₀] : Fin 3 → ℕ) μ : ℕ) : ℝ) := by
      intro μ
      simp only [mkTail]
      push_cast
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hcell : (cells ((mkTail j (Params.r1 a) (Params.rr a) (Params.kk a) L₀ M₀ hL hM hr).m i) : ℝ) ≤
        (2 ^ j) ^ 3 * (L₀ ^ 2 * M₀) := by
      unfold cells
      push_cast
      calc _ ≤ (2 ^ j * (L₀ : ℝ)) * (2 ^ j * L₀) * (2 ^ j * M₀) := by
            apply mul_le_mul (mul_le_mul (by simpa using hm 0) (by simpa using hm 1) (by positivity) (by positivity))
              (by simpa using hm 2) (by positivity) (by positivity)
        _ = _ := by ring
    refine hcell.trans ?_
    have h3 : ((2 : ℝ) ^ j) ^ 3 ≤ (c / a) ^ 3 := pow_le_pow_left₀ (by positivity) h2j 3
    have h4 : (c / a) ^ 3 * (L₀ ^ 2 * M₀) ≤ a ^ (-4 : ℤ) := by
      have hw : c ^ 3 * L₀ ^ 2 * M₀ * a ≤ 1 := by
        have := (lt_div_iff₀ hW).1 ha3
        nlinarith [this]
      rw [zpow_neg, zpow_ofNat, div_pow]
      have h4a : (0 : ℝ) < a ^ 4 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < a ^ 3), ← one_div, div_mul_eq_mul_div, le_div_iff₀ h4a]
      have h5 : a ^ 4 = a ^ 3 * a := by ring
      rw [h5]
      nlinarith [pow_pos hapos 3, mul_pos (pow_pos hapos 3) hapos]
    exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans h4

end Stmt2
end UVLean
