/- Theorem 8a, step 1: the bound on `η_i` along the chain (pure real analysis). -/
import Mathlib

open Finset

namespace UVLean
namespace EtaChain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- the algebra of one step, with `x = N^700`, `y = N^1300` as variables -/
theorem eta_alg {N x y P W q τ A g η η' s : ℝ} (hN : 16 ≤ N) (hs : s ^ 2 = N) (hs4 : 4 ≤ s)
    (hx1 : 1 ≤ x) (hNx : N * x ≤ y) (hy4 : 4 ≤ y) (hP0 : 0 ≤ P) (hPN : 4 * P ≤ s)
    (hPW : 2 * P ≤ W) (hW : 1 ≤ W) (hq : 0 ≤ q) (hτ : τ ≤ 1) (hg : 0 ≤ g) (hη : 0 ≤ η)
    (A' : ℝ) (hA : 0 ≤ A) (hA'0 : 0 ≤ A') (hAq : q ≤ A) (hAA : A * A = A' * q)
    (hPA : P * A ≤ A' / 2)
    (hslack : x * y * (g + (A + N * x * g)) ≤ τ)
    (hbd : η ≤ A + N * x * g)
    (hstep : η' ≤ P * η + x * g + x * η ^ 2) :
    η' ≤ A' + N * x * (s * g) := by
  have hN0 : 0 < N := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  set B := N * x * g with hB
  have hB0 : 0 ≤ B := by positivity
  have hxy0 : 0 < x * y := by positivity
  have h2000 : x * y * (A + B + g) ≤ 1 := by
    calc x * y * (A + B + g) = x * y * (g + (A + B)) := by ring
      _ ≤ τ := hslack
      _ ≤ 1 := hτ
  have hNA : x * y * A ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hxy0.le) h2000
  have hNq : x * y * q ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hAq hxy0.le) hNA
  have hxq : x * q ≤ 1 / 4 := by
    have hxq0 : 0 ≤ x * q := by positivity
    have h1 : x * q * y ≤ 1 := by
      have : x * q * y = x * y * q := by ring
      linarith
    have := mul_le_mul_of_nonneg_left hy4 hxq0
    linarith
  have hxA : 2 * x * (A * A) ≤ A' / 2 := by
    calc 2 * x * (A * A) = A' * (2 * (x * q)) := by rw [hAA]; ring
      _ ≤ A' * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hA'0
      _ = A' / 2 := by ring
  have hPB : P * B ≤ s / 4 * B := mul_le_mul_of_nonneg_right (by linarith) hB0
  have hxg : x * g ≤ B / 16 := by
    have e : B = N * (x * g) := by rw [hB]; ring
    have h0 : 0 ≤ x * g := by positivity
    have := mul_le_mul_of_nonneg_right hN h0
    linarith
  have hBB : 2 * x * (B * B) ≤ 2 * B := by
    have h1 : N * x * x * g ≤ 1 := by
      have h3 : N * x * x ≤ y * x := mul_le_mul_of_nonneg_right hNx hx0.le
      have h4 := mul_le_mul_of_nonneg_right h3 hg
      have h5 : x * y * g ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (by linarith [hB0]) hxy0.le) h2000
      linarith [show y * x * g = x * y * g by ring]
    have e : x * (B * B) = B * (N * x * x * g) := by rw [hB]; ring
    have := mul_le_mul_of_nonneg_left h1 hB0
    linarith
  have hsq : η ^ 2 ≤ 2 * (A * A) + 2 * (B * B) := by nlinarith [sq_nonneg (A - B)]
  have key : η' ≤ P * (A + B) + x * g + x * (2 * (A * A) + 2 * (B * B)) := by
    refine hstep.trans ?_
    have h1 : P * η ≤ P * (A + B) := mul_le_mul_of_nonneg_left hbd hP0
    have h2 : x * η ^ 2 ≤ x * (2 * (A * A) + 2 * (B * B)) := mul_le_mul_of_nonneg_left hsq hx0.le
    linarith
  have hfin : N * x * (s * g) = s * B := by rw [hB]; ring
  rw [hfin]
  have h6 := mul_nonneg hB0 (show (0:ℝ) ≤ s - 4 by linarith)
  have e2 : x * (2 * (A * A) + 2 * (B * B)) = 2 * x * (A * A) + 2 * x * (B * B) := by ring
  nlinarith [h6]

/-- one step of the induction -/
theorem eta_step {N P W q τ A g η η' : ℝ} {n : ℕ} (hN : 16 ≤ N) (hP0 : 0 ≤ P) (hPN : 4 * P ≤ Real.sqrt N)
    (hPW : 2 * P ≤ W) (hW : 1 ≤ W) (hq : 0 ≤ q) (hτ : τ ≤ 1) (hg : 0 ≤ g) (hη : 0 ≤ η)
    (hA : A = W ^ (2 ^ n) * q)
    (hslack : N ^ 2000 * (g + (A + N ^ 701 * g)) ≤ τ)
    (hbd : η ≤ A + N ^ 701 * g)
    (hstep : η' ≤ P * η + N ^ 700 * g + N ^ 700 * η ^ 2) :
    η' ≤ W ^ (2 ^ (n + 1)) * q + N ^ 701 * (Real.sqrt N * g) := by
  have hN1 : 1 ≤ N := by linarith
  have hs4 : 4 ≤ Real.sqrt N := by
    rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hN
  have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have e1 : N ^ 701 = N * N ^ 700 := by rw [← pow_succ']
  have e2 : N ^ 2000 = N ^ 700 * N ^ 1300 := by rw [← pow_add]
  have hNx : N * N ^ 700 ≤ N ^ 1300 := by
    rw [← e1]; exact pow_le_pow_right₀ hN1 (by norm_num)
  have hx1 : 1 ≤ N ^ 700 := one_le_pow₀ hN1
  have hy4 : (4 : ℝ) ≤ N ^ 1300 := by
    calc (4 : ℝ) ≤ N := by linarith
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 1300 := pow_le_pow_right₀ hN1 (by norm_num)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAq : q ≤ A := by rw [hA]; exact le_mul_of_one_le_left hq (one_le_pow₀ hW)
  have hA'0 : 0 ≤ W ^ (2 ^ (n + 1)) * q := by positivity
  have hAA : A * A = (W ^ (2 ^ (n + 1)) * q) * q := by
    rw [hA, pow_succ, pow_mul]; ring
  have hPA : P * A ≤ (W ^ (2 ^ (n + 1)) * q) / 2 := by
    have : W ^ (2 ^ n + 1) ≤ W ^ (2 ^ (n + 1)) := by
      apply pow_le_pow_right₀ hW
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have h3 : P * W ^ (2 ^ n) ≤ W / 2 * W ^ (2 ^ n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc P * A = (P * W ^ (2 ^ n)) * q := by rw [hA]; ring
      _ ≤ (W / 2 * W ^ (2 ^ n)) * q := mul_le_mul_of_nonneg_right h3 hq
      _ = (W ^ (2 ^ n + 1) / 2) * q := by rw [pow_succ]; ring
      _ ≤ (W ^ (2 ^ (n + 1)) / 2) * q := by gcongr
      _ = (W ^ (2 ^ (n + 1)) * q) / 2 := by ring
  rw [e1] at hslack hbd ⊢
  rw [e2] at hslack
  exact eta_alg hN hs2 hs4 hx1 hNx hy4 hP0 hPN hPW hW hq hτ hg hη _ hA0 hA'0 hAq hAA hPA hslack hbd hstep

/-- the whole induction -/
theorem eta_chain {N P W q τ : ℝ} {k : ℕ} {η g : ℕ → ℝ} (hN : 16 ≤ N) (hP0 : 0 ≤ P)
    (hPN : 4 * P ≤ Real.sqrt N) (hPW : 2 * P ≤ W) (hW : 1 ≤ W) (hq : 0 ≤ q) (hτ : τ ≤ 1)
    (hη0 : ∀ i, 1 ≤ i → 0 ≤ η i) (hg0 : ∀ i, 1 ≤ i → 0 ≤ g i)
    (hgs : ∀ i, 1 ≤ i → i < k → g (i + 1) = Real.sqrt N * g i)
    (hstep : ∀ i, 1 ≤ i → i < k → N ^ 2000 * (g i + η i) ≤ τ →
      η (i + 1) ≤ P * η i + N ^ 700 * g i + N ^ 700 * η i ^ 2)
    (hslack : ∀ i, 1 ≤ i → i < k → N ^ 2000 * (g i + (W ^ (2 ^ i) * q + N ^ 701 * g i)) ≤ τ)
    (hη1 : η 1 ≤ W ^ (2 ^ 1) * q + N ^ 701 * g 1) :
    ∀ i, 1 ≤ i → i ≤ k → η i ≤ W ^ (2 ^ i) * q + N ^ 701 * g i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; exact hη1
  | succ i hi ih =>
    intro hik
    have ih' := ih (by omega)
    have hlt : i < k := by omega
    have hsl := hslack i hi hlt
    have hH : N ^ 2000 * (g i + η i) ≤ τ := by
      refine le_trans ?_ hsl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    rw [hgs i hi hlt]
    exact eta_step hN hP0 hPN hPW hW hq hτ (hg0 i hi) (hη0 i hi) rfl hsl ih' (hstep i hi hlt hH)

end EtaChain
end UVLean
