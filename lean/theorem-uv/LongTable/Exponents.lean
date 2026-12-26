/- Theorem UV, module 1: the exponent arithmetic of Section 0.3 and Table J1 (parameter rows), and the
  divisibility of the block sides. Everything is in exact rational arithmetic.
  Only the rows of Table J1 that the text states in closed form are here (the seven parameter
  inequalities, the value of k_max, the block count). The other rows of J1 (powers of N with
  `pl` charged as N^{1/4}) are not stated in the text as formulas; they come from the author's program. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace UVLean

/-- n₁ = 1/20000. -/
def n1 : ℚ := 1 / 20000
/-- ε = n₁/20. -/
def eps : ℚ := n1 / 20
/-- n = ε/20000. -/
def nn : ℚ := eps / 20000
/-- θ' = ε/5. -/
def theta' : ℚ := eps / 5
/-- The largest number of levels. -/
def kmax : ℕ := 7999580000

theorem eps_val : eps = 1 / 400000 := by norm_num [eps, n1]
theorem nn_val : nn = 1 / 8000000000 := by norm_num [nn, eps, n1]

/-- k_max = (1 - ε - n₁)/n, exactly. -/
theorem kmax_eq : (kmax : ℚ) = (1 - eps - n1) / nn := by norm_num [kmax, nn, eps, n1]

/-- first step: 2000 n₁ (1.01) + 1/5 < 1/2 (the value is 0.301). -/
theorem J1_first : 2000 * n1 * (101 / 100) + 1 / 5 < 1 / 2 := by norm_num [n1]
/-- exponent of η₁: 1/2 - 702 n₁ (1.01) > 0.46 (the value is 0.464549). -/
theorem J1_eta : (46 / 100 : ℚ) < 1 / 2 - 702 * n1 * (101 / 100) := by norm_num [n1]
/-- noise step: 2000 n₁ (1.01) + 1/5 < 0.4646. -/
theorem J1_noise : 2000 * n1 * (101 / 100) + 1 / 5 < 4646 / 10000 := by norm_num [n1]
/-- later steps: 2701 n + ε/5 < ε/2. -/
theorem J1_later : 2701 * nn + eps / 5 < eps / 2 := by norm_num [nn, eps, n1]
/-- S(c): 4n < ε/5. -/
theorem J1_Sc : 4 * nn < eps / 5 := by norm_num [nn, eps, n1]
/-- torus sides: 26 n < ε. -/
theorem J1_sides : 26 * nn < eps := by norm_num [nn, eps, n1]
/-- Part H: 3ε + 4n < n₁/2. -/
theorem J1_H : 3 * eps + 4 * nn < n1 / 2 := by norm_num [nn, eps, n1]
/-- Part H: 3ε = 0.15 n₁. -/
theorem H_three_eps : 3 * eps = 15 / 100 * n1 := by unfold eps; ring
/-- Part H: the exponent n₁ - 3ε - 3n is at least n₁/2, so the error is `≤ a^{n₁/2}`. -/
theorem H_exponent : n1 / 2 ≤ n1 - 3 * eps - 3 * nn := by norm_num [nn, eps, n1]
/-- Part H: the rate n₁/2 beats the claimed θ = n₁/5 = 10⁻⁵ (the theorem asks for 10⁻⁵). -/
theorem H_theta : n1 / 5 = 1 / 100000 ∧ n1 / 5 < n1 / 2 := by norm_num [n1]

/-! ## The block count

`a = τ₀ 2^{-j}`, `ℓ = log₂(1/a) = j - log₂ τ₀`. `N₁ = 2^{r₁}` with `a^{-n₁} ≤ N₁ < 2a^{-n₁}` means
`n₁ ℓ ≤ r₁ < n₁ ℓ + 1`; likewise `n ℓ ≤ r < n ℓ + 1`. The number `k` is the least integer `≥ 1` with
`a N₁ N^{k-1} ≥ a^ε / N`, that is `r₁ + k r ≥ (1 - ε) ℓ`. -/

/-- `k ≤ k_max`, and the total block exponent `r₁ + (k-1) r` is below `max ((1-ε)ℓ) (n₁ ℓ + 1)`. -/
theorem block_count {ℓ : ℝ} (hℓ : 0 < ℓ) {r₁ r k : ℕ}
    (h1 : (n1 : ℝ) * ℓ ≤ r₁) (h1' : (r₁ : ℝ) < n1 * ℓ + 1)
    (h2 : (nn : ℝ) * ℓ ≤ r)
    (hk : 1 ≤ k) (hmin : 2 ≤ k → (r₁ : ℝ) + (k - 1 : ℕ) * r < (1 - eps) * ℓ) :
    k ≤ kmax ∧ ((r₁ : ℝ) + (k - 1 : ℕ) * r ≤ max ((1 - eps) * ℓ) (n1 * ℓ + 1)) := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨by norm_num [kmax], ?_⟩
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    exact (h1'.le).trans (le_max_right _ _)
  · have h3 := hmin h
    refine ⟨?_, h3.le.trans (le_max_left _ _)⟩
    -- (k-1) n ℓ ≤ (k-1) r < (1 - ε - n₁) ℓ
    have hn : (0 : ℝ) < nn := by norm_num [nn, eps, n1]
    have h4 : ((k - 1 : ℕ) : ℝ) * (nn * ℓ) ≤ ((k - 1 : ℕ) : ℝ) * r :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    have h5 : ((k - 1 : ℕ) : ℝ) * (nn * ℓ) < (1 - eps - n1) * ℓ := by linarith
    have h6 : ((k - 1 : ℕ) : ℝ) * nn < 1 - eps - n1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hℓ.le
      linarith
    have h7 : ((k - 1 : ℕ) : ℝ) < (kmax : ℝ) := by
      have : (kmax : ℝ) = (1 - eps - n1) / nn := by exact_mod_cast kmax_eq
      rw [this, lt_div_iff₀ hn]
      exact h6
    have h8 : k - 1 < kmax := by exact_mod_cast h7
    omega

/-- The total block exponent is at most `j - 1` for all large `j`: with `ℓ = j - L` (`L = log₂ τ₀`)
and `j ≥ (3 + |L|)/ε`, both `(1-ε)ℓ` and `n₁ ℓ + 1` are at most `j - 1`. So all sides are divisible. -/
theorem block_le_j {L j : ℝ} (hj : (3 + |L|) / eps ≤ j) :
    max ((1 - eps) * (j - L)) (n1 * (j - L) + 1) ≤ j - 1 := by
  have he : (0 : ℝ) < eps := by norm_num [eps, n1]
  have he1 : (eps : ℝ) = 1 / 400000 := by rw [eps_val]; push_cast; norm_num
  have hn1 : (n1 : ℝ) = 1 / 20000 := by norm_num [n1]
  have h0 : 3 + |L| ≤ eps * j := by
    rw [div_le_iff₀ he] at hj; linarith
  have hL := abs_nonneg L
  have hLl := neg_abs_le L
  have hLu := le_abs_self L
  have hjp : 0 ≤ j := by
    by_contra hc
    have : j < 0 := not_le.1 hc
    nlinarith
  rw [max_le_iff]
  constructor
  · nlinarith
  · rw [he1] at h0
    rw [hn1]
    nlinarith

end UVLean

#print axioms UVLean.block_count
#print axioms UVLean.block_le_j
#print axioms UVLean.kmax_eq
