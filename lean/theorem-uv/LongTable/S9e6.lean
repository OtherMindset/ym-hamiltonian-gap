/- Reply 22, job E (part 6): the decay theorem for the cluster expansion.  No `sorry`. -/
import LongTable.S9e5

open Finset Relation Classical

namespace UVLean
namespace Cluster
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {Λ : Type*} [Fintype Λ] {adj : Λ → Λ → Prop} {w : Finset Λ → ℝ} {θ : ℝ}

theorem geom_quarter (k : ℕ) : ∑ i ∈ Finset.Icc 1 k, (1 / 4 : ℝ) ^ i ≤ 1 / 3 := by
  have : ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (1 / 4 : ℝ) ^ i = 1 / 3 - 1 / 3 * (1 / 4) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
      ring
  rw [this k]
  have : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
  linarith

theorem term_bound (Δ : ℕ) (b β : ℝ) (hb : 0 ≤ b) (hβ : β = 8 * (Δ + 1) * b) {i k : ℕ} (hi : 1 ≤ i)
    (hik : i ≤ k) :
    (i * (Δ + 1) : ℝ) * β ^ (k - i + 1) * b ^ i ≤ β ^ (k + 1) * (1 / 4) ^ i := by
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have h2 : (i : ℝ) ≤ 2 ^ i := by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le
  have h3 : ((Δ : ℝ) + 1) ≤ ((Δ : ℝ) + 1) ^ i :=
    le_self_pow₀ (by have : (0:ℝ) ≤ Δ := by positivity
                     linarith) (by omega)
  have h4 : (i * (Δ + 1) : ℝ) ≤ 2 ^ i * ((Δ : ℝ) + 1) ^ i :=
    mul_le_mul h2 h3 (by positivity) (by positivity)
  have h5 : β ^ (k + 1) * (1 / 4) ^ i = β ^ (k - i + 1) * (2 ^ i * ((Δ : ℝ) + 1) ^ i * b ^ i) := by
    have e : k + 1 = (k - i + 1) + i := by omega
    rw [e, pow_add, hβ]
    have : ((8 : ℝ) * (Δ + 1) * b) ^ i * (1 / 4) ^ i = 2 ^ i * ((Δ : ℝ) + 1) ^ i * b ^ i := by
      rw [← mul_pow]
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    calc (8 * (↑Δ + 1) * b) ^ (k - i + 1) * (8 * (↑Δ + 1) * b) ^ i * (1 / 4) ^ i
        = (8 * (↑Δ + 1) * b) ^ (k - i + 1) * ((8 * (↑Δ + 1) * b) ^ i * (1 / 4) ^ i) := by ring
      _ = _ := by rw [this]
  rw [h5]
  have hp : 0 ≤ β ^ (k - i + 1) * b ^ i := by positivity
  calc (i * (Δ + 1) : ℝ) * β ^ (k - i + 1) * b ^ i
      = (i * (Δ + 1) : ℝ) * (β ^ (k - i + 1) * b ^ i) := by ring
    _ ≤ (2 ^ i * ((Δ : ℝ) + 1) ^ i) * (β ^ (k - i + 1) * b ^ i) := mul_le_mul_of_nonneg_right h4 hp
    _ = _ := by ring

end

end Cluster
end UVLean
