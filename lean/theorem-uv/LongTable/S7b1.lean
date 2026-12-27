/- Section 7, job B (part 1): the linear comb operator `Rad`.  No `sorry`. -/
import LongTable.S7a8

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

/-- a real link field on `ℕ³`: `A a b c μ` is the link from `(a,b,c)` in direction `μ` -/
abbrev RF := ℕ → ℕ → ℕ → Fin 3 → ℝ

/-- `dA` on the three planes `12, 13, 23` (Lean's orientation) -/
def dR (A : RF) (a b c : ℕ) : Fin 3 → ℝ
  | 0 => A a b c 0 + A (a + 1) b c 1 - A a (b + 1) c 0 - A a b c 1
  | 1 => A a b c 0 + A (a + 1) b c 2 - A a b (c + 1) 0 - A a b c 2
  | 2 => A a b c 1 + A a (b + 1) c 2 - A a b (c + 1) 1 - A a b c 2

/-- the comb primitive `ψ(z)` of a link field -/
def psiR (A : RF) (a b c : ℕ) : ℝ :=
  (∑ i ∈ range a, A i 0 0 0) + (∑ j ∈ range b, A a j 0 1) + (∑ k ∈ range c, A a b k 2)

/-- `dψ` on the link `(a,b,c) → (a,b,c)+e_μ` -/
def dpsi (ψ : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) : Fin 3 → ℝ
  | 0 => ψ (a + 1) b c - ψ a b c
  | 1 => ψ a (b + 1) c - ψ a b c
  | 2 => ψ a b (c + 1) - ψ a b c

/-- `Rad F`, `F = (F₁₂, F₁₃, F₂₃)` a plaquette field, indexed like `dR A a b c` -/
def Rad (F : RF) (a b c : ℕ) : Fin 3 → ℝ
  | 0 => -(∑ j ∈ range c, F a b j 1) - ∑ j ∈ range b, F a j 0 0
  | 1 => -(∑ j ∈ range c, F a b j 2)
  | 2 => 0

theorem tele (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range n, (f (i + 1) - f i) = f n - f 0 :=
  Finset.sum_range_sub f n

/-- B1: `Rad (dA) = A - dψ` on every link -/
theorem Rad_dR (A : RF) (a b c : ℕ) (μ : Fin 3) :
    Rad (fun a b c I => dR A a b c I) a b c μ = A a b c μ - dpsi (psiR A) a b c μ := by
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp
  rcases hμ with rfl | rfl | rfl
  · simp only [Rad, dR, dpsi, psiR]
    have hc : ∀ c : ℕ, -(∑ j ∈ range c, (A a b j 0 + A (a + 1) b j 2 - A a b (j + 1) 0 - A a b j 2)) =
        A a b c 0 - A a b 0 0 - ∑ k ∈ range c, (A (a + 1) b k 2 - A a b k 2) := by
      intro c
      induction c with
      | zero => simp
      | succ c ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
    have hb : ∀ b : ℕ, -(∑ j ∈ range b, (A a j 0 0 + A (a + 1) j 0 1 - A a (j + 1) 0 0 - A a j 0 1)) =
        A a b 0 0 - A a 0 0 0 - ∑ j ∈ range b, (A (a + 1) j 0 1 - A a j 0 1) := by
      intro b
      induction b with
      | zero => simp
      | succ b ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
    have hψ : (∑ i ∈ range (a + 1), A i 0 0 0) + (∑ j ∈ range b, A (a + 1) j 0 1) + (∑ k ∈ range c, A (a + 1) b k 2)
        - ((∑ i ∈ range a, A i 0 0 0) + (∑ j ∈ range b, A a j 0 1) + (∑ k ∈ range c, A a b k 2)) =
        A a 0 0 0 + ∑ j ∈ range b, (A (a + 1) j 0 1 - A a j 0 1) + ∑ k ∈ range c, (A (a + 1) b k 2 - A a b k 2) := by
      rw [Finset.sum_range_succ, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
    have h1 := hc c
    have h2 := hb b
    rw [hψ]
    linarith
  · simp only [Rad, dR, dpsi, psiR]
    have hc : ∀ c : ℕ, -(∑ j ∈ range c, (A a b j 1 + A a (b + 1) j 2 - A a b (j + 1) 1 - A a b j 2)) =
        A a b c 1 - A a b 0 1 - ∑ k ∈ range c, (A a (b + 1) k 2 - A a b k 2) := by
      intro c
      induction c with
      | zero => simp
      | succ c ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
    have hψ : (∑ i ∈ range a, A i 0 0 0) + (∑ j ∈ range (b + 1), A a j 0 1) + (∑ k ∈ range c, A a (b + 1) k 2)
        - ((∑ i ∈ range a, A i 0 0 0) + (∑ j ∈ range b, A a j 0 1) + (∑ k ∈ range c, A a b k 2)) =
        A a b 0 1 + ∑ k ∈ range c, (A a (b + 1) k 2 - A a b k 2) := by
      rw [Finset.sum_range_succ, Finset.sum_sub_distrib]; ring
    rw [hc c, hψ]; ring
  · simp [Rad, dR, dpsi, psiR, Finset.sum_range_succ]

end Cube7
end Lat3
end UVLean
