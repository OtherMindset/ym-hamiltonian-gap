/- Clebsch–Gordan identity for Chebyshev polynomials of the second kind:
   U_m U_n = Σ_{j=0}^m U_{n-m+2j} for m ≤ n. -/
import LongTable.SU2Product

open Polynomial.Chebyshev

namespace UVLean
namespace SU2k

theorem sin_mul_sin' (x y : ℝ) : 2 * Real.sin x * Real.sin y = Real.cos (x - y) - Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add]; ring

theorem trig_cg (θ : ℝ) (d m : ℕ) :
    Real.sin (((m : ℝ) + 1) * θ) * Real.sin ((((d + m : ℕ) : ℝ) + 1) * θ) =
      ∑ j ∈ Finset.range (m + 1), Real.sin ((((d + 2 * j : ℕ) : ℝ) + 1) * θ) * Real.sin θ := by
  induction m with
  | zero => simp [mul_comm]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    push_cast
    have h1 := sin_mul_sin' (((m : ℝ) + 1 + 1) * θ) (((d : ℝ) + (m + 1) + 1) * θ)
    have h2 := sin_mul_sin' (((m : ℝ) + 1) * θ) (((d : ℝ) + m + 1) * θ)
    have h3 := sin_mul_sin' (((d : ℝ) + 2 * (m + 1) + 1) * θ) θ
    rw [show ((m : ℝ) + 1 + 1) * θ - ((d : ℝ) + (m + 1) + 1) * θ = -((d : ℝ) * θ) by ring, Real.cos_neg,
      show ((m : ℝ) + 1 + 1) * θ + ((d : ℝ) + (m + 1) + 1) * θ = (2 * m + d + 4) * θ by ring] at h1
    rw [show ((m : ℝ) + 1) * θ - ((d : ℝ) + m + 1) * θ = -((d : ℝ) * θ) by ring, Real.cos_neg,
      show ((m : ℝ) + 1) * θ + ((d : ℝ) + m + 1) * θ = (2 * m + d + 2) * θ by ring] at h2
    rw [show ((d : ℝ) + 2 * (m + 1) + 1) * θ - θ = (2 * m + d + 2) * θ by ring,
      show ((d : ℝ) + 2 * (m + 1) + 1) * θ + θ = (2 * m + d + 4) * θ by ring] at h3
    push_cast at ih ⊢
    linear_combination (h1 - h2 - h3) / 2


theorem cg_open (d m : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Un m x * Un (d + m) x = ∑ j ∈ Finset.range (m + 1), Un (d + 2 * j) x := by
  obtain ⟨h1, h2⟩ := hx
  set θ := Real.arccos x with hθ
  have hc : Real.cos θ = x := Real.cos_arccos h1.le h2.le
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.2 h2) (Real.arccos_lt_pi.2 h1)
  have hu : ∀ k : ℕ, Un k x * Real.sin θ = Real.sin (((k : ℝ) + 1) * θ) := fun k => by
    rw [← hc]; exact Un_cos k θ
  have key := trig_cg θ d m
  have e1 : Real.sin (((m : ℝ) + 1) * θ) * Real.sin ((((d + m : ℕ) : ℝ) + 1) * θ) =
      (Un m x * Un (d + m) x) * (Real.sin θ * Real.sin θ) := by
    rw [← hu m, ← hu (d + m)]; ring
  have e2 : ∑ j ∈ Finset.range (m + 1), Real.sin ((((d + 2 * j : ℕ) : ℝ) + 1) * θ) * Real.sin θ =
      (∑ j ∈ Finset.range (m + 1), Un (d + 2 * j) x) * (Real.sin θ * Real.sin θ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hu (d + 2 * j)]; ring
  rw [e1, e2] at key
  exact mul_right_cancel₀ (mul_pos hs hs).ne' key

theorem cg (m n : ℕ) (h : m ≤ n) (x : ℝ) :
    Un m x * Un n x = ∑ j ∈ Finset.range (m + 1), Un (n - m + 2 * j) x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel]
  have hp : (U ℝ (m : ℤ) * U ℝ ((d + m : ℕ) : ℤ)) =
      ∑ j ∈ Finset.range (m + 1), U ℝ ((d + 2 * j : ℕ) : ℤ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num))
    intro y hy
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_finsetSum]
    exact cg_open d m y hy
  have := congrArg (Polynomial.eval x) hp
  simpa [Polynomial.eval_finsetSum, Un] using this

end SU2k
end UVLean

#print axioms UVLean.SU2k.cg
