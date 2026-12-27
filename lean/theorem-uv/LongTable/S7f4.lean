/- Section 7, job F (part 4): support of the partial-sum inverse, injectivity of differences.
   No `sorry`. -/
import LongTable.S7f3

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem iv_eq_lsum {g : ZP → ℝ} {i : Fin 3} {ε : ℤ} {x : ZP}
    (h : ∀ t : ℤ, g (x + t • eZ i) ≠ 0 → ε * t < 0) : iv i ε g x = lsum i g x := by
  unfold iv lsum
  congr 1; funext t
  by_cases ht : ε * t < 0
  · rw [if_pos ht]
  · rw [if_neg ht]
    by_contra hne
    exact ht (h t (Ne.symm hne))

theorem iv_eq_zero {g : ZP → ℝ} {i : Fin 3} {ε : ℤ} {x : ZP}
    (h : ∀ t : ℤ, g (x + t • eZ i) ≠ 0 → ¬ ε * t < 0) : iv i ε g x = 0 := by
  unfold iv
  apply finsum_eq_zero_of_forall_eq_zero
  intro t
  by_cases ht : ε * t < 0
  · rw [if_pos ht]
    by_contra hne
    exact h t hne ht
  · rw [if_neg ht]

theorem line_nonzero_coord {R : ℕ} {g : ZP → ℝ} (hg : Sp R g) {i : Fin 3} {x : ZP} {t : ℤ}
    (h : g (x + t • eZ i) ≠ 0) : -(R : ℤ) ≤ x i + t ∧ x i + t ≤ R := by
  by_contra hc
  apply h
  apply hg
  intro hm
  rw [mem_Bx] at hm
  have := hm i
  rw [coord] at this
  simp only [ite_true] at this
  exact hc this

theorem iv_sp {R : ℕ} {g : ZP → ℝ} (hg : Sp R g) (i : Fin 3) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hls : ∀ x, lsum i g x = 0) : Sp R (iv i ε g) := by
  intro x hx
  by_cases hA : ∃ j, j ≠ i ∧ ¬ (-(R : ℤ) ≤ x j ∧ x j ≤ R)
  · obtain ⟨j, hj, hjx⟩ := hA
    unfold iv
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    have : g (x + t • eZ i) = 0 := by
      apply hg
      intro hm
      rw [mem_Bx] at hm
      have := hm j
      rw [coord] at this
      simp only [hj, if_false, add_zero] at this
      exact hjx this
    rw [this, ite_self]
  · push Not at hA
    have hi : ¬ (-(R : ℤ) ≤ x i ∧ x i ≤ R) := by
      intro hi
      apply hx
      rw [mem_Bx]
      intro k
      by_cases hk : k = i
      · subst hk; exact hi
      · exact hA k hk
    by_cases hpos : (R : ℤ) < x i
    · rcases hε with rfl | rfl
      · rw [iv_eq_lsum, hls]
        intro t ht
        have := line_nonzero_coord hg ht
        omega
      · apply iv_eq_zero
        intro t ht
        have := line_nonzero_coord hg ht
        omega
    · have hneg : x i < -(R : ℤ) := by omega
      rcases hε with rfl | rfl
      · apply iv_eq_zero
        intro t ht
        have := line_nonzero_coord hg ht
        omega
      · rw [iv_eq_lsum, hls]
        intro t ht
        have := line_nonzero_coord hg ht
        omega

theorem dl_inj {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (j : Fin 3) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h : dl (ε • eZ j) f = 0) : f = 0 := by
  funext x
  have key : ∀ n : ℕ, f (x + (n : ℤ) • (ε • eZ j)) = f x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := congrFun h (x + (n : ℤ) • (ε • eZ j))
      simp only [dl, Pi.zero_apply] at h1
      have h2 : x + (n : ℤ) • (ε • eZ j) + ε • eZ j = x + ((n + 1 : ℕ) : ℤ) • (ε • eZ j) := by
        push_cast; rw [add_smul, one_smul]; abel
      rw [h2] at h1
      linarith
  have hz : f (x + ((R + 1 + (x j).natAbs : ℕ) : ℤ) • (ε • eZ j)) = 0 := by
    apply hf
    intro hm
    rw [mem_Bx] at hm
    have := hm j
    have hc : (x + ((R + 1 + (x j).natAbs : ℕ) : ℤ) • (ε • eZ j)) j =
        x j + ((R + 1 + (x j).natAbs : ℕ) : ℤ) * ε := by
      simp [eZ]
    rw [hc] at this
    rcases hε with rfl | rfl <;> simp only [Nat.cast_add, Nat.cast_one] at this <;> omega
  rw [← key (R + 1 + (x j).natAbs), hz]; rfl

end SymF
end Lat3
end UVLean
