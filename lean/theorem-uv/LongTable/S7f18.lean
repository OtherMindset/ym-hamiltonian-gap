/- Section 7, job F (part 18): the limit step, and (b) without bounds.  No `sorry`. -/
import LongTable.S7f17

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem mom_zero (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (M₀ : ℕ)
    (hsym : ∀ i j d, H i j d = H j i (-d)) (hyp : TorusB H R ε M₀) :
    ∑ d ∈ Bx R, (d 2 : ℝ) * H 0 1 d = 0 := by
  set m := ∑ d ∈ Bx R, (d 2 : ℝ) * H 0 1 d with hm
  set B := (∑ d ∈ Bx R, |H 0 1 d|) * (R : ℝ) ^ 3 / 6 with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  by_contra hne
  have hm0 : 0 < |m| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt ((ε + B) * (2 * Real.pi) / |m|)
  set M : ℕ := n + M₀ + 8 with hMdef
  haveI : NeZero M := ⟨by omega⟩
  have hM : M₀ ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by positivity
  have hM7 : (8 : ℝ) ≤ M := by
    rw [hMdef]; push_cast
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have : (0:ℝ) ≤ M₀ := Nat.cast_nonneg M₀
    linarith
  set s : ℝ := 2 * Real.pi / M with hs
  have hs0 : 0 < s := by rw [hs]; have := Real.pi_pos; positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hMpos]; linarith [Real.pi_lt_four]
  have hSb := S_bound H R ε hε M₀ hsym hyp M hM
  have hcb := cube_bound H R s
  rw [← hs] at hSb
  rw [abs_of_pos hs0] at hcb
  rw [← hm, ← hB] at hcb
  set S := ∑ d ∈ Bx R, H 0 1 d * Real.sin (s * (d 2 : ℝ)) with hS
  -- s |m| ≤ |S| + s³ B
  have h1 : s * |m| ≤ |S| + s ^ 3 * B := by
    have h0 : |s * m| ≤ |S| + |S - s * m| := by
      have := abs_sub S (S - s * m)
      have e : S - (S - s * m) = s * m := by ring
      rw [e] at this; exact this
    rw [abs_mul, abs_of_pos hs0] at h0
    linarith
  have h2 : |m| ≤ s * (ε + B) := by
    have hs3 : s ^ 3 * B ≤ s ^ 2 * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      nlinarith [sq_nonneg s]
    have h3 : s * |m| ≤ s * (s * (ε + B)) := by
      calc s * |m| ≤ |S| + s ^ 3 * B := h1
        _ ≤ ε * s ^ 2 + s ^ 2 * B := add_le_add hSb hs3
        _ = s * (s * (ε + B)) := by ring
    exact le_of_mul_le_mul_left h3 hs0
  -- contradiction
  have h4 : (ε + B) * (2 * Real.pi) < |m| * n := by
    have := (div_lt_iff₀ hm0).mp hn
    linarith
  have h5 : s * (ε + B) < |m| := by
    rw [hs, div_mul_eq_mul_div, div_lt_iff₀ hMpos]
    have hnM : (n : ℝ) ≤ M := by
      rw [hMdef]; push_cast
      have : (0:ℝ) ≤ M₀ := Nat.cast_nonneg M₀
      linarith
    nlinarith [h4, hnM, hm0]
  linarith

end SymF
end Lat3
end UVLean
