/- Section 7, job D (part 4): the pair sums and the comparison with the flat form.  No `sorry`. -/
import LongTable.S7d3

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cov

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- the constant `c_R = 3 (2R+1)³` -/
noncomputable def cR (R : ℕ) : ℝ := 3 * (2 * (R : ℝ) + 1) ^ 3

theorem cR_pos (R : ℕ) : 0 < cR R := by unfold cR; positivity

theorem quad_swap {n : Tor} [∀ i, NeZero (n i)] (B : Finset ZP) (F : Site n → Fin 3 → Fin 3 → ZP → ℝ) :
    ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ B, F z I J d =
      ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ B, ∑ z : Site n, F z I J d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [Finset.sum_comm]

/-- `Σ a(z,I) a(z+d,J) ≤ c_R Σ a²` -/
theorem pair_sum_le (n : Tor) [∀ i, NeZero (n i)] (R : ℕ) (a : Site n → Fin 3 → ℝ) :
    ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, |a z I| * |a (z + dsp n d) J| ≤
      cR R * ∑ z : Site n, ∑ I : Fin 3, (a z I) ^ 2 := by
  have h1 : ∀ z I J d, |a z I| * |a (z + dsp n d) J| ≤
      ((a z I) ^ 2 + (a (z + dsp n d) J) ^ 2) / 2 := by
    intro z I J d
    nlinarith [sq_nonneg (|a z I| - |a (z + dsp n d) J|), sq_abs (a z I), sq_abs (a (z + dsp n d) J)]
  have h2 : ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, |a z I| * |a (z + dsp n d) J| ≤
      ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
        (((a z I) ^ 2 + (a (z + dsp n d) J) ^ 2) / 2) :=
    Finset.sum_le_sum (fun z _ => Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun J _ =>
      Finset.sum_le_sum (fun d _ => h1 z I J d))))
  refine h2.trans (le_of_eq ?_)
  have e1 : ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, (a z I) ^ 2 =
      cR R * ∑ z : Site n, ∑ I : Fin 3, (a z I) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    simp only [Finset.sum_const, card_Bx, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cR]
    push_cast; ring
  have e2 : ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, (a (z + dsp n d) J) ^ 2 =
      cR R * ∑ z : Site n, ∑ I : Fin 3, (a z I) ^ 2 := by
    rw [quad_swap]
    have : ∀ J d, ∑ z : Site n, (a (z + dsp n d) J) ^ 2 = ∑ z : Site n, (a z J) ^ 2 := by
      intro J d
      exact Equiv.sum_comp (Equiv.addRight (dsp n d)) (fun z => (a z J) ^ 2)
    simp only [this]
    simp only [Finset.sum_const, card_Bx, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cR]
    have hc : ∑ z : Site n, ∑ I : Fin 3, (a z I) ^ 2 = ∑ I : Fin 3, ∑ z : Site n, (a z I) ^ 2 :=
      Finset.sum_comm (f := fun z I => (a z I) ^ 2)
    rw [hc, ← Finset.mul_sum]
    push_cast
    ring
  simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div, e1, e2]
  ring

end Cov
end Lat3
end UVLean
