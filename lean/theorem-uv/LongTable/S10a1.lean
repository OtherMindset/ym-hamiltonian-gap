/- Reply 22, job A1 (part 1): `LieEst3`: facts on the exponential map. No `sorry`. -/
import Mathlib
import LongTable.LieU1
import LongTable.LieSU2
import LongTable.S7a2

open MeasureTheory Complex

namespace UVLean
namespace Lat3

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A1(1): `dist1(expo y) ≤ ‖y‖`, and `Log(expo y) = y` for `‖y‖ ≤ 1/8`. -/
structure LieEst3 (Lg : LieData G) : Prop where
  dist_expo_le : ∀ y : Lg.𝔤, Lg.dist1 (Lg.expo y) ≤ ‖y‖
  Log_expo : ∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → Lg.Log (Lg.expo y) = y

theorem LieEst3.dist_expo_lt {Lg : LieData G} (E : LieEst3 Lg) (y : Lg.𝔤) (hy : ‖y‖ ≤ 1 / 8) :
    Lg.dist1 (Lg.expo y) < 1 / 4 := lt_of_le_of_lt ((E.dist_expo_le y).trans hy) (by norm_num)

theorem U1_dist_exp (y : ℝ) : ‖((Circle.exp y : Circle) : ℂ) - 1‖ ≤ ‖y‖ := by
  rw [Circle.coe_exp]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := y)
  rw [mul_comm] at this
  simpa [mul_comm] using this

theorem U1_arg_exp (y : ℝ) (hy : ‖y‖ ≤ 1 / 8) : Complex.arg ((Circle.exp y : Circle) : ℂ) = y := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  have hy' : |y| ≤ 1 / 8 := by simpa using hy
  have h2 := abs_le.1 hy'
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

theorem lieEst3_U1 : LieEst3 lieU1 :=
  ⟨fun y => U1_dist_exp (y : ℝ), fun y hy => U1_arg_exp (y : ℝ) hy⟩

end Lat3
end UVLean
