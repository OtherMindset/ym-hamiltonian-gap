/- `lieU1 : LieData Circle`: `𝔤 = ℝ`, `Ad` trivial, `dist1 z = ‖z - 1‖`, `Log = arg`, `ρ = 1`,
   `expo = Circle.exp`. -/
import LongTable.Lattice3
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory TopologicalSpace Set Filter Topology Complex

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LieU1

theorem coe_cont : Continuous (fun z : Circle => (z : ℂ)) := by fun_prop

theorem re_pos {z : Circle} (h : ‖(z : ℂ) - 1‖ < 1 / 4) : 0 < (z : ℂ).re := by
  have h1 := Complex.abs_re_le_norm ((z : ℂ) - 1)
  rw [Complex.sub_re, Complex.one_re] at h1
  have := (abs_le.1 (h1.trans h.le)).1
  linarith

theorem norm_sub_one (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    ‖Complex.exp (θ * Complex.I) - 1‖ = 2 * Real.sin (|θ| / 2) := by
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  congr 1
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_le.1 hθ])
  · rw [abs_of_nonpos h, abs_of_nonpos, ← Real.sin_neg]
    · congr 1; ring
    · exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [abs_le.1 hθ])

end LieU1

/-- `U(1)`. -/
noncomputable def lieU1 : LieData Circle where
  𝔤 := ℝ
  Ad := 1
  dist1 z := ‖(z : ℂ) - 1‖
  dist1_cont := by fun_prop
  dist1_nonneg := fun _ => norm_nonneg _
  dist1_one := by simp
  dist1_conj := fun g h => by
    show ‖((h * g * h⁻¹ : Circle) : ℂ) - 1‖ = ‖(g : ℂ) - 1‖
    rw [mul_comm h g, mul_assoc, mul_inv_cancel, mul_one]
  dist1_inv := fun g => by
    show ‖((g⁻¹ : Circle) : ℂ) - 1‖ = ‖(g : ℂ) - 1‖
    rw [Circle.coe_inv_eq_conj, ← norm_conj, map_sub, map_one, Complex.conj_conj]
  Log z := Complex.arg (z : ℂ)
  Log_meas := Complex.measurable_arg.comp LieU1.coe_cont.measurable
  Log_one := by simp
  Log_conj := fun g h _ => by
    show Complex.arg (((h * g * h⁻¹ : Circle)) : ℂ) = Complex.arg (g : ℂ)
    rw [mul_comm h g, mul_assoc, mul_inv_cancel, mul_one]
  Log_inv := fun g hg => by
    show Complex.arg (((g⁻¹ : Circle)) : ℂ) = -Complex.arg (g : ℂ)
    have hne : Complex.arg (g : ℂ) ≠ Real.pi := by
      intro h
      have := (Complex.arg_eq_pi_iff.1 h).1
      linarith [LieU1.re_pos hg]
    rw [Circle.coe_inv_eq_conj, Complex.arg_conj]
    simp [hne]
  ρ := 1
  ρ_pos := one_pos
  norm_Log := fun g hg => by
    show ‖(g : ℂ) - 1‖ = 2 * Real.sin (‖Complex.arg (g : ℂ)‖ / (2 * 1))
    have hθ : |Complex.arg (g : ℂ)| ≤ Real.pi := Complex.abs_arg_le_pi _
    have := LieU1.norm_sub_one (Complex.arg (g : ℂ)) hθ
    have e : Complex.exp (Complex.arg (g : ℂ) * Complex.I) = (g : ℂ) := by
      rw [← Circle.coe_exp, Circle.exp_arg]
    rw [Real.norm_eq_abs, mul_one]
    calc ‖(g : ℂ) - 1‖ = ‖Complex.exp (Complex.arg (g : ℂ) * Complex.I) - 1‖ := by rw [e]
      _ = _ := LieU1.norm_sub_one _ hθ
  Log_le := fun g _ => by
    show ‖Complex.arg (g : ℂ)‖ ≤ 1 * Real.pi
    rw [Real.norm_eq_abs, one_mul]; exact Complex.abs_arg_le_pi _
  expo y := Circle.exp y
  expo_cont := Circle.exp.continuous
  expo_zero := Circle.exp_zero
  expo_Log := fun g _ => Circle.exp_arg g
  expo_Ad := fun h y => by
    show Circle.exp y = h * Circle.exp y * h⁻¹
    rw [mul_comm h, mul_assoc, mul_inv_cancel, mul_one]

end Lat3
end UVLean
