/- Reply 29, `Num_sat`, part 17 (layer B, 3): the eventual statement.  No `sorry`. -/
import LongTable.S12t19

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk UVLean.Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

theorem Ev_to_a0 {P : ℝ → Prop} (h : Ev P) : ∃ a0 : ℝ, 0 < a0 ∧ ∀ a, 0 < a → a < a0 → P a := by
  obtain ⟨L0, hL⟩ := h
  refine ⟨min 1 (Real.exp (-L0)), lt_min one_pos (Real.exp_pos _), fun a ha hlt => ?_⟩
  have h1 : a < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : a < Real.exp (-L0) := lt_of_lt_of_le hlt (min_le_right _ _)
  refine hL a ha h1 ?_
  have : Real.log a < -L0 := by
    have := Real.log_lt_log ha h2
    rwa [Real.log_exp] at this
  rw [one_div, Real.log_inv]; linarith

theorem log_ge_of_le {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (h : Real.log x ≤ Real.log (1 / a)) : x ≤ 1 / a :=
  (Real.log_le_log_iff hx (by positivity)).mp h

theorem NN_le_inv {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (hL : 2 ≤ Real.log (1 / a)) : (NN a : ℝ) ≤ 1 / a := by
  have hb := (NN_bounds ha ha1).2
  have hexp : Real.exp (Real.log (1 / a)) = 1 / a := Real.exp_log (by positivity)
  have hL0 : 0 ≤ Real.log (1 / a) := by linarith
  have h1 : (nn : ℝ) * Real.log (1 / a) + 1 ≤ Real.log (1 / a) := by
    rw [nn_real]; nlinarith
  have h2 : Real.exp ((nn : ℝ) * Real.log (1 / a) + 1) ≤ Real.exp (Real.log (1 / a)) := Real.exp_le_exp.mpr h1
  rw [Real.exp_add] at h2
  have h3 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have hE : 0 < Real.exp ((nn : ℝ) * Real.log (1 / a)) := Real.exp_pos _
  nlinarith

end NumSat
end UVLean
