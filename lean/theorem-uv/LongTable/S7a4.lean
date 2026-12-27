/- Section 7, job A1: `LieEst lieU1` and `LieEst lieSU2`.  No `sorry`. -/
import LongTable.S7a3
import Mathlib.Analysis.Real.Pi.Bounds

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open SU2k LieSU2

noncomputable def lieEstSU2 : LieEst lieSU2 where
  C := 33
  C_ge := by norm_num
  dist_mul := su2_dist_mul
  ad_sub := fun g (v : P) => by
    have h := su2_ad_sub g v
    have h0 : 0 ≤ ‖S3.val g - 1‖ * ‖v‖ := by positivity
    show ‖cj g (v : Quaternion ℝ) - (v : Quaternion ℝ)‖ ≤ 33 * ‖S3.val g - 1‖ * ‖v‖
    calc _ ≤ 2 * ‖S3.val g - 1‖ * ‖(v : Quaternion ℝ)‖ := h
      _ ≤ _ := by
        have : ‖(v : Quaternion ℝ)‖ = ‖v‖ := rfl
        rw [this]; nlinarith
  log_sum6 := fun g₁ g₂ g₃ g₄ g₅ g₆ s hs0 hs h₁ h₂ h₃ h₄ h₅ h₆ hp => by
    have := su2_log_sum6 g₁ g₂ g₃ g₄ g₅ g₆ s hs0 hs h₁ h₂ h₃ h₄ h₅ h₆ hp
    exact this

theorem u1_dist_mul (g h : Circle) : ‖((g * h : Circle) : ℂ) - 1‖ ≤ ‖(g : ℂ) - 1‖ + ‖(h : ℂ) - 1‖ := by
  have e : ((g * h : Circle) : ℂ) - 1 = (g : ℂ) * ((h : ℂ) - 1) + ((g : ℂ) - 1) := by
    push_cast; ring
  rw [e]
  calc _ ≤ ‖(g : ℂ) * ((h : ℂ) - 1)‖ + ‖(g : ℂ) - 1‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, Circle.norm_coe, one_mul, add_comm]

theorem u1_log_sum6 (g₁ g₂ g₃ g₄ g₅ g₆ : Circle) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 100)
    (h₁ : ‖(g₁ : ℂ) - 1‖ ≤ s) (h₂ : ‖(g₂ : ℂ) - 1‖ ≤ s) (h₃ : ‖(g₃ : ℂ) - 1‖ ≤ s)
    (h₄ : ‖(g₄ : ℂ) - 1‖ ≤ s) (h₅ : ‖(g₅ : ℂ) - 1‖ ≤ s) (h₆ : ‖(g₆ : ℂ) - 1‖ ≤ s)
    (hp : g₁ * g₂ * g₃ * g₄ * g₅ * g₆ = 1) :
    Complex.arg (g₁ : ℂ) + Complex.arg (g₂ : ℂ) + Complex.arg (g₃ : ℂ) + Complex.arg (g₄ : ℂ) +
      Complex.arg (g₅ : ℂ) + Complex.arg (g₆ : ℂ) = 0 := by
  have hb : ∀ g : Circle, ‖(g : ℂ) - 1‖ ≤ s → |Complex.arg (g : ℂ)| ≤ 1 / 50 := by
    intro g hg
    have hg4 : lieU1.dist1 g < 1 / 4 := by
      show ‖(g : ℂ) - 1‖ < 1 / 4
      linarith
    have := log_le_dist lieU1 hg4
    have hρ : lieU1.ρ = 1 := rfl
    rw [hρ] at this
    have e : ‖lieU1.Log g‖ = |Complex.arg (g : ℂ)| := by
      show ‖Complex.arg (g : ℂ)‖ = _
      rw [Real.norm_eq_abs]
    rw [e] at this
    have hd : lieU1.dist1 g ≤ s := hg
    have := Real.pi_le_four
    have h0 : 0 ≤ lieU1.dist1 g := lieU1.dist1_nonneg g
    nlinarith
  have e : Complex.exp ((((Complex.arg (g₁ : ℂ) + Complex.arg (g₂ : ℂ) + Complex.arg (g₃ : ℂ) +
      Complex.arg (g₄ : ℂ) + Complex.arg (g₅ : ℂ) + Complex.arg (g₆ : ℂ) : ℝ) : ℂ)) * Complex.I) = 1 := by
    have h : ∀ g : Circle, Complex.exp ((Complex.arg (g : ℂ) : ℂ) * Complex.I) = (g : ℂ) := by
      intro g; rw [← Circle.coe_exp, Circle.exp_arg]
    have e1 : ((((Complex.arg (g₁ : ℂ) + Complex.arg (g₂ : ℂ) + Complex.arg (g₃ : ℂ) +
      Complex.arg (g₄ : ℂ) + Complex.arg (g₅ : ℂ) + Complex.arg (g₆ : ℂ) : ℝ) : ℂ)) * Complex.I) =
        (Complex.arg (g₁ : ℂ) : ℂ) * Complex.I + (Complex.arg (g₂ : ℂ) : ℂ) * Complex.I +
        (Complex.arg (g₃ : ℂ) : ℂ) * Complex.I + (Complex.arg (g₄ : ℂ) : ℂ) * Complex.I +
        (Complex.arg (g₅ : ℂ) : ℂ) * Complex.I + (Complex.arg (g₆ : ℂ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      h, h, h, h, h, h]
    have := congrArg (fun g : Circle => (g : ℂ)) hp
    simpa using this
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 e
  have hk' : (Complex.arg (g₁ : ℂ) + Complex.arg (g₂ : ℂ) + Complex.arg (g₃ : ℂ) +
      Complex.arg (g₄ : ℂ) + Complex.arg (g₅ : ℂ) + Complex.arg (g₆ : ℂ)) = k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have hsum : |Complex.arg (g₁ : ℂ) + Complex.arg (g₂ : ℂ) + Complex.arg (g₃ : ℂ) +
      Complex.arg (g₄ : ℂ) + Complex.arg (g₅ : ℂ) + Complex.arg (g₆ : ℂ)| ≤ 6 / 50 := by
    have a1 := abs_le.1 (hb g₁ h₁); have a2 := abs_le.1 (hb g₂ h₂); have a3 := abs_le.1 (hb g₃ h₃)
    have a4 := abs_le.1 (hb g₄ h₄); have a5 := abs_le.1 (hb g₅ h₅); have a6 := abs_le.1 (hb g₆ h₆)
    rw [abs_le]; constructor <;> linarith
  rw [hk'] at hsum ⊢
  have hπ := Real.pi_gt_three
  have hk0 : k = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at hsum
    nlinarith
  simp [hk0]

noncomputable def lieEstU1 : LieEst lieU1 where
  C := 33
  C_ge := by norm_num
  dist_mul := u1_dist_mul
  ad_sub := fun g v => by
    have : lieU1.Ad g v = v := rfl
    rw [this, sub_self, norm_zero]
    have := lieU1.dist1_nonneg g
    positivity
  log_sum6 := fun g₁ g₂ g₃ g₄ g₅ g₆ s hs0 hs h₁ h₂ h₃ h₄ h₅ h₆ hp => by
    have := u1_log_sum6 g₁ g₂ g₃ g₄ g₅ g₆ s hs0 hs h₁ h₂ h₃ h₄ h₅ h₆ hp
    have e : lieU1.Log g₁ + lieU1.Log g₂ + lieU1.Log g₃ + lieU1.Log g₄ + lieU1.Log g₅ + lieU1.Log g₆ = 0 := this
    rw [e, norm_zero]; positivity

end Lat3
end UVLean
