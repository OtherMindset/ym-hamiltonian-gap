/- Section 7, job F (part 16): the first moment of `H_01` vanishes.  No `sorry`. -/
import LongTable.S7f15

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem ex_re' (θ : ℝ) : (SymE.ex θ).re = Real.cos θ := by
  unfold SymE.ex; rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re θ

theorem ex_im' (θ : ℝ) : (SymE.ex θ).im = Real.sin θ := by
  unfold SymE.ex; rw [mul_comm]; exact Complex.exp_ofReal_mul_I_im θ

theorem mhat_re (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (k : Fin 3 → ℝ) (I J : Fin 3) :
    (SymE.mhat H R k I J).re = ∑ d ∈ Bx R, H I J d * Real.cos (SymE.ph k d) := by
  unfold SymE.mhat
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Complex.re_ofReal_mul, ex_re']

theorem mhat_im (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (k : Fin 3 → ℝ) (I J : Fin 3) :
    (SymE.mhat H R k I J).im = ∑ d ∈ Bx R, H I J d * Real.sin (SymE.ph k d) := by
  unfold SymE.mhat
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Complex.im_ofReal_mul, ex_im']

/-- the test polarisation `(1, σ i, 0)` -/
noncomputable def apol (σ : ℝ) : SymE.V3 := ![1, (σ : ℂ) * Complex.I, 0]

theorem bil_apol_re (A : Fin 3 → Fin 3 → ℂ) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (SymE.bil A (apol σ) (apol σ)).re =
      (A 0 0).re + (A 1 1).re - σ * ((A 0 1).im - (A 1 0).im) := by
  have h2 : (σ : ℂ) * (σ : ℂ) = 1 := by exact_mod_cast (by nlinarith : σ * σ = 1)
  simp only [SymE.bil, apol, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, map_one, map_zero, mul_zero, zero_mul, add_zero]
  simp [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  have h3 : σ * (A 1 1).re * σ = (A 1 1).re := by
    calc σ * (A 1 1).re * σ = (A 1 1).re * σ ^ 2 := by ring
      _ = _ := by rw [hσ]; ring
  linarith [h3]

theorem cross_apol_nsq (M : ℕ) [NeZero M] (σ : ℝ) (hσ : σ ^ 2 = 1) :
    SymE.nsq (SymE.cross (SymE.dl (SymE.kk M ![0, 0, 1])) (apol σ)) =
      2 * ‖SymE.ex (2 * Real.pi / M) - 1‖ ^ 2 := by
  have k0 : SymE.kk M ![0, 0, 1] 0 = 0 := by simp [SymE.kk]
  have k1 : SymE.kk M ![0, 0, 1] 1 = 0 := by simp [SymE.kk]
  have k2 : SymE.kk M ![0, 0, 1] 2 = 2 * Real.pi / M := by simp [SymE.kk]
  have e0 : SymE.ex 0 = 1 := by unfold SymE.ex; simp
  have hdl : SymE.dl (SymE.kk M ![0, 0, 1]) = ![0, 0, SymE.ex (2 * Real.pi / M) - 1] := by
    funext l
    fin_cases l
    · simp [SymE.dl, k0, e0]
    · simp [SymE.dl, k1, e0]
    · simp [SymE.dl, k2]
  rw [hdl]
  simp [SymE.nsq, SymE.cross, Fin.sum_univ_three, apol, Complex.norm_mul]
  have : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ
  nlinarith [this]

end SymF
end Lat3
end UVLean
