/- `GaussData` for U(1): `d = dist1 = |arg z|`, `CG = 2`, any `t0`. -/
import LongTable.DoublingB
import LongTable.Gauss
import LongTable.SliceU1
import LongTable.SLGeneric
import LongTable.KernelU1

open MeasureTheory

namespace UVLean
namespace Gauss

theorem dist1_eq (z : Circle) : dist1 z = Real.arccos (z : ℂ).re := by
  have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have hne : (z : ℂ) ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hc := Complex.cos_arg hne
  rw [hz, div_one] at hc
  unfold dist1
  rw [← hc, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]

theorem cont_dist1 : Continuous dist1 := by
  have : dist1 = fun z : Circle => Real.arccos (z : ℂ).re := funext dist1_eq
  rw [this]
  exact Real.continuous_arccos.comp (Complex.continuous_re.comp continuous_subtype_val)

theorem norm_sub_one_le_dist1 (z : Circle) : ‖(z : ℂ) - 1‖ ≤ dist1 z := by
  have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [hz, Complex.ofReal_one, one_mul] at h
  have h2 : (z : ℂ) = Complex.exp (Complex.I * (Complex.arg (z : ℂ) : ℝ)) := by
    rw [mul_comm Complex.I]; exact h.symm
  rw [h2]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := Complex.arg (z : ℂ))
  unfold dist1
  simpa using this

end Gauss

open Gauss in
/-- `GaussData` for U(1): `d = |arg|`, `CG = 2`, every `t`. -/
noncomputable def gdU1 (t0 : ℝ) (ht0 : 0 < t0) : GaussData U1 sliceU1 where
  d := dist1
  cont := cont_dist1
  nonneg := fun z => abs_nonneg _
  dd_le := fun z => by
    have := norm_sub_one_le_dist1 z
    exact this
  t0 := t0
  t0_pos := ht0
  CG := 2
  one_le := by norm_num
  gauss := fun t ht _ g => gauss_U1 t ht g


/-- **Lemma SL for U(1)** — no hypotheses left: every ingredient (`Zm_pos`, free bounds, `gauss_U1`, the doubling
bound, the telescoping) is proved. -/
theorem SL_U1 {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (lam : ℝ), 0 ≤ lam → ∀ m : ℕ, 2 ≤ m →
      |Real.log (Zn U1 lam T L m) - Real.log (Zfun U1 lam L T)| ≤
        C * lam * (L : ℝ) ^ 2 * Real.sqrt (1 + lam * T / m) / Real.sqrt m := by
  obtain ⟨C, hC0, hC⟩ := SL_generic U1 U1k.kernelFacts_U1 U1_plaq U1_plaqConj sliceU1 (gdU1 T hT) hT
  refine ⟨C, hC0, fun L _ lam hl m hm => hC L lam hl m hm ?_⟩
  show T / 2 ≤ T * (m : ℝ)
  have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  nlinarith

end UVLean
