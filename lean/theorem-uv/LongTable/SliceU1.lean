/- Slice independence, part 5: `SliceData U1`. -/
import LongTable.SliceGeneric
import LongTable.KernelU1

open MeasureTheory TopologicalSpace Set Filter Topology Complex

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace U1k

/-- The inclusion `Circle →* ℂ`. -/
noncomputable def emb : Circle →* ℂ where
  toFun z := (z : ℂ)
  map_one' := by simp
  map_mul' := by simp

theorem int_p_mul_z {t : ℝ} (ht : 0 < t) :
    ∫ z : Circle, ((U1.p t z : ℝ) : ℂ) * (z : ℂ) ∂(haarP Circle) = ((c t (-1) : ℝ) : ℂ) := by
  have hsum := summable_c ht
  have h1 : ∀ z : Circle, ((U1.p t z : ℝ) : ℂ) * (z : ℂ) =
      ∑' m : ℤ, ((c t m : ℝ) : ℂ) * (z : ℂ) ^ (m + 1) := by
    intro z
    rw [← P_eq ht z, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    have hz : (z : ℂ) ≠ 0 := by
      intro h; have := Circle.norm_coe z; rw [h] at this; simp at this
    rw [zpow_add_one₀ hz]; ring
  simp_rw [h1]
  have key := int_tsum (F := fun (m : ℤ) (z : Circle) => ((c t m : ℝ) : ℂ) * (z : ℂ) ^ (m + 1))
    (fun m => continuous_const.mul (zp_cont (m + 1))) hsum (fun m z => by
      rw [norm_mul, norm_zpow_circle, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (c_pos _ _)])
  rw [key]
  have hm : ∀ m : ℤ, ∫ z : Circle, ((c t m : ℝ) : ℂ) * (z : ℂ) ^ (m + 1) ∂(haarP Circle)
      = ((c t m : ℝ) : ℂ) * (if m + 1 = 0 then 1 else 0) := by
    intro m
    rw [integral_const_mul, orth]
  simp_rw [hm]
  rw [tsum_eq_single (-1)]
  · simp
  · intro m hm0
    have : m + 1 ≠ 0 := fun h => hm0 (by omega)
    simp [this]

theorem int_p_f {t : ℝ} (ht : 0 < t) :
    ∫ z : Circle, U1.p t z * U1.f z ∂(haarP Circle) = 2 - 2 * Real.exp (-t / 2) := by
  have hcont := cont_pt ht
  have i1 : Integrable (fun z : Circle => U1.p t z) (haarP Circle) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : Continuous (fun z : Circle => (z : ℂ)) := by fun_prop
  have i2 : Integrable (fun z : Circle => U1.p t z * (z : ℂ).re) (haarP Circle) :=
    (hcont.mul (Complex.continuous_re.comp (by fun_prop))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e1 : ∀ z : Circle, U1.p t z * U1.f z = 2 * U1.p t z - 2 * (U1.p t z * (z : ℂ).re) := by
    intro z; unfold U1; ring
  have hre : ∫ z : Circle, U1.p t z * (z : ℂ).re ∂(haarP Circle) = Real.exp (-t / 2) := by
    have hi : Integrable (fun z : Circle => ((U1.p t z : ℝ) : ℂ) * (z : ℂ)) (haarP Circle) :=
      (Continuous.mul (Complex.continuous_ofReal.comp hcont) hz).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have := integral_re hi
    rw [int_p_mul_z ht] at this
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at this
    rw [this]
    simp [c]
  simp_rw [e1]
  rw [integral_sub (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul,
    mass' ht, hre]
  ring

theorem sq_bound {t : ℝ} (ht : 0 < t) : ∫ z : Circle, U1.p t z * U1.f z ∂(haarP Circle) ≤ t := by
  rw [int_p_f ht]
  have := Real.add_one_le_exp (-t / 2)
  linarith

theorem re_sub_le (x y : ℂ) : |x.re - y.re| ≤ ‖x - y‖ := by
  rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _

end U1k

/-- `SliceData U1`. -/
noncomputable def sliceU1 : SliceData U1 :=
  sliceOfEmbed U1 U1k.kernelFacts_U1 U1k.emb (by unfold U1k.emb; fun_prop)
    (fun g => Circle.norm_coe g) Complex.re U1k.re_sub_le
    (fun g => rfl) (by simp)
    (fun x => by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp; ring)
    (fun t ht => U1k.sq_bound ht)

end UVLean
