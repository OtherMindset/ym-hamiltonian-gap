/- Reply 31, Theorem F, second form: the integral over the good set `𝒢(V)`, error `ε_F + 2θ`.  No `sorry`. -/
import LongTable.S12n6

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- removing a bad part of relative size `θ ≤ 1/2` changes `-log` of an integral by at most `2θ` -/
theorem log_good_bad {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (F : Y → ℝ) (P : Y → Prop)
    (hF0 : ∀ y, 0 ≤ F y) (hFi : Integrable F ν) (hP : MeasurableSet {y | P y})
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hI : 0 < ∫ y, F y ∂ν)
    (hbad : ∫ y, (if P y then (0 : ℝ) else 1) * F y ∂ν ≤ θ * ∫ y, F y ∂ν) :
    |-Real.log (∫ y, (if P y then (1 : ℝ) else 0) * F y ∂ν) - -Real.log (∫ y, F y ∂ν)| ≤ 2 * θ := by
  have hind : Measurable fun y => (if P y then (1 : ℝ) else 0) := Measurable.ite hP measurable_const measurable_const
  have hindb : Measurable fun y => (if P y then (0 : ℝ) else 1) := Measurable.ite hP measurable_const measurable_const
  have hgi : Integrable (fun y => (if P y then (1 : ℝ) else 0) * F y) ν :=
    hFi.bdd_mul (c := 1) hind.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by by_cases h : P y <;> simp [h])
  have hbi : Integrable (fun y => (if P y then (0 : ℝ) else 1) * F y) ν :=
    hFi.bdd_mul (c := 1) hindb.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by by_cases h : P y <;> simp [h])
  have hsplit : ∫ y, (if P y then (1 : ℝ) else 0) * F y ∂ν + ∫ y, (if P y then (0 : ℝ) else 1) * F y ∂ν =
      ∫ y, F y ∂ν := by
    rw [← integral_add hgi hbi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases h : P y <;> simp [h]
  set I := ∫ y, F y ∂ν
  set Gd := ∫ y, (if P y then (1 : ℝ) else 0) * F y ∂ν
  have hbad0 : 0 ≤ ∫ y, (if P y then (0 : ℝ) else 1) * F y ∂ν :=
    integral_nonneg fun y => by by_cases h : P y <;> simp [h, hF0 y]
  have hGle : Gd ≤ I := by linarith
  have hGge : (1 - θ) * I ≤ Gd := by nlinarith
  have hpos : 0 < (1 - θ) * I := mul_pos (by linarith) hI
  have hGpos : 0 < Gd := lt_of_lt_of_le hpos hGge
  have h1 : Real.log Gd ≤ Real.log I := Real.log_le_log hGpos hGle
  have h2 : Real.log ((1 - θ) * I) ≤ Real.log Gd := Real.log_le_log hpos hGge
  rw [Real.log_mul (by linarith) hI.ne'] at h2
  have h3 : -(2 * θ) ≤ Real.log (1 - θ) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 1 - θ) (by linarith)
    have h4 : (1 - θ)⁻¹ ≤ 1 + 2 * θ := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  rw [abs_le]; constructor <;> linarith


/-- **Theorem F, second form.**  If the bad part of the fibre integral is at most `θ` times the whole (`θ ≤ 1/2`; this
is the conclusion of `C5_complete`) and the fibre integrand is integrable with positive integral, then replacing
`I(V)` by the integral over `𝒢(V)` costs at most `2θ` more. -/
theorem theoremF_good {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (F : Y → ℝ) (P : Y → Prop)
    (hF0 : ∀ y, 0 ≤ F y) (hFi : Integrable F ν) (hP : MeasurableSet {y | P y})
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hI : 0 < ∫ y, F y ∂ν)
    (hbad : ∫ y, (if P y then (0 : ℝ) else 1) * F y ∂ν ≤ θ * ∫ y, F y ∂ν)
    {B Rhs : ℝ} (hF : ∃ ε : ℝ, |ε| ≤ B ∧ -Real.log (∫ y, F y ∂ν) = Rhs + ε) :
    ∃ ε : ℝ, |ε| ≤ B + 2 * θ ∧ -Real.log (∫ y, (if P y then (1 : ℝ) else 0) * F y ∂ν) = Rhs + ε := by
  obtain ⟨ε, hε, he⟩ := hF
  have h := log_good_bad ν F P hF0 hFi hP hθ0 hθ hI hbad
  refine ⟨ε + (-Real.log (∫ y, (if P y then (1 : ℝ) else 0) * F y ∂ν) - -Real.log (∫ y, F y ∂ν)), ?_, by linarith⟩
  calc |ε + _| ≤ |ε| + _ := abs_add_le _ _
    _ ≤ B + 2 * θ := by linarith

end Blk
end Lat3
end UVLean
