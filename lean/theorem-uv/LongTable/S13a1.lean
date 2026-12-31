/- Reply 31, item 1: positivity and integrability of the good-set integral (what `log` hides in `good_from_parts`).
No `sorry`. -/
import LongTable.S12s10

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)] (g : ℝ)

theorem good_pos_abstract {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (F : Y → ℝ) (P : Y → Prop)
    (hF0 : ∀ y, 0 ≤ F y) (hFi : Integrable F ν) (hP : MeasurableSet {y | P y})
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hI : 0 < ∫ y, F y ∂ν)
    (hbad : ∫ y, (if P y then (0 : ℝ) else 1) * F y ∂ν ≤ θ * ∫ y, F y ∂ν) :
    Integrable (fun y => (if P y then (1 : ℝ) else 0) * F y) ν ∧
      0 < ∫ y, (if P y then (1 : ℝ) else 0) * F y ∂ν := by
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
  refine ⟨hgi, ?_⟩
  have hbad0 : 0 ≤ ∫ y, (if P y then (0 : ℝ) else 1) * F y ∂ν :=
    integral_nonneg fun y => by by_cases h : P y <;> simp [h, hF0 y]
  have hge : (1 - θ) * ∫ y, F y ∂ν ≤ ∫ y, (if P y then (1 : ℝ) else 0) * F y ∂ν := by nlinarith
  have hpos : 0 < (1 - θ) * ∫ y, F y ∂ν := mul_pos (by linarith) hI
  linarith

/-- the good-set form of Theorem F, from the three analytic inputs -/
theorem good_pos_parts (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (xf : Link n' → Lg.𝔤)
    (P : (Link n' → Lg.𝔤) → Prop) (hPm : MeasurableSet {y : Fr N n' → Lg.𝔤 | P (xf + extZ Lg N y)})
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hFi : Integrable (fun y : Fr N n' → Lg.𝔤 =>
      Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xf + extZ Lg N y))) *
        Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z))))
    (hbad : ∫ y : Fr N n' → Lg.𝔤, Real.exp (-((1 / 2) * Ext.Qf Lg R m g U xf + Jlin Lg R m U N g xf y +
        (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) *
        ((if P (xf + extZ Lg N y) then (0 : ℝ) else 1) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z))) ≤
      θ * ∫ y : Fr N n' → Lg.𝔤, Real.exp (-((1 / 2) * Ext.Qf Lg R m g U xf + Jlin Lg R m U N g xf y +
        (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) *
        Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z))) :
    Integrable (fun y : Fr N n' → Lg.𝔤 => (if P (xf + extZ Lg N y) then (1 : ℝ) else 0) *
        (Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xf + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z)))) ∧
      0 < ∫ y : Fr N n' → Lg.𝔤, (if P (xf + extZ Lg N y) then (1 : ℝ) else 0) *
        (Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xf + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z))) := by
  set F : (Fr N n' → Lg.𝔤) → ℝ := fun y => Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xf + extZ Lg N y))) *
        Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z)) with hFdef
  have hF0 : ∀ y, 0 ≤ F y := fun y => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hI : 0 < ∫ y, F y := by
    refine (integral_pos_iff_support_of_nonneg hF0 hFi).2 ?_
    have : Function.support F = Set.univ := by
      ext y; simp only [Function.mem_support, Set.mem_univ, iff_true, hFdef]; exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    rw [this]
    exact MeasureTheory.Measure.measure_pos_of_nonempty_interior _ (by simp)
  have hbad' : ∫ y, (if P (xf + extZ Lg N y) then (0 : ℝ) else 1) * F y ≤ θ * ∫ y, F y := by
    have e1 : ∀ y, (if P (xf + extZ Lg N y) then (0 : ℝ) else 1) * F y =
        Real.exp (-((1 / 2) * Ext.Qf Lg R m g U xf + Jlin Lg R m U N g xf y +
          (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) *
        ((if P (xf + extZ Lg N y) then (0 : ℝ) else 1) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z))) := fun y => by
      simp only [hFdef]; rw [half_Qf_split]; ring
    have e2 : ∀ y, F y = Real.exp (-((1 / 2) * Ext.Qf Lg R m g U xf + Jlin Lg R m U N g xf y +
          (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) *
        Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z)) := fun y => by
      simp only [hFdef]; rw [half_Qf_split]
    simp_rw [e1, e2]; exact hbad
  exact good_pos_abstract MeasureTheory.volume F (fun y => P (xf + extZ Lg N y)) hF0 hFi hPm hθ0 hθ hI hbad'

end Blk
end Lat3
end UVLean
