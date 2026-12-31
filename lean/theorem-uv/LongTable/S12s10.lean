/- Reply 33, `inst`, good layer (part 4): from the output of `C5_complete`/`C5_int` to the good-set form of Theorem F.
No `sorry`. -/
import LongTable.S12e1
import LongTable.S12n7
import LongTable.S11x15
import LongTable.S11x14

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

theorem F_eq_C5form (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (xf : Link n' → Lg.𝔤) (y : Fr N n' → Lg.𝔤) :
    Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xf + extZ Lg N y))) *
        Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z)) =
      Real.exp (-((1 / 2) * Ext.Qf Lg R m g U xf + Jlin Lg R m U N g xf y +
        (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) *
        Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z)) := by
  rw [half_Qf_split]

/-- the good-set form of Theorem F, from the three analytic inputs -/
theorem good_from_parts (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (xf : Link n' → Lg.𝔤)
    (P : (Link n' → Lg.𝔤) → Prop) (hPm : MeasurableSet {y : Fr N n' → Lg.𝔤 | P (xf + extZ Lg N y)})
    {θ B Rhs : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hFi : Integrable (fun y : Fr N n' → Lg.𝔤 =>
      Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xf + extZ Lg N y))) *
        Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z))))
    (hbad : ∫ y : Fr N n' → Lg.𝔤, Real.exp (-((1 / 2) * Ext.Qf Lg R m g U xf + Jlin Lg R m U N g xf y +
        (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) *
        ((if P (xf + extZ Lg N y) then (0 : ℝ) else 1) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z))) ≤
      θ * ∫ y : Fr N n' → Lg.𝔤, Real.exp (-((1 / 2) * Ext.Qf Lg R m g U xf + Jlin Lg R m U N g xf y +
        (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) *
        Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z)))
    (hF : ∃ ε : ℝ, |ε| ≤ B ∧
      -Real.log (∫ y : Fr N n' → Lg.𝔤, Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xf + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z))) = Rhs + ε) :
    ∃ ε : ℝ, |ε| ≤ B + 2 * θ ∧
      -Real.log (∫ y : Fr N n' → Lg.𝔤, (if P (xf + extZ Lg N y) then (1 : ℝ) else 0) *
        (Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xf + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z)))) = Rhs + ε := by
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
  exact theoremF_good MeasureTheory.volume F (fun y => P (xf + extZ Lg N y)) hF0 hFi hPm hθ0 hθ hI hbad' hF

end Blk
end Lat3
end UVLean
