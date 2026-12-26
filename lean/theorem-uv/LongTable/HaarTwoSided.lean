/- Two-sided invariance of the normalised Haar measure of a compact group (not in the Mathlib pin
  for non-commutative groups): `haarP` is right-invariant and inversion-invariant. -/
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import LongTable.Statement

open MeasureTheory MeasureTheory.Measure TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false

section
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G]

/-- A left-invariant probability measure on a compact group equals `haarP`. -/
theorem eq_haarP_of_leftInv (ν : Measure G) [IsProbabilityMeasure ν] [IsMulLeftInvariant ν] :
    ν = haarP G := by
  have h := isMulInvariant_eq_smul_of_compactSpace ν (haarP G)
  have h1 : ν Set.univ = 1 := measure_univ
  have h2 : haarScalarFactor ν (haarP G) = 1 := by
    have := congrArg (fun m : Measure G => m Set.univ) h
    simp only [Measure.smul_apply, measure_univ] at this
    simpa using this.symm
  rw [h, h2, one_smul]

instance haarP_rightInv : IsMulRightInvariant (haarP G) := by
  refine ⟨fun g => ?_⟩
  have hm : Measurable (fun x : G => x * g) := (measurable_mul_const g)
  have : IsMulLeftInvariant (Measure.map (fun x : G => x * g) (haarP G)) := by
    refine ⟨fun h => ?_⟩
    have hm' : Measurable (fun x : G => h * x) := (measurable_const_mul h)
    rw [Measure.map_map hm' hm]
    have : ((fun x : G => h * x) ∘ fun x : G => x * g) = (fun x : G => x * g) ∘ (fun x => h * x) := by
      funext x; simp [mul_assoc]
    rw [this, ← Measure.map_map hm hm', map_mul_left_eq_self]
  exact eq_haarP_of_leftInv G _

instance haarP_invInv : Measure.IsInvInvariant (haarP G) := by
  refine ⟨?_⟩
  show Measure.map (fun x : G => x⁻¹) (haarP G) = haarP G
  have hm : Measurable (fun x : G => x⁻¹) := continuous_inv.measurable
  have : IsMulLeftInvariant (Measure.map (fun x : G => x⁻¹) (haarP G)) := by
    refine ⟨fun h => ?_⟩
    have hm' : Measurable (fun x : G => h * x) := (measurable_const_mul h)
    have hm'' : Measurable (fun x : G => x * h⁻¹) := (measurable_mul_const _)
    rw [Measure.map_map hm' hm]
    have : ((fun x : G => h * x) ∘ fun x : G => x⁻¹) = (fun x : G => x⁻¹) ∘ (fun x => x * h⁻¹) := by
      funext x; simp
    rw [this, ← Measure.map_map hm hm'', map_mul_right_eq_self]
  exact (eq_haarP_of_leftInv G _)

end
end UVLean

#print axioms UVLean.eq_haarP_of_leftInv
#print axioms UVLean.haarP_rightInv
#print axioms UVLean.haarP_invInv

