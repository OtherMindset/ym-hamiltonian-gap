/- Reply 21, job C (part 8): `C1 (d)`: `|∫ f(x+X) dγ - ∫ f dγ| ≤ 2 |y|_H`.  No `sorry`. -/
import LongTable.S8c7

open MeasureTheory Finset ENNReal

namespace UVLean
namespace Gauss
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GG_moments {H : E →ₗ[ℝ] E} (hH : PD H) (y : E) :
    Integrable (fun u => Real.exp (GG H y u)) (gam H) ∧ ∫ u, Real.exp (GG H y u) ∂(gam H) = 1 ∧
    Integrable (fun u => Real.exp (2 * GG H y u)) (gam H) ∧
      ∫ u, Real.exp (2 * GG H y u) ∂(gam H) = Real.exp (qf H y) := by
  obtain ⟨Hi, hHi, hHi2⟩ := hH.exists_inv
  have hS := hH.symm
  have hq : inner ℝ (H y) y = qf H y := by unfold qf; rw [real_inner_comm]
  have hsw : ∀ u, inner ℝ y (H u) = inner ℝ (H y) u := fun u => (hS y u).symm
  -- first moment
  have h1 := mgf_integral hH (fun x => Hi x) hHi (H y)
  have e1 : ∀ u, Real.exp (GG H y u) = Real.exp (-(1 / 2) * qf H y) * Real.exp (inner ℝ (H y) u) := by
    intro u; unfold GG; rw [← Real.exp_add, hsw]; congr 1; ring
  have h2 := mgf_integral hH (fun x => Hi x) hHi ((2 : ℝ) • H y)
  have e2 : ∀ u, Real.exp (2 * GG H y u) =
      Real.exp (-qf H y) * Real.exp (inner ℝ ((2 : ℝ) • H y) u) := by
    intro u; unfold GG; rw [← Real.exp_add, hsw, real_inner_smul_left]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [e1]; exact h1.1.const_mul _
  · simp_rw [e1]
    rw [integral_const_mul, h1.2, ← Real.exp_add]
    have : inner ℝ (H y) (Hi (H y)) = qf H y := by rw [hHi2, hq]
    rw [this]; simp
  · simp_rw [e2]; exact h2.1.const_mul _
  · simp_rw [e2]
    rw [integral_const_mul, h2.2, ← Real.exp_add]
    have : inner ℝ ((2 : ℝ) • H y) (Hi ((2 : ℝ) • H y)) = 4 * qf H y := by
      have : Hi ((2 : ℝ) • H y) = (2 : ℝ) • y := by
        rw [map_smul, hHi2]
      rw [this, real_inner_smul_left, real_inner_smul_right, hq]; ring
    rw [this]; congr 1; ring

end

end Gauss
end UVLean
