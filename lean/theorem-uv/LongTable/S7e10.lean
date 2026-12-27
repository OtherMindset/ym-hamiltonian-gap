/- Section 7, job E (part 10): the cross product `δ × a` and the transverse vectors.  No `sorry`. -/
import LongTable.S7e9

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

/-- `(δ × a)_i = δ_{i+1} a_{i+2} - δ_{i+2} a_{i+1}` -/
def cross (δ a : V3) : V3 := fun i => δ (i + 1) * a (i + 2) - δ (i + 2) * a (i + 1)

theorem exists_cross (δ w : V3) (hs : 0 < nsq δ) (hw : dotv δ w = 0) : ∃ a, cross δ a = w := by
  have hsum := sum_delta_conj δ
  have hs' : (nsq δ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨fun i => -(conj (δ (i + 1)) * w (i + 2) - conj (δ (i + 2)) * w (i + 1)) / (nsq δ : ℂ), ?_⟩
  simp only [dotv, Fin.sum_univ_three] at hw hsum
  rw [← hsum] at hs' ⊢
  funext i
  fin_cases i
  · show δ 1 * (-(conj (δ 0) * w 1 - conj (δ 1) * w 0) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2)))
      - δ 2 * (-(conj (δ 2) * w 0 - conj (δ 0) * w 2) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2))) = w 0
    rw [show δ 1 * (-(conj (δ 0) * w 1 - conj (δ 1) * w 0) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2)))
      - δ 2 * (-(conj (δ 2) * w 0 - conj (δ 0) * w 2) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2))) = (-(δ 1 * (conj (δ 0) * w 1 - conj (δ 1) * w 0)) + δ 2 * (conj (δ 2) * w 0 - conj (δ 0) * w 2)) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2)) by ring, div_eq_iff hs']
    linear_combination (-conj (δ 0)) * hw
  · show δ 2 * (-(conj (δ 1) * w 2 - conj (δ 2) * w 1) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2)))
      - δ 0 * (-(conj (δ 0) * w 1 - conj (δ 1) * w 0) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2))) = w 1
    rw [show δ 2 * (-(conj (δ 1) * w 2 - conj (δ 2) * w 1) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2)))
      - δ 0 * (-(conj (δ 0) * w 1 - conj (δ 1) * w 0) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2))) = (-(δ 2 * (conj (δ 1) * w 2 - conj (δ 2) * w 1)) + δ 0 * (conj (δ 0) * w 1 - conj (δ 1) * w 0)) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2)) by ring, div_eq_iff hs']
    linear_combination (-conj (δ 1)) * hw
  · show δ 0 * (-(conj (δ 2) * w 0 - conj (δ 0) * w 2) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2)))
      - δ 1 * (-(conj (δ 1) * w 2 - conj (δ 2) * w 1) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2))) = w 2
    rw [show δ 0 * (-(conj (δ 2) * w 0 - conj (δ 0) * w 2) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2)))
      - δ 1 * (-(conj (δ 1) * w 2 - conj (δ 2) * w 1) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2))) = (-(δ 0 * (conj (δ 2) * w 0 - conj (δ 0) * w 2)) + δ 1 * (conj (δ 1) * w 2 - conj (δ 2) * w 1)) / (δ 0 * conj (δ 0) + δ 1 * conj (δ 1) + δ 2 * conj (δ 2)) by ring, div_eq_iff hs']
    linear_combination (-conj (δ 2)) * hw

end SymE
end Lat3
end UVLean
