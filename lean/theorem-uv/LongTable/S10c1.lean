/- Reply 22, job A1(2), part 10: splitting `ℍ ≅ ℝ × P`. No `sorry`. -/
import LongTable.S10b9

open MeasureTheory MeasureTheory.Measure

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

local notation "ℍ" => Quaternion ℝ

/-- `w ↦ (re w, im w)` as a continuous linear equivalence `ℍ ≃L ℝ × P` -/
noncomputable def splitE : ℍ ≃L[ℝ] ℝ × P :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => (w.re, imP w)
      map_add' := fun a b => by ext <;> simp [imP, imq]
      map_smul' := fun c a => by ext <;> simp [imP, imq]
      invFun := fun p => ⟨p.1, (p.2 : ℍ).imI, (p.2 : ℍ).imJ, (p.2 : ℍ).imK⟩
      left_inv := fun w => by ext <;> simp [imP, imq]
      right_inv := fun p => by
        ext
        · simp
        · simp [imP, imq, (mem_pureQ.1 p.2.2)]
        all_goals simp [imP, imq] }

theorem splitE_apply (w : ℍ) : splitE w = (w.re, imP w) := rfl

/-- the pushforward of the Lebesgue measure on `ℍ` to `ℝ × P` is a multiple of the product measure -/
theorem map_split : ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
    Measure.map splitE volume = c • (volume : Measure ℝ).prod (volume : Measure P) := by
  haveI : (Measure.map splitE (volume : Measure ℍ)).IsAddHaarMeasure := splitE.isAddHaarMeasure_map _
  haveI : ((volume : Measure ℝ).prod (volume : Measure P)).IsAddHaarMeasure := inferInstance
  refine ⟨ENNReal.ofNNReal (addHaarScalarFactor (Measure.map splitE (volume : Measure ℍ))
    ((volume : Measure ℝ).prod (volume : Measure P))), ?_, ENNReal.coe_ne_top, ?_⟩
  · have := addHaarScalarFactor_pos_of_isAddHaarMeasure (Measure.map splitE (volume : Measure ℍ))
      ((volume : Measure ℝ).prod (volume : Measure P))
    exact_mod_cast this.ne'
  · exact isAddLeftInvariant_eq_smul_of_innerRegular _ _

end LieSU2
end Lat3
end UVLean
