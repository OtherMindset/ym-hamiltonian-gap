/- Reply 22, job A1(2): `LieJac lieU1` (j = 1), and A1 packaged. No `sorry`. -/
import LongTable.S10d1
import LongTable.S10d2

open MeasureTheory

namespace UVLean
namespace Lat3

theorem lieJac_U1 : LieJac lieU1 := by
  obtain ⟨cG, hc, hH⟩ := haar_exp_U1
  refine ⟨cG, fun _ => 1, hc, measurable_const, fun y hy => ⟨one_pos, by simp⟩,
    fun _ _ => rfl, fun _ => rfl, fun f hf hs => hH f hf hs⟩

/-- A1: `LieEst3` and `LieJac` for both groups. -/
theorem A1_all : LieEst3 lieU1 ∧ LieEst3 lieSU2 ∧ LieJac lieU1 ∧ LieJac lieSU2 :=
  ⟨lieEst3_U1, lieEst3_SU2, lieJac_U1, lieJac_SU2⟩

end Lat3
end UVLean
