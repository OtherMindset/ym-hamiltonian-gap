/- Reply 22, job A1(2), part 7: the change of variables `q = a·expo(y)`. No `sorry`. -/
import LongTable.S10b6
import LongTable.S10a2

open MeasureTheory

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

local notation "ℍ" => Quaternion ℝ

theorem imq_expq_inj {w w' : ℍ} (h : w.re = w'.re) (hy : imq w = imq w') : w = w' := by
  ext
  · exact h
  · simpa [imq] using congrArg (fun q : ℍ => q.imI) hy
  · simpa [imq] using congrArg (fun q : ℍ => q.imJ) hy
  · simpa [imq] using congrArg (fun q : ℍ => q.imK) hy

theorem tq_le_norm {w : ℍ} (h : tq w ≤ (1 / 8) ^ 2) : ‖imq w‖ ≤ 1 / 8 := by
  rw [norm_imq]
  calc Real.sqrt (tq w) ≤ Real.sqrt ((1 / 8) ^ 2) := Real.sqrt_le_sqrt h
    _ = 1 / 8 := Real.sqrt_sq (by norm_num)

theorem Psi_injOn : Set.InjOn Psi Dom := by
  intro w hw w' hw' h
  have ha : w.re = w'.re := by
    have := congrArg norm h
    rw [norm_Psi w hw.2.2.1, norm_Psi w' hw'.2.2.1, abs_of_pos (by linarith [hw.1]),
      abs_of_pos (by linarith [hw'.1])] at this
    exact this
  rw [Psi_eq w hw.2.2.1, Psi_eq w' hw'.2.2.1, ← ha] at h
  have hne : w.re ≠ 0 := by linarith [hw.1]
  have h2 : expq (imq w) = expq (imq w') := smul_right_injective ℍ hne h
  have l1 := logq_expq (imq w) (imq_re w) (tq_le_norm hw.2.2.2)
  have l2 := logq_expq (imq w') (imq_re w') (tq_le_norm hw'.2.2.2)
  have e : mkS3 (expq (imq w)) (norm_expq (imq_re w)) = mkS3 (expq (imq w')) (norm_expq (imq_re w')) :=
    Subtype.ext h2
  rw [e] at l1
  exact imq_expq_inj ha (l1.symm.trans l2)

theorem hasFDerivWithinAt_Psi : ∀ w ∈ Dom, HasFDerivWithinAt Psi (DPsi w) Dom w :=
  fun w hw => (hasFDerivAt_Psi w hw.2.2.1).hasFDerivWithinAt

theorem Psi_image_sub : Psi '' Dom ⊆ shell := by
  rintro _ ⟨w, hw, rfl⟩
  rw [show Psi w ∈ shell ↔ 1 < ‖Psi w‖ ∧ ‖Psi w‖ < 2 from Iff.rfl, norm_Psi w hw.2.2.1,
    abs_of_pos (by linarith [hw.1])]
  exact ⟨hw.1, hw.2.1⟩

/-- the pure quaternion `im w` as an element of `P` -/
def imP (w : ℍ) : P := ⟨imq w, imq_re w⟩

theorem expoS_imP (w : ℍ) : expoS (imP w) = mkS3 (expq (imq w)) (norm_expq (imq_re w)) := rfl

theorem null_real : volume {q : ℍ | imq q = 0} = 0 := by
  have : {q : ℍ | imq q = 0} = (LinearMap.ker (imL : ℍ →ₗ[ℝ] ℍ) : Set ℍ) := by
    ext q; simp
  rw [this]
  apply Measure.addHaar_submodule
  intro htop
  have h1 : (⟨0, 1, 0, 0⟩ : ℍ) ∈ LinearMap.ker (imL : ℍ →ₗ[ℝ] ℍ) := by rw [htop]; trivial
  have := congrArg QuaternionAlgebra.imI (LinearMap.mem_ker.1 h1)
  simp [imq] at this

end LieSU2
end Lat3
end UVLean
