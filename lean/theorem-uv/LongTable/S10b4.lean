/- Reply 22, job A1(2), part 4: derivative and determinant of `Ψ`. No `sorry`. -/
import LongTable.S10b3

open MeasureTheory

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

local notation "ℍ" => Quaternion ℝ

def imq (w : ℍ) : ℍ := ⟨0, w.imI, w.imJ, w.imK⟩
def tq (w : ℍ) : ℝ := w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2

noncomputable def Psi (w : ℍ) : ℍ := (w.re * Cf (tq w)) • (1 : ℍ) + (w.re * Kf (tq w)) • imq w

noncomputable def reL : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun w => w.re, map_add' := fun a b => by simp, map_smul' := fun c a => by simp }
noncomputable def iL : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun w => w.imI, map_add' := fun a b => by simp, map_smul' := fun c a => by simp }
noncomputable def jL : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun w => w.imJ, map_add' := fun a b => by simp, map_smul' := fun c a => by simp }
noncomputable def kL : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun w => w.imK, map_add' := fun a b => by simp, map_smul' := fun c a => by simp }
noncomputable def imL : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := imq, map_add' := fun a b => by ext <;> simp [imq], map_smul' := fun c a => by ext <;> simp [imq] }

@[simp] theorem reL_apply (w : ℍ) : reL w = w.re := rfl
@[simp] theorem iL_apply (w : ℍ) : iL w = w.imI := rfl
@[simp] theorem jL_apply (w : ℍ) : jL w = w.imJ := rfl
@[simp] theorem kL_apply (w : ℍ) : kL w = w.imK := rfl
@[simp] theorem imL_apply (w : ℍ) : imL w = imq w := rfl

/-- the derivative of `tq` -/
noncomputable def tD (w : ℍ) : ℍ →L[ℝ] ℝ :=
  (2 * w.imI) • iL + (2 * w.imJ) • jL + (2 * w.imK) • kL

theorem hasFDerivAt_tq (w : ℍ) : HasFDerivAt tq (tD w) w := by
  have a := iL.hasFDerivAt (x := w)
  have b := jL.hasFDerivAt (x := w)
  have c := kL.hasFDerivAt (x := w)
  have h : HasFDerivAt tq _ w := ((a.pow 2).add (b.pow 2)).add (c.pow 2)
  refine h.congr_fderiv ?_
  ext h
  simp [tD]

/-- the derivative of `Ψ` -/
noncomputable def DPsi (w : ℍ) : ℍ →L[ℝ] ℍ :=
  (reL.smulRight (Cf (tq w) • (1 : ℍ)) + (w.re * (-(Kf (tq w)) / 4)) • (tD w).smulRight (1 : ℍ)) +
  ((reL.smulRight (Kf (tq w) • imq w)) +
    (w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w))) • (tD w).smulRight (imq w)) +
  (w.re * Kf (tq w)) • imL

theorem hasFDerivAt_Psi (w : ℍ) (ht : 0 < tq w) : HasFDerivAt Psi (DPsi w) w := by
  have hC := (hasDerivAt_Cf ht).comp_hasFDerivAt w (hasFDerivAt_tq w)
  have hK := (hasDerivAt_Kf ht).comp_hasFDerivAt w (hasFDerivAt_tq w)
  have hr := reL.hasFDerivAt (x := w)
  have hA := hr.mul hC
  have hB := hr.mul hK
  have h1 := hA.smul_const (1 : ℍ)
  have h2 := hB.smul (imL.hasFDerivAt (x := w))
  have h3 : HasFDerivAt Psi _ w := h1.add h2
  refine h3.congr_fderiv ?_
  ext h <;> simp [DPsi, tD, Function.comp] <;> ring

end LieSU2
end Lat3
end UVLean
