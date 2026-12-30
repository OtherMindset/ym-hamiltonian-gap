/- Reply 21, job A (part 2): `ddk` is a null kernel; the torus hypothesis in terms of `dT`; Lemma 7.2 in the
   plaquette convention.  No `sorry`. -/
import LongTable.S8a1
import LongTable.Torus1

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- the generator of the null kernel `C · D*D`: `τ_i(x) = C ([x = -e_i] - [x = 0])` -/
noncomputable def tau0 (C : ℝ) (i : Fin 3) (x : ZP) : ℝ :=
  C * ((if x = -eZ i then 1 else 0) - (if x = 0 then 1 else 0))

theorem Kn_tau0 (C : ℝ) (i j : Fin 3) (d : ZP) :
    Kn (tau0 C) (fun _ _ => 0) i j d = C * SymE.ddk i j d := by
  unfold Kn tau0 SymE.ddk
  have h1 : (d - eZ j = -eZ i) ↔ (d = SymE.ev j - SymE.ev i) := by
    rw [sub_eq_iff_eq_add]
    have : SymE.ev j - SymE.ev i = -eZ i + eZ j := by unfold SymE.ev eZ; abel
    rw [this]
  have h2 : (d - eZ j = 0) ↔ (d = SymE.ev j) := by
    rw [sub_eq_zero]; rfl
  have h3 : (d = -eZ i) ↔ (d = -SymE.ev i) := Iff.rfl
  simp only [h1, h2, h3]
  ring

theorem toP_mt (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (C : ℝ) :
    toP (SymE.mt (toP m₀) C) =
      fun I J d => m₀ I J d + nulK (tau0 C) (fun _ _ => 0) I J d := by
  funext I J d
  have : nulK (tau0 C) (fun _ _ => 0) I J d = sg I * sg J * (C * SymE.ddk (Fin.rev I) (Fin.rev J) d) := by
    unfold nulK; rw [Kn_tau0]
  rw [this]
  have h := congrFun (congrFun (congrFun (toP_toP m₀) I) J) d
  unfold SymE.mt
  simp only [toP, sg_rev, Fin.rev_rev] at h ⊢
  have h1 := sg_sq I
  have h2 := sg_sq J
  calc sg I * sg J * (sg I * sg J * m₀ I J d + C * SymE.ddk I.rev J.rev d)
      = (sg I * sg I) * (sg J * sg J) * m₀ I J d + sg I * sg J * (C * SymE.ddk I.rev J.rev d) := by ring
    _ = _ := by rw [h1, h2]; ring

end SymF
end Lat3
end UVLean
