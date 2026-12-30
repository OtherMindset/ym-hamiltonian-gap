/- Reply 21, job A (part 3): `dT` on the torus with equal sides is `sg I · curlM`; the hypothesis of Lemma 7.2
   in plaquette form.  No `sorry`. -/
import LongTable.S8a2

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem shZ_ev_eq_shift {M : ℕ} [NeZero M] (μ : Fin 3) (z : SymE.TZ M) :
    SymE.shZ (SymE.ev μ) z = Lat3.shift (n := fun _ : Fin 3 => M) μ z := by
  funext l
  unfold SymE.shZ SymE.ev Lat3.shift Lat3.ee
  by_cases h : l = μ
  · subst h; simp
  · simp [h]

theorem shZ_eq_add_dsp {M : ℕ} (d : ZP) (z : SymE.TZ M) :
    SymE.shZ d z = z + Lat3.dsp (fun _ : Fin 3 => M) d := by
  funext l; rfl

theorem dT_eq_curlM {M : ℕ} [NeZero M] (A : SymE.TZ M → Fin 3 → ℝ) (z : SymE.TZ M) (I : Fin 3) :
    UVLean.Cube.dT (n := fun _ : Fin 3 => M) (fun l => A l.1 l.2) (z, I) =
      sg I * SymE.curlM A z (Fin.rev I) := by
  fin_cases I <;>
  · simp only [UVLean.Cube.dT, Lat3.planeDirs, SymE.curlM, sg, Fin.rev]
    simp only [← shZ_ev_eq_shift]
    simp [SymE.ev]
    ring

end SymF
end Lat3
end UVLean
