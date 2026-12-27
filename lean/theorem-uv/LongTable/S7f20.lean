/- Section 7, job F (part 20): single-link bound `|H_{ij}(d)| ≤ 32 ε`.  No `sorry`. -/
import LongTable.S7f19

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem shZ_add (M : ℕ) (d d' : ZP) (z : SymE.TZ M) :
    SymE.shZ d (SymE.shZ d' z) = SymE.shZ (d + d') z := by
  funext l
  simp only [SymE.shZ, Pi.add_apply]
  push_cast
  ring

theorem shZ_inj_aux (M : ℕ) [NeZero M] (R : ℕ) (hM : 2 * R + 1 ≤ M) (d d' : ZP) (hd : d ∈ Bx R)
    (hd' : d' ∈ Bx R) (h : SymE.shZ d' (0 : SymE.TZ M) = SymE.shZ d 0) : d' = d := by
  funext l
  have := congrFun h l
  simp only [SymE.shZ, Pi.zero_apply, zero_add] at this
  have h1 : ((d' l - d l : ℤ) : ZMod M) = 0 := by push_cast; rw [this]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have b1 := (mem_Bx R d).mp hd l
  have b2 := (mem_Bx R d').mp hd' l
  have hM' : (2 * R + 1 : ℤ) ≤ M := by exact_mod_cast hM
  obtain ⟨k, hk⟩ := h1
  by_contra hne
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hne; omega
  rcases lt_or_gt_of_ne hk0 with hk1 | hk1
  · nlinarith
  · nlinarith

end SymF
end Lat3
end UVLean
