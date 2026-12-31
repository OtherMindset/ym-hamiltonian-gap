/- Reply 29, T1 (digit dictionary, part 3): `cdc` of cells `o + k`, injectivity of `k ↦ o + k`. No `sorry`. -/
import LongTable.S12i2

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

theorem cdc_cellAt (o : Cube.CS n' N) (k k' : ZP) (h : ∀ j, (k j - k' j).natAbs ≤ (n' j / N) / 2) :
    Cube.cdc (cellAt N o k) (cellAt N o k') = Finset.univ.sup (fun j => (k j - k' j).natAbs) := by
  unfold Cube.cdc
  congr 1
  funext j
  have : cellAt N o k j - cellAt N o k' j = (((k j - k' j : ℤ)) : ZMod (n' j / N)) := by
    simp [cellAt]
  rw [this]
  exact Cube.cd_of_int _ _ (h j)

theorem cellAt_inj (o : Cube.CS n' N) (k k' : ZP) (h : ∀ j, (k j - k' j).natAbs < n' j / N)
    (e : cellAt N o k = cellAt N o k') : k = k' := by
  funext j
  have := congrFun e j
  simp only [cellAt, add_right_inj] at this
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
  obtain ⟨s, hs⟩ := this
  have h1 := h j
  by_contra hne
  have hs0 : s ≠ 0 := by
    rintro rfl; apply hne; simp at hs; linarith
  have : ((n' j / N : ℕ) : ℤ) ≤ |k' j - k j| := by
    rw [hs, abs_mul]
    have : (1 : ℤ) ≤ |s| := Int.one_le_abs hs0
    simp only [Nat.abs_cast]
    nlinarith [(Nat.cast_nonneg (n' j / N) : (0 : ℤ) ≤ (n' j / N : ℕ))]
  have h2 : |k' j - k j| = ((k j - k' j).natAbs : ℤ) := by
    rw [abs_sub_comm]; exact Int.abs_eq_natAbs _
  omega

end Blk
end Lat3
end UVLean
