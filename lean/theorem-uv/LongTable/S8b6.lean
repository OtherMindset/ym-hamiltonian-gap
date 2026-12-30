/- Reply 21, job B (part 6): the tree path of a fine site and the field `h`. No `sorry`. -/
import LongTable.S8b3
import LongTable.S8b5
import LongTable.S7c3

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- the remainder digits as a vector of `ℤ³` -/
def rmv (N : ℕ) (z : Site n') : Cube7.ZP := fun i => (rm N z i : ℤ)

theorem cs_lt (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (z : Site n') (i : Fin 3) :
    cs N z i < n i := by
  have : NeZero (n' i) := ⟨by rw [h]; exact (Nat.mul_pos hN (hn i)).ne'⟩
  have hv : (z i).val < N * n i := by rw [← h i]; exact ZMod.val_lt _
  unfold cs
  rw [Nat.div_lt_iff_lt_mul hN, mul_comm]; exact hv

/-- every fine site is the base point of its cell plus its remainder -/
theorem site_decomp (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (z : Site n') :
    z = embSite N n' (csS (n := n) N z) + dsp n' (rmv N z) := by
  funext i
  have : NeZero (n i) := ⟨(hn i).ne'⟩
  have : NeZero (n' i) := ⟨by rw [h]; exact (Nat.mul_pos hN (hn i)).ne'⟩
  have hcsv : (csS (n := n) N z i).val = cs N z i := by
    unfold csS
    exact ZMod.val_natCast_of_lt (cs_lt N hN h hn z i)
  have hd : N * cs N z i + rm N z i = (z i).val := Nat.div_add_mod _ N
  simp only [Pi.add_apply, embSite, dsp, rmv, hcsv]
  have : ((rm N z i : ℤ) : ZMod (n' i)) = ((rm N z i : ℕ) : ZMod (n' i)) := by simp
  rw [this, ← Nat.cast_add, hd, ZMod.natCast_zmod_val]

open Cube7 in
/-- the holonomy of the tree path from the root of the cell to `z` -/
noncomputable def pathU (N : ℕ) (U : Conf n' G) (z : Site n') : G :=
  Hc (Cube7.pull n' (embSite N n' (csS (n := n) N z)) U) (rmv N z)

open Classical in
/-- the field `h` of reply 21: `path(z) U_e path(z')⁻¹`, times `V_b⁻¹` on crossing links -/
noncomputable def hfree (N : ℕ) (U : Conf n' G) (V : Conf n G) (l : Link n') : G :=
  pathU (n := n) N U l.1 * U l * (pathU (n := n) N U (shift l.2 l.1))⁻¹ *
    (if isCross N l then (V (cl N l))⁻¹ else 1)

end Blk
end Lat3
end UVLean
