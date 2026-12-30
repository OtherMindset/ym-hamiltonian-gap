/- Reply 22, A6 (second half), part 1: the coordinates `h_e` of `U(h,1)`. No `sorry`. -/
import LongTable.S8b11
import LongTable.S8m4
import LongTable.S10a3

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open Cube7

open Classical in
theorem Ucfg_hh (N : ℕ) (hh : Link n' → G) (hz : ∀ l, (isTree N l ∨ isEdge N l) → hh l = 1) :
    Ucfg N hh (1 : Conf n G) = hh := by
  funext l
  unfold Ucfg
  by_cases ht : isTree N l
  · rw [if_pos ht, hz l (Or.inl ht)]
  · by_cases hc : isCross N l
    · by_cases he : isEdge N l
      · rw [if_neg ht, if_pos hc, if_pos he, hz l (Or.inr he)]; simp
      · rw [if_neg ht, if_pos hc, if_neg he]; simp
    · rw [if_neg ht, if_neg hc]

theorem pathU_one (N : ℕ) (z : Site n') : pathU (n := n) N (1 : Conf n' G) z = 1 := by
  unfold pathU Hc Cube7.hh
  simp [Cube7.toLF, Cube7.pull]

theorem hfree_Ucfg [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]
    (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (hh : Link n' → G) (hz : ∀ l, (isTree N l ∨ isEdge N l) → hh l = 1) (l : Link n') :
    hfree (n := n) N (Ucfg N hh (1 : Conf n G)) (dec N h (Ucfg N hh (1 : Conf n G))) l = hh l := by
  have hp : ∀ z, pathU (n := n) N (Ucfg N hh (1 : Conf n G)) z = 1 := by
    intro z
    rw [pathU_congr_tree N hN h hn (Ucfg N hh (1 : Conf n G)) 1 (fun l' hl' => ?_) z, pathU_one]
    unfold Ucfg; rw [if_pos hl']; rfl
  unfold hfree
  rw [hp, hp, dec_Ucfg N hN h hn]
  rw [Ucfg_hh N hh hz]
  simp

end Blk
end Lat3
end UVLean
