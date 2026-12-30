/- Reply 23, B2 (part 5): the values of `Θ`. No `sorry`. -/
import LongTable.S8m4

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

open Cube7

open Classical in
theorem TE_nonedge (N : ℕ) (W : Conf n' G) (l : Link n') (hl : ¬ isEdge N l) :
    TE (n := n) N W l = W l := by
  unfold TE Simul.upd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl, if_false]

open Classical in
theorem TE_edge (N : ℕ) (W : Conf n' G) (l : Link n') (hl : isEdge N l) :
    TE (n := n) N W l = pathU (n := n) N W l.1 * W l := by
  unfold TE Simul.upd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl, if_true, mul_one]

theorem Theta_tree (N : ℕ) (h : ∀ i, n' i = N * n i) (U : Conf n' G) (l : Link n') (ht : isTree N l) :
    Theta (n := n) N h U l = U l := by
  unfold Theta
  rw [TE_nonedge N _ l (tree_not_edge N l ht)]
  exact TF_nonfree N h U l (fun hf => hf.1 ht)

theorem Theta_free (N : ℕ) (h : ∀ i, n' i = N * n i) (U : Conf n' G) (l : Link n') (hl : isFree N l) :
    Theta (n := n) N h U l = hfree (n := n) N U (dec N h U) l := by
  unfold Theta
  rw [TE_nonedge N _ l hl.2]
  exact TF_free N h U l hl

theorem Theta_edge (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (U : Conf n' G) (l : Link n') (hl : isEdge N l) :
    Theta (n := n) N h U l = dec N h U (cl N l) := by
  unfold Theta
  rw [TE_edge N _ l hl]
  have h1 : TF (n := n) N h U l = U l := TF_nonfree N h U l (fun hf => hf.2 hl)
  have h2 : pathU (n := n) N (TF (n := n) N h U) l.1 = pathU (n := n) N U l.1 :=
    pathU_congr_tree N hN h hn _ _ (fun k hk => TF_nonfree N h U k (fun hf => hf.1 hk)) _
  rw [h1, h2]
  exact edge_line N hN h hn U l hl

end Blk
end Lat3
end UVLean
