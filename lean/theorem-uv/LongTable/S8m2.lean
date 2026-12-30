/- Reply 23, B2 (part 2): digits of cell sites, the tree path depends only on tree links. No `sorry`. -/
import LongTable.S8b11
import LongTable.S8m1

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open Cube7

/-- the fine site with root `q` and digits `(x,y,w)` -/
def csite (N : ℕ) (n' : Tor) (q : Site n) (x y w : ℕ) : Site n' :=
  embSite N n' q + dsp n' (fun i => ![(x : ℤ), (y : ℤ), (w : ℤ)] i)

theorem csite_val (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (q : Site n)
    (x y w : ℕ) (hx : x < N) (hy : y < N) (hw : w < N) (j : Fin 3) :
    (csite N n' q x y w j).val = N * (q j).val + ![x, y, w] j := by
  haveI : NeZero (n j) := ⟨(hn j).ne'⟩
  have hr : ![x, y, w] j < N := by fin_cases j <;> simpa
  have hc : csite N n' q x y w j = ((N * (q j).val + ![x, y, w] j : ℕ) : ZMod (n' j)) := by
    fin_cases j <;> simp [csite, embSite, dsp]
  have hlt : N * (q j).val + ![x, y, w] j < n' j := by
    rw [h j]
    have h1 := ZMod.val_lt (q j)
    have : N * ((q j).val + 1) ≤ N * n j := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add] at this
    omega
  rw [hc, ZMod.val_natCast_of_lt hlt]

theorem csite_rm (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (q : Site n)
    (x y w : ℕ) (hx : x < N) (hy : y < N) (hw : w < N) (j : Fin 3) :
    rm N (csite N n' q x y w) j = ![x, y, w] j := by
  have hr : ![x, y, w] j < N := by fin_cases j <;> simpa
  simp only [rm, csite_val N hN h hn q x y w hx hy hw j]
  exact (dm N hN _ _ hr).2

theorem csite_csS (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (q : Site n)
    (x y w : ℕ) (hx : x < N) (hy : y < N) (hw : w < N) :
    csS (n := n) N (csite N n' q x y w) = q := by
  funext j
  haveI : NeZero (n j) := ⟨(hn j).ne'⟩
  have hr : ![x, y, w] j < N := by fin_cases j <;> simpa
  have : cs N (csite N n' q x y w) j = (q j).val := by
    simp only [cs, csite_val N hN h hn q x y w hx hy hw j]
    exact (dm N hN _ _ hr).1
  simp only [csS, this, ZMod.natCast_zmod_val]

/-- the link of the cell with root `q` at digits `(x,y,w)` in direction `μ` is the entry of
the `LF` field of the cell -/
theorem toLF_csite (N : ℕ) (U : Conf n' G) (q : Site n) (x y w : ℕ) (μ : Fin 3) :
    toLF (pull n' (embSite N n' q) U) x y w μ = U (csite N n' q x y w, μ) := rfl

theorem tree_csite (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (q : Site n)
    (x y w : ℕ) (hx : x < N) (hy : y < N) (hw : w < N) (μ : Fin 3)
    (h1 : ∀ j, μ < j → ![x, y, w] j = 0) (h2 : ![x, y, w] μ + 1 < N) :
    isTree N (csite N n' q x y w, μ) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · show rm N (csite N n' q x y w) j = 0
    rw [csite_rm N hN h hn q x y w hx hy hw j]; exact h1 j hj
  · show rm N (csite N n' q x y w) μ + 1 < N
    rw [csite_rm N hN h hn q x y w hx hy hw μ]; exact h2

/-- **The tree path depends only on tree links.** -/
theorem pathU_congr_tree (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (U U' : Conf n' G) (hU : ∀ l, isTree N l → U l = U' l) (z : Site n') :
    pathU (n := n) N U z = pathU (n := n) N U' z := by
  set q := csS (n := n) N z with hq
  rw [pathU_eq_hh N U z q hq.symm, pathU_eq_hh N U' z q hq.symm]
  have ha := rm_lt N hN z 0
  have hb := rm_lt N hN z 1
  have hc := rm_lt N hN z 2
  generalize rm N z 0 = a at *
  generalize rm N z 1 = b at *
  generalize rm N z 2 = c at *
  unfold hh
  have e1 : ((List.range a).map fun i => toLF (pull n' (embSite N n' q) U) i 0 0 0) =
      ((List.range a).map fun i => toLF (pull n' (embSite N n' q) U') i 0 0 0) := by
    refine List.map_congr_left (fun i hi => ?_)
    have hi := List.mem_range.1 hi
    rw [toLF_csite, toLF_csite]
    exact hU _ (tree_csite N hN h hn q i 0 0 (by omega) hN hN 0
      (fun j hj => by fin_cases j <;> simp at hj ⊢) (by simp; omega))
  have e2 : ((List.range b).map fun j => toLF (pull n' (embSite N n' q) U) a j 0 1) =
      ((List.range b).map fun j => toLF (pull n' (embSite N n' q) U') a j 0 1) := by
    refine List.map_congr_left (fun j hj => ?_)
    have hj := List.mem_range.1 hj
    rw [toLF_csite, toLF_csite]
    exact hU _ (tree_csite N hN h hn q a j 0 ha (by omega) hN 1
      (fun i hi => by fin_cases i <;> simp at hi ⊢) (by simp; omega))
  have e3 : ((List.range c).map fun k => toLF (pull n' (embSite N n' q) U) a b k 2) =
      ((List.range c).map fun k => toLF (pull n' (embSite N n' q) U') a b k 2) := by
    refine List.map_congr_left (fun k hk => ?_)
    have hk := List.mem_range.1 hk
    rw [toLF_csite, toLF_csite]
    exact hU _ (tree_csite N hN h hn q a b k ha hb (by omega) 2
      (fun i hi => by fin_cases i <;> simp at hi ⊢) (by simp; omega))
  rw [e1, e2, e3]

end Blk
end Lat3
end UVLean
