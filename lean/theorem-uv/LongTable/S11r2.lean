/- Reply 25, job C3 (part 2): mixed terms vanish beyond range. No `sorry`. -/
import LongTable.S11r1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

theorem Ec_far (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (hRN : R + 2 ≤ N)
    (hn2 : ∀ i, R + 2 ≤ n' i / 2) (c c' : Cube.CS n' N) (hcc : 2 * r + 5 ≤ Cube.cdc c c')
    (ζ ζ' : Link n' → Lg.𝔤) :
    Ext.Hb Lg R m U (Ec Lg R m U N lab r c ζ) (Ec Lg R m U N lab r c' ζ') = 0 := by
  refine Ext.Hb_far Lg R m U _ _ hn2 fun l l' hl hl' => ?_
  obtain ⟨v, hv, -, hvl⟩ := Ec_support Lg R m U N lab r hcoer hN hd c ζ l hl
  obtain ⟨v', hv', -, hvl'⟩ := Ec_support Lg R m U N lab r hcoer hN hd c' ζ' l' hl'
  rw [mem_Ball] at hv hv'
  have t1 := Cube.cdc_tri c v c'
  have t2 := Cube.cdc_tri v v' c'
  rw [Cube.cdc_symm c v] at t1
  have hvv : 5 ≤ Cube.cdc v v' := by omega
  have f1 := cell_far N hN hd v v' l hvl
  have f2 := cell_near N hN hd h4 v' v' (by rw [cdc_self]; omega) l' hvl'
  have tri := dst_tri l.1 l'.1 (cellRoot N v')
  have h5 : N * 5 ≤ N * Cube.cdc v v' := Nat.mul_le_mul_left N hvv
  omega

end Blk
end Lat3
end UVLean
