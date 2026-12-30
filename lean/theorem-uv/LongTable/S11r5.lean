/- Reply 25, job C3 (part 5): the decaying mixed term, with the decay of `E_cζ - ζ` as a visible hypothesis. -/
import LongTable.S11r4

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

/-- exact reduction: `Hb(E_cζ, E_{c'}ζ') = Hb(E_cζ - ζ_own, y₂)` for `c` earlier than `c'` -/
theorem cross_reduce (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hRN : R + 2 ≤ N)
    (hn2 : ∀ i, R + 2 ≤ n' i / 2) (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (hr : 4 ≤ r)
    (c c' : Cube.CS n' N) (hlt : lab c < lab c') (ζ ζ' : Link n' → Lg.𝔤) :
    Ext.Hb Lg R m U (Ec Lg R m U N lab r c ζ) (Ec Lg R m U N lab r c' ζ') =
      Ext.Hb Lg R m U (Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ)
        (Ec Lg R m U N lab r c' ζ' - cutIn Lg N lab r c (Ec Lg R m U N lab r c' ζ')) := by
  set y := Ec Lg R m U N lab r c' ζ' with hy
  set y1 := cutIn Lg N lab r c y with hy1
  have hsplit : y = y1 + (y - y1) := by abel
  have h1 : Ext.Hb Lg R m U (Ec Lg R m U N lab r c ζ) y1 = 0 := by
    have := (Ec_stat Lg R m U N lab r c (hcoer c) ζ).2 y1
      (cutIn_mem Lg R m U N lab r hcoer c c' hlt ζ')
    simpa using this
  have h2 : Ext.Hb Lg R m U (ownVec Lg N lab c ζ) (y - y1) = 0 := by
    refine Ext.Hb_far Lg R m U _ _ hn2 fun l l' hl hl' => ?_
    have hown : Own N lab c l := by
      by_contra h; exact hl (by simp [ownVec, h])
    have hl1 := cell_near' N hN hd 0 (fun i => by have := hbig i; nlinarith) c c (by simp [cdc_self]) l hown.2.1
    obtain ⟨-, hl2⟩ := cutOut_support Lg R m U N lab r hcoer hN hd c c' hlt ζ' l' hl'
    have tri := dst_tri l'.1 l.1 (cellRoot N c)
    have hsym : Cube.dst l'.1 l.1 = Cube.dst l.1 l'.1 := Cube.dst_symm _ _
    have h5 : N * 4 ≤ N * r := Nat.mul_le_mul_left N hr
    have hh : Cube.dst l.1 (cellRoot N c) ≤ N := by simpa using hl1
    omega
  have e1 : Ec Lg R m U N lab r c ζ = ownVec Lg N lab c ζ + (Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ) := by abel
  conv_lhs => rw [hsplit]
  rw [Ext.Hb_add_right Lg R m U, h1, zero_add]
  conv_lhs => rw [e1]
  rw [Ext.Hb_add_left Lg R m U, h2, zero_add]

end Blk
end Lat3
end UVLean
