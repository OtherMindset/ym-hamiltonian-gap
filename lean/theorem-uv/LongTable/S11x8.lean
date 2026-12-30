/- C5, geometry (2): `L⁰_{(z,I)}(extZ 𝔅ζ)` depends only on the fibres of cells within `r+2` of the root cell of `z`. No `sorry`. -/
import LongTable.S11x7
import LongTable.S11bi2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

theorem extZB_local (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N)
    (hlab : Function.Injective lab) (c0 : Cube.CS n' N) (l : Link n')
    (hl : Cube.cdc (csS (n := cn n' N) N l.1) c0 ≤ 1) (ζ ζ' : Fr N n' → Lg.𝔤)
    (hζ : ∀ e, ownerOf N lab hN hd e ∈ Ball N (r + 2) c0 → ζ e = ζ' e) :
    extZ Lg N (Bmap Lg R m U N lab r hcoer ζ) l = extZ Lg N (Bmap Lg R m U N lab r hcoer ζ') l := by
  by_cases hf : isFree N l
  · rw [extZ_free Lg N _ _ hf, extZ_free Lg N _ _ hf]
    exact Bmap_local Lg R m U N lab r hcoer hN hd h4 hlab ζ ζ' ⟨l, hf⟩ (fun e' he' => by
      refine hζ e' ?_
      rw [mem_Ball]
      have t := Cube.cdc_tri (ownerOf N lab hN hd e') (csS (n := cn n' N) N l.1) c0
      simp only at he'
      omega)
  · rw [extZ_nonfree Lg N _ _ hf, extZ_nonfree Lg N _ _ hf]

theorem L0B_local (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (h2 : ∀ i, 2 ≤ n' i / N)
    (hlab : Function.Injective lab) (z0 : Site n') (I : Fin 3) (ζ ζ' : Fr N n' → Lg.𝔤)
    (hζ : ∀ e, ownerOf N lab hN hd e ∈ Ball N (r + 2) (csS (n := cn n' N) N z0) → ζ e = ζ' e) :
    Ext.L0 Lg U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) z0 I =
      Ext.L0 Lg U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ')) z0 I := by
  have e1 : ∀ l : Link n', Cube.cdc (csS (n := cn n' N) N l.1) (csS (n := cn n' N) N z0) ≤ 1 →
      extZ Lg N (Bmap Lg R m U N lab r hcoer ζ) l = extZ Lg N (Bmap Lg R m U N lab r hcoer ζ') l :=
    fun l hl => extZB_local Lg R m U N lab r hcoer hN hd h4 hlab _ l hl ζ ζ' hζ
  unfold Ext.L0
  rw [e1 (z0, (planeDirs I).1) (by simp [Blk.cdc_self]),
    e1 (shift (planeDirs I).1 z0, (planeDirs I).2) (cdc_shift_root N hN hd h2 _ z0),
    e1 (shift (planeDirs I).2 z0, (planeDirs I).1) (cdc_shift_root N hN hd h2 _ z0),
    e1 (z0, (planeDirs I).2) (by simp [Blk.cdc_self])]

end Blk
end Lat3
end UVLean
