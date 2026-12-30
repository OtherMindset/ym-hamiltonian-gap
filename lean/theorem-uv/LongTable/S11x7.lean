/- C5, geometry (1): a block of fine sites has at most `N³` sites, and `r̃_z(x♭ + 𝔅ζ)` depends only on the fibres of cells
within `r+2` of the root cell of `z` (from `rtz_congr` and `Bmap_local`). No `sorry`. -/
import LongTable.S11fa3
import LongTable.S11w5
import LongTable.S8b7
import LongTable.S11be1
import LongTable.S11r7

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem block_card (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (q : Cube.CS n' N) :
    (Finset.univ.filter fun z : Site n' => csS (n := cn n' N) N z = q).card ≤ N ^ 3 := by
  have hdd : ∀ i, n' i = N * (cn n' N i) := fun i => by
    obtain ⟨k, hk⟩ := hd i
    show n' i = N * (n' i / N)
    rw [hk]; simp [Nat.mul_div_cancel_left _ hN]
  have hpos : ∀ i, 0 < cn n' N i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  have hcard : (Finset.univ.filter fun z : Site n' => csS (n := cn n' N) N z = q).card ≤
      (Fintype.piFinset fun _ : Fin 3 => Finset.range N).card := by
    refine Finset.card_le_card_of_injOn (fun z => fun i => rm N z i) ?_ ?_
    · intro z _
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      exact fun i => rm_lt N hN z i
    · intro z hz z' hz' hzz
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz hz'
      have e1 := site_of_cell (n := cn n' N) N hN hdd hpos z q hz
      have e2 := site_of_cell (n := cn n' N) N hN hdd hpos z' q hz'
      have : rmv N z = rmv N z' := by
        funext i; simp only [rmv]; exact congrArg (fun f => ((f i : ℕ) : ℤ)) hzz
      rw [e1, e2, this]
  refine hcard.trans (le_of_eq ?_)
  simp [Fintype.card_piFinset]


variable (N : ℕ) in
theorem extZ_free (ζ : Fr N n' → Lg.𝔤) (l : Link n') (hl : isFree N l) : extZ Lg N ζ l = ζ ⟨l, hl⟩ := by
  simp [extZ, hl]

variable (N : ℕ) in
theorem extZ_nonfree (ζ : Fr N n' → Lg.𝔤) (l : Link n') (hl : ¬ isFree N l) : extZ Lg N ζ l = 0 := by
  simp [extZ, hl]

variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

theorem rtz_local (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (h2 : ∀ i, 2 ≤ n' i / N)
    (hlab : Function.Injective lab) (hRN4 : 4 * R + 4 ≤ N) (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ)
    (xf : Link n' → Lg.𝔤) (hxf : ∀ l, ¬ isFree N l → xf l = 0) (z : Site n')
    (ζ ζ' : Fr N n' → Lg.𝔤)
    (hζ : ∀ e, ownerOf N lab hN hd e ∈ Ball N (r + 2) (csS (n := cn n' N) N z) → ζ e = ζ' e) :
    Ext.rtz Lg N jf m ω g U (xf + extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) z =
      Ext.rtz Lg N jf m ω g U (xf + extZ Lg N (Bmap Lg R m U N lab r hcoer ζ')) z := by
  refine Ext.rtz_congr Lg N jf m ω g U _ _ z ?_ ?_ ?_
  · intro l hl; simp [hxf l hl, extZ_nonfree Lg N _ l hl]
  · intro l hl; simp [hxf l hl, extZ_nonfree Lg N _ l hl]
  · intro e he ν hf
    have he' := (mem_Bx (4 * R + 4) e).1 he
    have hbd : ∀ i, |e i| ≤ N := fun i => by
      have := he' i; rw [abs_le]; constructor <;> omega
    have hc1 := cdc_csS_dsp N hN hd h2 z e hbd
    simp only [Pi.add_apply]
    rw [extZ_free Lg N _ _ hf, extZ_free Lg N _ _ hf]
    congr 1
    exact Bmap_local Lg R m U N lab r hcoer hN hd h4 hlab ζ ζ' ⟨_, hf⟩ (fun e' he' => by
      refine hζ e' ?_
      rw [mem_Ball]
      have t := Cube.cdc_tri (ownerOf N lab hN hd e') (csS (n := cn n' N) N (z + dsp n' e)) (csS (n := cn n' N) N z)
      simp only at he'
      omega)

end Blk
end Lat3
end UVLean
