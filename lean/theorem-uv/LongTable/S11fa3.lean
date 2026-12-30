/- Reply 27 §3, fact 2: locality of `𝔅`. `(𝔅ζ)_l` depends only on the fibres of the cells within distance `r+1` of the root
cell of `l`. No `sorry`. -/
import LongTable.S11fa2
import LongTable.S11bh1
import LongTable.S11r1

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

theorem Bmap_local (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (hlab : Function.Injective lab)
    (ζ ζ' : Fr N n' → Lg.𝔤) (l : Fr N n')
    (hζ : ∀ e : Fr N n', Cube.cdc (ownerOf N lab hN hd e) (csS (n := cn n' N) N l.1.1) ≤ r + 1 → ζ e = ζ' e) :
    Bmap Lg R m U N lab r hcoer ζ l = Bmap Lg R m U N lab r hcoer ζ' l := by
  simp only [Bmap, LinearMap.comp_apply, restrF, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply]
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : Cube.cdc c (csS (n := cn n' N) N l.1.1) ≤ r + 1
  · have hov : ownVec Lg N lab c (extZ Lg N ζ) = ownVec Lg N lab c (extZ Lg N ζ') := by
      funext k
      by_cases ho : Own N lab c k
      · have hf : isFree N k := ho.1
        have hown : ownerOf N lab hN hd ⟨k, hf⟩ = c :=
          own_unique N lab hlab (ownerOf_own N lab hN hd ⟨k, hf⟩) ho
        have := hζ ⟨k, hf⟩ (by rw [hown]; exact hc)
        simp [ownVec, ho, extZ, hf, this]
      · simp [ownVec, ho]
    show Ec Lg R m U N lab r c (extZ Lg N ζ) l.1 = Ec Lg R m U N lab r c (extZ Lg N ζ') l.1
    unfold Ec
    rw [hov]
  · have h0 : ∀ ξ : Link n' → Lg.𝔤, Ec Lg R m U N lab r c ξ l.1 = 0 := by
      intro ξ
      by_contra hne
      obtain ⟨v, hv, _, hl⟩ := Ec_support Lg R m U N lab r hcoer hN hd c ξ l.1 hne
      have h1 := csS_closed N hN hd h4 v l.1 hl
      have h2 := (mem_Ball N r c v).1 hv
      have h3 := Cube.cdc_tri c v (csS (n := cn n' N) N l.1.1)
      have h5 := Cube.cdc_symm c v
      have h6 := Cube.cdc_symm v (csS (n := cn n' N) N l.1.1)
      apply hc; omega
    show Ec Lg R m U N lab r c (extZ Lg N ζ) l.1 = Ec Lg R m U N lab r c (extZ Lg N ζ') l.1
    rw [h0, h0]

end Blk
end Lat3
end UVLean
