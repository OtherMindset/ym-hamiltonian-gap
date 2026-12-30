/- Reply 25, job C2 (part 3): `det 𝔅 = 1`. No `sorry`. -/
import LongTable.S11p4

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

/-- `E_c ζ = 0` if `ζ` vanishes on `own(c)` -/
theorem Ec_zero_of (c : Cube.CS n' N) (ζ : Link n' → Lg.𝔤) (h : ownVec Lg N lab c ζ = 0) :
    Ec Lg R m U N lab r c ζ = 0 := by
  have h0 : ownVec Lg N lab c (0 : Link n' → Lg.𝔤) = 0 := by funext l; simp [ownVec]
  have e : Ec Lg R m U N lab r c ζ = Ec Lg R m U N lab r c 0 := by
    unfold Ec; rw [h, h0]
  have := Ec_smul Lg R m U N lab r hcoer c 0 (0 : Link n' → Lg.𝔤)
  simp only [zero_smul] at this
  rw [e, this]

/-- entries of `Bmap` on a single-link input -/
theorem Bmap_single (hlab : Function.Injective lab)
    (l' l : Fr N n') (c' : Cube.CS n' N) (hc' : Own N lab c' l'.1) (v : Lg.𝔤) :
    Bmap Lg R m U N lab r hcoer (Pi.single l' v) l = Ec Lg R m U N lab r c' (extZ Lg N (Pi.single l' v)) l.1 := by
  simp only [Bmap, LinearMap.comp_apply, restrF, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply]
  rw [Finset.sum_apply, Finset.sum_eq_single c']
  · rfl
  · intro c _ hc
    have : ownVec Lg N lab c (extZ Lg N (Pi.single l' v)) = 0 := by
      funext x
      simp only [ownVec, Pi.zero_apply]
      split_ifs with hx
      · by_cases hxl : x = l'.1
        · subst hxl
          exact absurd (own_unique N lab hlab hx hc') hc
        · simp only [extZ, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hx.1]
          have : (⟨x, hx.1⟩ : Fr N n') ≠ l' := fun h => hxl (congrArg Subtype.val h)
          simp [this]
      · rfl
    have h2 := Ec_zero_of Lg R m U N lab r hcoer c _ this
    show Ec Lg R m U N lab r c _ l.1 = 0
    rw [h2]; rfl
  · intro h; exact absurd (Finset.mem_univ c') h

end Blk
end Lat3
end UVLean
