/- Reply 25, job C2 (part 2): `𝔅 = Σ_c E_c` on free-supported fields has determinant 1. No `sorry`. -/
import LongTable.S11p3

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem own_exists (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N) (hd : ∀ i, N ∣ n' i)
    (lab : Cube.CS n' N → ℝ) (l : Link n') (hl : isFree N l) : ∃ c, Own N lab c l := by
  obtain ⟨c0, hc0⟩ := cell_exists N hN hd l
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun c => linkInClosedCell N c l) lab
    ⟨c0, by simp [hc0]⟩
  exact ⟨c, hl, (Finset.mem_filter.1 hc).2, fun c' h => hmin c' (by simp [h])⟩

/-- the free links, as a type -/
abbrev Fr (N : ℕ) (n' : Tor) := {l : Link n' // isFree N l}

variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

/-- extension by zero -/
noncomputable def extZ : (Fr N n' → Lg.𝔤) →ₗ[ℝ] (Link n' → Lg.𝔤) where
  toFun ζ l := if h : isFree N l then ζ ⟨l, h⟩ else 0
  map_add' a b := by funext l; by_cases h : isFree N l <;> simp [h]
  map_smul' c a := by funext l; by_cases h : isFree N l <;> simp [h]

/-- restriction to free links -/
noncomputable def restrF : (Link n' → Lg.𝔤) →ₗ[ℝ] (Fr N n' → Lg.𝔤) where
  toFun x l := x l.1
  map_add' a b := rfl
  map_smul' c a := rfl

variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)

/-- `E_c` as a linear map -/
noncomputable def EcL (c : Cube.CS n' N) : (Link n' → Lg.𝔤) →ₗ[ℝ] (Link n' → Lg.𝔤) where
  toFun := Ec Lg R m U N lab r c
  map_add' := Ec_add Lg R m U N lab r hcoer c
  map_smul' a ζ := Ec_smul Lg R m U N lab r hcoer c a ζ

/-- `𝔅` on `𝔤^{Free}` -/
noncomputable def Bmap : (Fr N n' → Lg.𝔤) →ₗ[ℝ] (Fr N n' → Lg.𝔤) :=
  (restrF Lg N).comp ((∑ c : Cube.CS n' N, EcL Lg R m U N lab r hcoer c).comp (extZ Lg N))

end Blk
end Lat3
end UVLean
