/- Reply 25, job C2 (part 1): `E_c` is linear. No `sorry`. -/
import LongTable.S11p2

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

theorem ownVec_add (c : Cube.CS n' N) (ζ ζ' : Link n' → Lg.𝔤) :
    ownVec Lg N lab c (ζ + ζ') = ownVec Lg N lab c ζ + ownVec Lg N lab c ζ' := by
  funext l; simp only [ownVec, Pi.add_apply]; split_ifs <;> simp

theorem ownVec_smul (c : Cube.CS n' N) (a : ℝ) (ζ : Link n' → Lg.𝔤) :
    ownVec Lg N lab c (a • ζ) = a • ownVec Lg N lab c ζ := by
  funext l; simp only [ownVec, Pi.smul_apply]; split_ifs <;> simp

variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

theorem Ec_add (c : Cube.CS n' N) (ζ ζ' : Link n' → Lg.𝔤) :
    Ec Lg R m U N lab r c (ζ + ζ') = Ec Lg R m U N lab r c ζ + Ec Lg R m U N lab r c ζ' := by
  have h1 := Ec_stat Lg R m U N lab r c (hcoer c) ζ
  have h2 := Ec_stat Lg R m U N lab r c (hcoer c) ζ'
  have h3 := Ec_stat Lg R m U N lab r c (hcoer c) (ζ + ζ')
  have h4 := Estat_add Lg R m U N (Sc N lab r c) _ _ _ _ h1 h2
  rw [← ownVec_add] at h4
  have := Estat_unique Lg R m U N (Sc N lab r c) (hcoer c) _ _ _ h3 h4
  have e := eq_add_of_sub_eq this
  rw [e, ownVec_add]; abel

theorem Ec_smul (c : Cube.CS n' N) (a : ℝ) (ζ : Link n' → Lg.𝔤) :
    Ec Lg R m U N lab r c (a • ζ) = a • Ec Lg R m U N lab r c ζ := by
  have h1 := Ec_stat Lg R m U N lab r c (hcoer c) ζ
  have h3 := Ec_stat Lg R m U N lab r c (hcoer c) (a • ζ)
  have h4 := Estat_smul Lg R m U N (Sc N lab r c) a _ _ h1
  rw [← ownVec_smul] at h4
  have := Estat_unique Lg R m U N (Sc N lab r c) (hcoer c) _ _ _ h3 h4
  have e := eq_add_of_sub_eq this
  rw [e, ownVec_smul, smul_sub]; abel

end Blk
end Lat3
end UVLean
