/- Reply 27, item 2: gauge invariance `Z_c(V^k) = Z_c(V)`.  No `sorry`.
`Ec` commutes with `xg k`, so `aBlock (gact k U) (Ad_k ξ) = aBlock U ξ`, and `ξ ↦ Ad_k ξ` preserves the product measure. -/
import LongTable.S11u12
import LongTable.S11i1

open scoped Classical
open MeasureTheory Module

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

theorem xg_add (k : Site n' → G) (x y : Link n' → Lg.𝔤) :
    Ext.xg Lg k (x + y) = Ext.xg Lg k x + Ext.xg Lg k y := by
  funext l; simp [Ext.xg]

theorem xg_surj (k : Site n' → G) (y : Link n' → Lg.𝔤) :
    Ext.xg Lg k (Ext.xg Lg (fun z => (k z)⁻¹) y) = y := by
  have := Ext.xg_inv Lg (fun z => (k z)⁻¹) y
  simpa using this

theorem XSL_xg (S : Finset (Cube.CS n' N)) (k : Site n' → G) (x : Link n' → Lg.𝔤) :
    XSL Lg N S (Ext.xg Lg k x) ↔ XSL Lg N S x := by
  unfold XSL
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun l hl => (Ext.xg_eq_zero Lg k x l).1 (h1 l hl),
      fun c hc l hl => (Ext.xg_eq_zero Lg k x l).1 (h2 c hc l hl)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun l hl => (Ext.xg_eq_zero Lg k x l).2 (h1 l hl),
      fun c hc l hl => (Ext.xg_eq_zero Lg k x l).2 (h2 c hc l hl)⟩

theorem ownVec_xg (c : Cube.CS n' N) (k : Site n' → G) (ζ : Link n' → Lg.𝔤) :
    ownVec Lg N lab c (Ext.xg Lg k ζ) = Ext.xg Lg k (ownVec Lg N lab c ζ) := by
  funext l; by_cases h : Own N lab c l <;> simp [ownVec, h, Ext.xg]

theorem hcoer_gauge (S : Finset (Cube.CS n' N)) (k : Site n' → G)
    (h : ∀ y, XSL Lg N S y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y) :
    ∀ y, XSL Lg N S y → y ≠ 0 → 0 < Ext.Hb Lg R m (gact k U) y y := by
  intro y hy hne
  set k' : Site n' → G := fun z => (k z)⁻¹
  have e := xg_surj Lg k y
  have hy' : XSL Lg N S (Ext.xg Lg k' y) := (XSL_xg Lg N S k' y).2 hy
  have hne' : Ext.xg Lg k' y ≠ 0 := by
    intro h0; apply hne; rw [← e, h0]; funext l; simp [Ext.xg]
  have := h _ hy' hne'
  rw [← Ext.Hb_gauge Lg R m k U] at this
  rw [e] at this
  exact this

theorem Ec_gauge_fine (k : Site n' → G)
    (hcoer : ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y) (ζ : Link n' → Lg.𝔤) :
    Ec Lg R m (gact k U) N lab r c (Ext.xg Lg k ζ) = Ext.xg Lg k (Ec Lg R m U N lab r c ζ) := by
  have hc' := hcoer_gauge Lg R m U N (Sc N lab r c) k hcoer
  have s1 := Ec_stat Lg R m (gact k U) N lab r c hc' (Ext.xg Lg k ζ)
  have s0 := Ec_stat Lg R m U N lab r c hcoer ζ
  have s2 : Estat Lg R m (gact k U) N (Sc N lab r c) (ownVec Lg N lab c (Ext.xg Lg k ζ))
      (Ext.xg Lg k (Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ)) := by
    refine ⟨(XSL_xg Lg N _ k _).2 s0.1, fun y hy => ?_⟩
    set k' : Site n' → G := fun z => (k z)⁻¹
    have e := xg_surj Lg k y
    have hy' : XSL Lg N (Sc N lab r c) (Ext.xg Lg k' y) := (XSL_xg Lg N _ k' y).2 hy
    rw [ownVec_xg, ← xg_add, ← e, Ext.Hb_gauge]
    exact s0.2 _ hy'
  have := Estat_unique Lg R m (gact k U) N _ hc' _ _ _ s1 s2
  have h3 : Ec Lg R m (gact k U) N lab r c (Ext.xg Lg k ζ) =
      ownVec Lg N lab c (Ext.xg Lg k ζ) + (Ec Lg R m (gact k U) N lab r c (Ext.xg Lg k ζ) - ownVec Lg N lab c (Ext.xg Lg k ζ)) := by abel
  rw [h3, this, ownVec_xg]
  have : Ext.xg Lg k (Ec Lg R m U N lab r c ζ) = Ext.xg Lg k (ownVec Lg N lab c ζ) + Ext.xg Lg k (Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ) := by
    rw [← xg_add]; congr 1; abel
  rw [this]

end Blk
end Lat3
end UVLean
