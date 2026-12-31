/- Reply 30, property 2 of Ψ, part 4: `hP`, `hCoer` transport along a gauge transformation.  No `sorry`. -/
import LongTable.S12l3

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]

theorem hP_gauge (k : Site n' → G) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y) :
    ∀ y, 0 ≤ Ext.Hb Lg R m (gact k U) y y := by
  intro y
  set k' : Site n' → G := fun z => (k z)⁻¹
  have e := xg_surj Lg k y
  rw [← e, Ext.Hb_gauge]
  exact hP _

theorem hCoer_gauge (k : Site n' → G) {Cz : ℝ}
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x) :
    ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m (gact k U) x x := by
  intro x hx
  set k' : Site n' → G := fun z => (k z)⁻¹
  have e := xg_surj Lg k x
  have hy : ∀ l, ¬ isFree N l → Ext.xg Lg k' x l = 0 := fun l hl => by simp [Ext.xg, hx l hl]
  have h1 := hCoer _ hy
  have h2 : ∑ l, ‖Ext.xg Lg k' x l‖ ^ 2 = ∑ l, ‖x l‖ ^ 2 := by
    simp [Ext.xg, LinearIsometryEquiv.norm_map]
  rw [h2] at h1
  have h3 : Ext.Hb Lg R m U (Ext.xg Lg k' x) (Ext.xg Lg k' x) = Ext.Hb Lg R m (gact k U) x x := by
    rw [← Ext.Hb_gauge Lg R m k U, e]
  rwa [h3] at h1

end Blk
end Lat3
end UVLean
