/- Reply 30, property 2 of Ψ, part 2: gauge covariance of `ρ_c`, `t_c`.  No `sorry`. -/
import LongTable.S12l1
import LongTable.S12c2
import LongTable.S11y2
import LongTable.S11r9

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
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

/-- `ζ ↦ Ad_k ζ` on all free coordinates -/
noncomputable def adFr (k : Site n' → G) (ζ : Fr N n' → Lg.𝔤) : Fr N n' → Lg.𝔤 := fun f => Lg.Ad (k f.1.1) (ζ f)

theorem extZ_adFr (k : Site n' → G) (ζ : Fr N n' → Lg.𝔤) :
    extZ Lg N (adFr Lg N k ζ) = Ext.xg Lg k (extZ Lg N ζ) := by
  funext l
  by_cases h : isFree N l
  · simp [extZ, adFr, Ext.xg, h]
  · simp [extZ, Ext.xg, h]

variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

theorem extZ_Bmap_gauge (k : Site n' → G) (ζ : Fr N n' → Lg.𝔤)
    (hcoer' : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m (gact k U) y y) :
    extZ Lg N (Bmap Lg R m (gact k U) N lab r hcoer' (adFr Lg N k ζ)) =
      Ext.xg Lg k (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) := by
  rw [extZ_Bmap, extZ_Bmap, extZ_adFr]
  have : ∀ c, Ec Lg R m (gact k U) N lab r c (Ext.xg Lg k (extZ Lg N ζ)) =
      Ext.xg Lg k (Ec Lg R m U N lab r c (extZ Lg N ζ)) := fun c =>
    Ec_gauge_fine Lg R m U N lab r k (hcoer c) _
  simp only [this]
  funext l
  simp [Ext.xg, Finset.sum_apply, map_sum]

theorem rhoC_gauge (jf : Lg.𝔤 → ℝ) (hjf : ∀ h X, jf (Lg.Ad h X) = jf X)
    (ω : (CubeLink R → G) → ℝ) (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (g : ℝ)
    (xf : Link n' → Lg.𝔤) (k : Site n' → G)
    (hcoer' : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m (gact k U) y y)
    (c : Cube.CS n' N) (ζ : Fr N n' → Lg.𝔤) :
    rhoC Lg R m (gact k U) N lab r hcoer' jf ω g (Ext.xg Lg k xf) c (adFr Lg N k ζ) =
      rhoC Lg R m U N lab r hcoer jf ω g xf c ζ := by
  unfold rhoC
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [extZ_Bmap_gauge Lg R m U N lab r hcoer k ζ hcoer']
  have : Ext.xg Lg k xf + Ext.xg Lg k (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) =
      Ext.xg Lg k (xf + extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) := by
    funext l; simp [Ext.xg]
  rw [this]
  exact Ext.rtz_gauge Lg N jf hjf m ω hω g k U _ z

theorem tC_gauge (jf : Lg.𝔤 → ℝ) (hjf : ∀ h X, jf (Lg.Ad h X) = jf X)
    (ω : (CubeLink R → G) → ℝ) (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (g : ℝ)
    (xf : Link n' → Lg.𝔤) (k : Site n' → G)
    (hcoer' : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m (gact k U) y y)
    (c : Cube.CS n' N) (ζ : Fr N n' → Lg.𝔤) :
    tC Lg R m (gact k U) N lab r hcoer' jf ω g (Ext.xg Lg k xf) c (adFr Lg N k ζ) =
      tC Lg R m U N lab r hcoer jf ω g xf c ζ := by
  unfold tC
  rw [rhoC_gauge Lg R m U N lab r hcoer jf hjf ω hω g xf k hcoer' c ζ]

end Blk
end Lat3
end UVLean
