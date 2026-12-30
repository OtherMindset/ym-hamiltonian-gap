/- Reply 29, B3: gauge transport of the Dirichlet problem. `lb` is gauge covariant, `DirStat` transports along
`xg`, and the plaquette residual `Lc` has gauge-invariant norm. No `sorry`. -/
import LongTable.S11bf1
import LongTable.S11j1
import LongTable.S11y1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem lb_gauge (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (g : ℝ) (hh : Site n → G) (v : Conf n G) (y : Link n → Lg.𝔤) :
    Ext.lb Lg R m g (gact hh v) (Ext.xg Lg hh y) = Ext.lb Lg R m g v y := by
  have hx : Ext.L0 Lg (gact hh v) (Ext.xg Lg hh y) = fun z I => Lg.Ad (hh z) (Ext.L0 Lg v y z I) := by
    funext z I; exact Ext.L0_gauge Lg hh v y z I
  have hp : Ext.phiC Lg g (gact hh v) = fun z I => Lg.Ad (hh z) (Ext.phiC Lg g v z I) := by
    funext z I; exact Ext.phiC_gauge Lg g hh v z I
  unfold Ext.lb
  rw [hx, hp, Ext.qb_gauge, Ext.qb_gauge]

theorem DirStat_gauge (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (g : ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)] (S : Finset (Cube.CS n' N))
    (k : Site n' → G) (x : Link n' → Lg.𝔤) (hx : DirStat Lg R m g U N S x) :
    DirStat Lg R m g (gact k U) N S (Ext.xg Lg k x) := by
  refine ⟨(XSL_xg Lg N S k x).2 hx.1, ?_⟩
  intro y hy
  set k' : Site n' → G := fun z => (k z)⁻¹
  have e := xg_surj Lg k y
  have hy' : XSL Lg N S (Ext.xg Lg k' y) := (XSL_xg Lg N S k' y).2 hy
  have h := hx.2 _ hy'
  rw [← Ext.Hb_gauge Lg R m k U, ← lb_gauge Lg R m g k U] at h
  rw [e] at h
  exact h

theorem Lc_norm_gauge (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)] (g : ℝ) (hh : Site n → G)
    (v : Conf n G) (x : Link n → Lg.𝔤) (z : Site n) (I : Fin 3) :
    ‖Ext.Lc Lg g (gact hh v) (Ext.xg Lg hh x) z I‖ = ‖Ext.Lc Lg g v x z I‖ := by
  rw [Ext.Lc_gauge]; exact LinearIsometryEquiv.norm_map _ _

theorem Fhol_norm_gauge (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)] (hh : Site n → G)
    (v : Conf n G) (z : Site n) (I : Fin 3) :
    ‖Fhol Lg (hol (gact hh v) z I)‖ = ‖Fhol Lg (hol v z I)‖ := by
  rw [hol_gauge, Fhol_conj]; exact LinearIsometryEquiv.norm_map _ _

end Blk
end Lat3
end UVLean
