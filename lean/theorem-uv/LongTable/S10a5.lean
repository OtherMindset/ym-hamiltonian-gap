/- Reply 22, job A7 (fine-lattice form): gauge covariance of `L`, `Q`. No `sorry`. -/
import LongTable.S10a4

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

/-- the transformed field `x'_l = Ad(h_{root l}) x_l` -/
def xg (hh : Site n → G) (x : Link n → Lg.𝔤) : Link n → Lg.𝔤 := fun l => Lg.Ad (hh l.1) (x l)

theorem L0_gauge (hh : Site n → G) (v : Conf n G) (x : Link n → Lg.𝔤) (z : Site n) (I : Fin 3) :
    L0 Lg (gact hh v) (xg Lg hh x) z I = Lg.Ad (hh z) (L0 Lg v x z I) := by
  unfold L0 xg gact
  simp only [map_sub, map_add, map_mul, map_inv, LinearIsometryEquiv.coe_mul, Function.comp_apply,
    LinearIsometryEquiv.symm_apply_apply]
  have a1 : ∀ (k : G) (w : Lg.𝔤), (Lg.Ad k)⁻¹ ((Lg.Ad k) w) = w := fun k w => by
    have : ((Lg.Ad k)⁻¹ * Lg.Ad k) w = w := by rw [inv_mul_cancel]; rfl
    exact this
  simp only [a1]

theorem phiC_gauge (g : ℝ) (hh : Site n → G) (v : Conf n G) (z : Site n) (I : Fin 3) :
    phiC Lg g (gact hh v) z I = Lg.Ad (hh z) (phiC Lg g v z I) := by
  unfold phiC
  rw [hol_gauge, Fhol_conj, map_smul]

theorem Lc_gauge (g : ℝ) (hh : Site n → G) (v : Conf n G) (x : Link n → Lg.𝔤) (z : Site n) (I : Fin 3) :
    Lc Lg g (gact hh v) (xg Lg hh x) z I = Lg.Ad (hh z) (Lc Lg g v x z I) := by
  unfold Lc
  rw [L0_gauge, phiC_gauge, map_add]

/-- A7: `Q(x^h; V^h) = Q(x; V)`. -/
theorem Q_gauge (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (hh : Site n → G) (v : Conf n G)
    (x : Link n → Lg.𝔤) :
    Qf Lg R m g (gact hh v) (xg Lg hh x) = Qf Lg R m g v x := by
  unfold Qf qT
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun d _ => ?_
  unfold T0
  rw [Lc_gauge, Lc_gauge, Tst_gauge]
  simp only [map_mul, map_inv, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  rw [LinearIsometryEquiv.inner_map_map]
  simp

end Ext
end Lat3
end UVLean
