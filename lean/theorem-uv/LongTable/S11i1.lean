/- Reply 24, job B1, general `V` (part 1): gauge covariance of `H_V`, and `𝓧_S` is gauge invariant.
No `sorry`. -/
import LongTable.S10a5
import LongTable.S10a6
import LongTable.S11h5

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

theorem qb_gauge (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (hh : Site n → G) (v : Conf n G)
    (a b : Site n → Fin 3 → Lg.𝔤) :
    qb Lg R m (T0 Lg (gact hh v)) (fun z I => Lg.Ad (hh z) (a z I)) (fun z I => Lg.Ad (hh z) (b z I)) =
      qb Lg R m (T0 Lg v) a b := by
  unfold qb
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun d _ => ?_
  unfold T0
  rw [Tst_gauge]
  simp only [map_mul, map_inv, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  rw [LinearIsometryEquiv.inner_map_map]
  simp

theorem Hb_gauge (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (hh : Site n → G) (v : Conf n G)
    (x y : Link n → Lg.𝔤) :
    Hb Lg R m (gact hh v) (xg Lg hh x) (xg Lg hh y) = Hb Lg R m v x y := by
  have hx : L0 Lg (gact hh v) (xg Lg hh x) = fun z I => Lg.Ad (hh z) (L0 Lg v x z I) := by
    funext z I; exact L0_gauge Lg hh v x z I
  have hy : L0 Lg (gact hh v) (xg Lg hh y) = fun z I => Lg.Ad (hh z) (L0 Lg v y z I) := by
    funext z I; exact L0_gauge Lg hh v y z I
  unfold Hb
  rw [hx, hy, qb_gauge, qb_gauge]

theorem xg_inner (hh : Site n → G) (x y : Link n → Lg.𝔤) :
    ∑ l, inner ℝ (xg Lg hh y l) (xg Lg hh x l) = ∑ l, inner ℝ (y l) (x l) := by
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold xg
  rw [LinearIsometryEquiv.inner_map_map]

theorem xg_norm (hh : Site n → G) (x : Link n → Lg.𝔤) (l : Link n) : ‖xg Lg hh x l‖ = ‖x l‖ := by
  unfold xg; exact LinearIsometryEquiv.norm_map _ _

theorem xg_eq_zero (hh : Site n → G) (x : Link n → Lg.𝔤) (l : Link n) : xg Lg hh x l = 0 ↔ x l = 0 := by
  unfold xg; simp

/-- the inverse transformation -/
theorem xg_inv (hh : Site n → G) (x : Link n → Lg.𝔤) :
    xg Lg (fun z => (hh z)⁻¹) (xg Lg hh x) = x := by
  funext l
  unfold xg
  have : ((Lg.Ad (hh l.1)⁻¹) * (Lg.Ad (hh l.1))) (x l) = x l := by
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  simpa using this

end Ext
end Lat3
end UVLean
