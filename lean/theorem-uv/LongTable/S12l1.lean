/- Reply 30, property 2 of Ψ, part 1: gauge covariance of the local remainder `r_z`, `r̃_z`.
Visible hypotheses: `ω` gauge invariant on cubes, `jf` invariant under `Ad`.  No `sorry`. -/
import LongTable.S11bg1
import LongTable.S10h3
import LongTable.ActionClass

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

open scoped Classical

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

theorem Uxv_gauge (g : ℝ) (hh : Site n → G) (v : Conf n G) (x : Link n → Lg.𝔤) :
    Uxv Lg g (gact hh v) (xg Lg hh x) = gact hh (Uxv Lg g v x) := by
  funext l
  unfold Uxv gact xg
  rw [← map_smul, Lg.expo_Ad]
  simp only [mul_assoc, inv_mul_cancel_left]

theorem Fch_gauge (hh : Site n → G) (v : Conf n G) (z : Site n) (I : Fin 3) :
    Fch Lg (gact hh v) z I = Lg.Ad (hh z) (Fch Lg v z I) := by
  unfold Fch
  rw [hol_gauge, Fhol_conj]

theorem rz_gauge {R : ℕ} (N : ℕ) (jf : Lg.𝔤 → ℝ) (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (ω : (CubeLink R → G) → ℝ) (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (g : ℝ)
    (hh : Site n → G) (v : Conf n G) (x : Link n → Lg.𝔤) (z : Site n) :
    rz Lg N jf m ω g (gact hh v) (xg Lg hh x) z = rz Lg N jf m ω g v x z := by
  unfold rz
  rw [Uxv_gauge, omegaAt_gauge ω hh hω]
  have hfree : ∀ μ : Fin 3, (if Blk.isFree N (z, μ) then Real.log (jf (g • xg Lg hh x (z, μ))) else 0) =
      (if Blk.isFree N (z, μ) then Real.log (jf (g • x (z, μ))) else 0) := by
    intro μ
    unfold xg
    rw [← map_smul, hjf]
  simp only [hfree]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Fch_gauge, Fch_gauge, Tst_gauge, Lc_gauge, Lc_gauge]
  simp only [map_mul, map_inv, LinearIsometryEquiv.coe_mul, Function.comp_apply, T0, Tst_gauge,
    LinearIsometryEquiv.inner_map_map]
  have a1 : ∀ (k : G) (w : Lg.𝔤), (Lg.Ad k)⁻¹ ((Lg.Ad k) w) = w := fun k w => by
    have : ((Lg.Ad k)⁻¹ * Lg.Ad k) w = w := by rw [inv_mul_cancel]; rfl
    exact this
  simp only [a1]

theorem rtz_gauge {R : ℕ} (N : ℕ) (jf : Lg.𝔤 → ℝ) (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (ω : (CubeLink R → G) → ℝ) (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (g : ℝ)
    (hh : Site n → G) (v : Conf n G) (x : Link n → Lg.𝔤) (z : Site n) :
    rtz Lg N jf m ω g (gact hh v) (xg Lg hh x) z = rtz Lg N jf m ω g v x z := by
  unfold rtz
  have hc : (∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (z + dsp n e, ν) → ‖xg Lg hh x (z + dsp n e, ν)‖ ≤ (N : ℝ) ^ 4) ↔
      (∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (z + dsp n e, ν) → ‖x (z + dsp n e, ν)‖ ≤ (N : ℝ) ^ 4) := by
    simp only [xg, LinearIsometryEquiv.norm_map]
  simp only [hc]
  rw [rz_gauge Lg N jf hjf m ω hω g hh v x z]

end Ext
end Lat3
end UVLean
