/- Reply 25, job C3 (combined version, part 1): `0 ≤ Hb y y ≤ Cup Σ‖y‖²` from A6 and `L0_sq_le`. No `sorry`. -/
import LongTable.S11s4
import LongTable.S11r12

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)]

theorem Hb_bounds (E : LieEst Lg) (N : ℕ) (V : Conf n G)
    (κ : ℝ) (hκ : 0 < κ) (R W : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (hm : KernelOK κ R m) (hW1 : 1 ≤ W)
    (hW : 24 * κ ^ 2 * R * Cov.cR R ≤ W) (hnW : ∀ i, W + R + 1 ≤ n' i) (s' : ℝ) (hs0' : 0 ≤ s')
    (hs' : 6 * R * W * E.C * s' ≤ (8 * κ ^ 2 * Cov.cR R)⁻¹)
    (hpl : ∀ z I, Lg.dist1 (hol (Ucfg N (1 : Link n' → G) V) z I) ≤ s')
    (x : Link n' → Lg.𝔤) :
    0 ≤ Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) x x ∧
    Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) x x ≤
      (48 * (κ + 1 / (4 * κ))) * ∑ l : Link n', ‖x l‖ ^ 2 := by
  have hP := Ext.A6_pos Lg R m (Ucfg N (1 : Link n' → G) V) E κ W hm hW1 hW hnW s' hs0' hs'
    hpl (Ext.L0 Lg (Ucfg N (1 : Link n' → G) V) x)
  have e : Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) x x =
      Ext.qb Lg R m (Ext.T0 Lg (Ucfg N (1 : Link n' → G) V)) (Ext.L0 Lg (Ucfg N (1 : Link n' → G) V) x)
        (Ext.L0 Lg (Ucfg N (1 : Link n' → G) V) x) := by
    unfold Ext.Hb; ring
  rw [e]
  have hsq := L0_sq_le Lg (Ucfg N (1 : Link n' → G) V) x
  have h0 : 0 ≤ Cov.sq (Ext.L0 Lg (Ucfg N (1 : Link n' → G) V) x) := by
    unfold Cov.sq; positivity
  refine ⟨le_trans (by positivity) hP.1, hP.2.trans ?_⟩
  have : 0 ≤ κ + 1 / (4 * κ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsq this]

end Blk
end Lat3
end UVLean
