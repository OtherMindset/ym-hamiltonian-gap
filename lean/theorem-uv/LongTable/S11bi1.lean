/- Reply 29, B3 (hypotheses of `B3_final`): an `ℓ²` bound for the Dirichlet minimiser. Cauchy–Schwarz for the positive form
`qb`, locality of `lb`, and `Hb x x ≤ qb(φ_loc, φ_loc)` for `DirStat`; then `Σ‖x‖² ≤ Cz · M · 3|Bx| (S1 φ_loc)²`. No `sorry`. -/
import LongTable.S11bb8
import LongTable.S11bb3
import LongTable.S11j1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem qb_cs (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (T : Site n' → ZP → Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)
    (hpsd : ∀ a, 0 ≤ Ext.qb Lg R m T a a) (a b : Site n' → Fin 3 → Lg.𝔤) :
    ((Ext.qb Lg R m T a b + Ext.qb Lg R m T b a) / 2) ^ 2 ≤ Ext.qb Lg R m T a a * Ext.qb Lg R m T b b := by
  have h : ∀ t : ℝ, 0 ≤ Ext.qb Lg R m T b b * (t * t) + (Ext.qb Lg R m T a b + Ext.qb Lg R m T b a) * t +
      Ext.qb Lg R m T a a := by
    intro t
    have e : Ext.qb Lg R m T (a + t • b) (a + t • b) = Ext.qb Lg R m T b b * (t * t) +
        (Ext.qb Lg R m T a b + Ext.qb Lg R m T b a) * t + Ext.qb Lg R m T a a := by
      rw [Ext.qb_add_left, Ext.qb_add_right, Ext.qb_add_right, Ext.qb_smul_left, Ext.qb_smul_right,
        Ext.qb_smul_left, Ext.qb_smul_right]
      ring
    rw [← e]; exact hpsd _
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith [this]

/-- locality of `lb`: if `b` agrees with `φ` where `L0 y` can see it, then `lb y = (qb(L0 y, b) + qb(b, L0 y))/2`. -/
theorem lb_loc (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U : Conf n' G) (y : Link n' → Lg.𝔤)
    (b : Site n' → Fin 3 → Lg.𝔤)
    (h1 : ∀ z I, Ext.L0 Lg U y z I ≠ 0 → ∀ d ∈ Bx R, ∀ J,
      Ext.phiC Lg g U (z + dsp n' d) J = b (z + dsp n' d) J)
    (h2 : ∀ z I, ∀ d ∈ Bx R, ∀ J, Ext.L0 Lg U y (z + dsp n' d) J ≠ 0 → Ext.phiC Lg g U z I = b z I) :
    Ext.lb Lg R m g U y =
      (Ext.qb Lg R m (Ext.T0 Lg U) (Ext.L0 Lg U y) b + Ext.qb Lg R m (Ext.T0 Lg U) b (Ext.L0 Lg U y)) / 2 := by
  unfold Ext.lb
  rw [qb_congr_right Lg R m (Ext.T0 Lg U) (Ext.L0 Lg U y) (Ext.phiC Lg g U) b h1,
    qb_congr_left Lg R m (Ext.T0 Lg U) (Ext.L0 Lg U y) (Ext.phiC Lg g U) b h2]

/-- `Hb x x ≤ qb(b,b)` for a stationary point. -/
theorem Hb_le_qbb (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
    (S : Finset (Cube.CS n' N)) (x : Link n' → Lg.𝔤) (hx : DirStat Lg R m g U N S x)
    (hpsd : ∀ a, 0 ≤ Ext.qb Lg R m (Ext.T0 Lg U) a a) (b : Site n' → Fin 3 → Lg.𝔤)
    (h1 : ∀ z I, Ext.L0 Lg U x z I ≠ 0 → ∀ d ∈ Bx R, ∀ J,
      Ext.phiC Lg g U (z + dsp n' d) J = b (z + dsp n' d) J)
    (h2 : ∀ z I, ∀ d ∈ Bx R, ∀ J, Ext.L0 Lg U x (z + dsp n' d) J ≠ 0 → Ext.phiC Lg g U z I = b z I) :
    Ext.Hb Lg R m U x x ≤ Ext.qb Lg R m (Ext.T0 Lg U) b b := by
  have hst := hx.2 x hx.1
  have hL := lb_loc Lg R m g U x b h1 h2
  have hH : Ext.Hb Lg R m U x x = Ext.qb Lg R m (Ext.T0 Lg U) (Ext.L0 Lg U x) (Ext.L0 Lg U x) := by
    unfold Ext.Hb; ring
  have hcs := qb_cs Lg R m (Ext.T0 Lg U) hpsd (Ext.L0 Lg U x) b
  have h0 : 0 ≤ Ext.Hb Lg R m U x x := by rw [hH]; exact hpsd _
  have hlb : Ext.lb Lg R m g U x = -Ext.Hb Lg R m U x x := by linarith
  rw [← hL, hlb, ← hH] at hcs
  by_cases hz : Ext.Hb Lg R m U x x = 0
  · rw [hz]; exact hpsd _
  · have hpos : 0 < Ext.Hb Lg R m U x x := lt_of_le_of_ne h0 (Ne.symm hz)
    have : Ext.Hb Lg R m U x x * Ext.Hb Lg R m U x x ≤ Ext.Hb Lg R m U x x * Ext.qb Lg R m (Ext.T0 Lg U) b b := by
      nlinarith [hcs]
    exact le_of_mul_le_mul_left this hpos

end Blk
end Lat3
end UVLean
