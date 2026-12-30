/- Reply 28 (B3 lift), step 13: `ℓ¹` bound for the Dirichlet minimiser `x` from the `ℓ²` bound on `D = x - x¹`
(`D_l2z`) and the bound on `x¹` (`x1_l1`), under the smallness `2 |Sup| Cz K1 ≤ 1`. No `sorry`. -/
import LongTable.S11bc3

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem x_l1 (Sup : Finset (Link n')) (x x1 A : Link n' → Lg.𝔤)
    (hxs : ∀ l, l ∉ Sup → x l = 0) (hx1s : ∀ l, l ∉ Sup → x1 l = 0)
    (Cz K1 T3 P : ℝ) (hCz : 0 < Cz) (hK1 : 0 ≤ K1) (hT3 : 0 ≤ T3)
    (hsmall : 2 * Sup.card * Cz * K1 ≤ 1)
    (hP : Ext.nx1 Lg x1 ≤ P)
    (hD : ∑ l, ‖(x - x1) l‖ ^ 2 ≤ (Cz * (K1 * (Ext.nx1 Lg x + Ext.nx1 Lg A) + T3)) ^ 2 * Sup.card) :
    Ext.nx1 Lg x ≤ 2 * (P + Sup.card * Cz * (K1 * Ext.nx1 Lg A + T3)) := by
  have nA := Ext.nx1_nonneg Lg A
  have nx := Ext.nx1_nonneg Lg x
  have hS0 : (0 : ℝ) ≤ Sup.card := Nat.cast_nonneg _
  have hsD : ∀ l, l ∉ Sup → (x - x1) l = 0 := fun l hl => by
    simp [Pi.sub_apply, hxs l hl, hx1s l hl]
  have cs := nx1_sq_le Lg Sup (x - x1) hsD
  set Q : ℝ := Cz * (K1 * (Ext.nx1 Lg x + Ext.nx1 Lg A) + T3) with hQ
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have hD2 : (Ext.nx1 Lg (x - x1)) ^ 2 ≤ (Sup.card * Q) ^ 2 := by
    calc _ ≤ Sup.card * ∑ l, ‖(x - x1) l‖ ^ 2 := cs
      _ ≤ Sup.card * (Q ^ 2 * Sup.card) := mul_le_mul_of_nonneg_left hD hS0
      _ = (Sup.card * Q) ^ 2 := by ring
  have hD1 : Ext.nx1 Lg (x - x1) ≤ Sup.card * Q :=
    abs_le_of_sq_le_sq' hD2 (by positivity) |>.2
  have tri : Ext.nx1 Lg x ≤ Ext.nx1 Lg x1 + Ext.nx1 Lg (x - x1) := by
    unfold Ext.nx1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have : x l = x1 l + (x - x1) l := by simp
    calc ‖x l‖ = ‖x1 l + (x - x1) l‖ := by rw [← this]
      _ ≤ _ := norm_add_le _ _
  have e : (Sup.card : ℝ) * Q = Sup.card * Cz * K1 * Ext.nx1 Lg x + Sup.card * Cz * (K1 * Ext.nx1 Lg A + T3) := by
    rw [hQ]; ring
  have h2 : Sup.card * Cz * K1 * Ext.nx1 Lg x ≤ Ext.nx1 Lg x / 2 := by
    have : Sup.card * Cz * K1 ≤ 1 / 2 := by linarith
    nlinarith
  nlinarith

end Blk
end Lat3
end UVLean
