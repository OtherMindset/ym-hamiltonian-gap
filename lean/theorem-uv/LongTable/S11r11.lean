/- Reply 25, job C3 (part 8): the L² bound `Σ‖E_cζ‖² ≤ K Σ‖ζ‖²` from coercivity and the upper bound of `Hb`. No `sorry`. -/
import LongTable.S11r10

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

theorem Ec_l2 (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y) (Cup : ℝ) (hC : 0 ≤ Cup)
    (hUp : ∀ y, Ext.Hb Lg R m U y y ≤ Cup * ∑ l, ‖y l‖ ^ 2) (Cz : ℝ) (hCz : 0 ≤ Cz)
    (hlow : ∀ y : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → y l = 0) →
      ∑ l, ‖y l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U y y)
    (c : Cube.CS n' N) (ζ : Link n' → Lg.𝔤) (hζ : ownVec Lg N lab c ζ = ζ) :
    ∑ l, ‖Ec Lg R m U N lab r c ζ l‖ ^ 2 ≤ 2 * (1 + Cz * Cup) * ∑ l, ‖ζ l‖ ^ 2 := by
  set y0 := Ec Lg R m U N lab r c ζ - ζ with hy0
  have hst := Ec_stat Lg R m U N lab r c (hcoer c) ζ
  rw [hζ] at hst
  have hE : Ec Lg R m U N lab r c ζ = ζ + y0 := by rw [hy0]; abel
  have hzero := hst.2 y0 hst.1
  rw [← hy0] at hzero
  have h1 : Ext.Hb Lg R m U y0 y0 = - Ext.Hb Lg R m U ζ y0 := by
    rw [Ext.Hb_add_left Lg R m U] at hzero
    linarith
  have hcs := Hb_cs Lg R m U hP ζ y0
  have h2 : Ext.Hb Lg R m U y0 y0 ≤ Ext.Hb Lg R m U ζ ζ := by
    have hp := hP y0
    by_cases h0 : Ext.Hb Lg R m U y0 y0 = 0
    · rw [h0]; exact hP ζ
    · have hpos : 0 < Ext.Hb Lg R m U y0 y0 := lt_of_le_of_ne hp (Ne.symm h0)
      have : (Ext.Hb Lg R m U ζ y0) ^ 2 = (Ext.Hb Lg R m U y0 y0) ^ 2 := by rw [h1]; ring
      rw [this] at hcs
      have h5 : Ext.Hb Lg R m U y0 y0 * Ext.Hb Lg R m U y0 y0 ≤
          Ext.Hb Lg R m U ζ ζ * Ext.Hb Lg R m U y0 y0 := by nlinarith [hcs]
      exact le_of_mul_le_mul_right h5 hpos
  have h3 : ∑ l, ‖y0 l‖ ^ 2 ≤ Cz * (Cup * ∑ l, ‖ζ l‖ ^ 2) := by
    have hn : ∀ l, ¬ isFree N l → y0 l = 0 := fun l hl => hst.1.1 l hl
    refine (hlow y0 hn).trans ?_
    exact mul_le_mul_of_nonneg_left (h2.trans (hUp ζ)) hCz
  have hpt : ∀ l, ‖Ec Lg R m U N lab r c ζ l‖ ^ 2 ≤ 2 * ‖ζ l‖ ^ 2 + 2 * ‖y0 l‖ ^ 2 := by
    intro l
    rw [hE]; simp only [Pi.add_apply]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (ζ l) (y0 l)) 2
    nlinarith [h, sq_nonneg (‖ζ l‖ - ‖y0 l‖)]
  calc ∑ l, ‖Ec Lg R m U N lab r c ζ l‖ ^ 2 ≤ ∑ l, (2 * ‖ζ l‖ ^ 2 + 2 * ‖y0 l‖ ^ 2) :=
        Finset.sum_le_sum fun l _ => hpt l
    _ = 2 * ∑ l, ‖ζ l‖ ^ 2 + 2 * ∑ l, ‖y0 l‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith [h3]

end Blk
end Lat3
end UVLean
