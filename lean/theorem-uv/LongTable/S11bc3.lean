/- Reply 28 (B3 lift), step 12: `ℓ¹` bounds. `Hb_le_nx` (|Hb a b| ≤ 432 M |Bx| nx1 a nx1 b),
`nx1_sq_le` (Cauchy–Schwarz on a finite support) and `x1_l1` (the flat solution `x¹` is bounded by its source).
No `sorry`. -/
import LongTable.S11bb9
import LongTable.S11bc2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem Hb_le_nx (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (M : ℝ) (hm : ∀ I J d, |m I J d| ≤ M)
    (U : Conf n' G) (a b : Link n' → Lg.𝔤) :
    |Ext.Hb Lg R m U a b| ≤ 432 * M * (Cube7.Bx R).card * Ext.nx1 Lg a * Ext.nx1 Lg b := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0 0 0)
  have hB : (0 : ℝ) ≤ (Cube7.Bx R).card := Nat.cast_nonneg _
  have na := Ext.nx1_nonneg Lg a
  have nb := Ext.nx1_nonneg Lg b
  have sa : Ext.S1 Lg (Ext.L0 Lg U a) ≤ 12 * Ext.nx1 Lg a := Ext.S1_L0_le Lg U a
  have sb : Ext.S1 Lg (Ext.L0 Lg U b) ≤ 12 * Ext.nx1 Lg b := Ext.S1_L0_le Lg U b
  have s0a : 0 ≤ Ext.S1 Lg (Ext.L0 Lg U a) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have s0b : 0 ≤ Ext.S1 Lg (Ext.L0 Lg U b) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have q1 := qb_abs_le Lg R m M hm (Ext.T0 Lg U) (Ext.L0 Lg U a) (Ext.L0 Lg U b)
  have q2 := qb_abs_le Lg R m M hm (Ext.T0 Lg U) (Ext.L0 Lg U b) (Ext.L0 Lg U a)
  have h3B : (0 : ℝ) ≤ 3 * (Cube7.Bx R).card := mul_nonneg (by norm_num) hB
  have e1 : ∑ z : Site n', ∑ I : Fin 3, ‖Ext.L0 Lg U a z I‖ = Ext.S1 Lg (Ext.L0 Lg U a) := rfl
  have e2 : ∑ z : Site n', ∑ I : Fin 3, ‖Ext.L0 Lg U b z I‖ = Ext.S1 Lg (Ext.L0 Lg U b) := rfl
  rw [e1] at q1
  rw [e2] at q2
  have p : Ext.S1 Lg (Ext.L0 Lg U a) * Ext.S1 Lg (Ext.L0 Lg U b) ≤ (12 * Ext.nx1 Lg a) * (12 * Ext.nx1 Lg b) :=
    mul_le_mul sa sb s0b (by positivity)
  have hH : Ext.Hb Lg R m U a b = (Ext.qb Lg R m (Ext.T0 Lg U) (Ext.L0 Lg U a) (Ext.L0 Lg U b) +
      Ext.qb Lg R m (Ext.T0 Lg U) (Ext.L0 Lg U b) (Ext.L0 Lg U a)) / 2 := rfl
  rw [hH, abs_le] at *
  have b1 : M * (3 * (Cube7.Bx R).card * Ext.S1 Lg (Ext.L0 Lg U a) * Ext.S1 Lg (Ext.L0 Lg U b)) ≤
      M * (3 * (Cube7.Bx R).card * ((12 * Ext.nx1 Lg a) * (12 * Ext.nx1 Lg b))) := by
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left p h3B
  have b2 : M * (3 * (Cube7.Bx R).card * Ext.S1 Lg (Ext.L0 Lg U b) * Ext.S1 Lg (Ext.L0 Lg U a)) ≤
      M * (3 * (Cube7.Bx R).card * ((12 * Ext.nx1 Lg a) * (12 * Ext.nx1 Lg b))) := by
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [mul_assoc, mul_comm (Ext.S1 Lg (Ext.L0 Lg U b))]
    exact mul_le_mul_of_nonneg_left p h3B
  obtain ⟨q1l, q1r⟩ := q1
  obtain ⟨q2l, q2r⟩ := q2
  constructor <;> nlinarith [b1, b2]

theorem nx1_sq_le (Sup : Finset (Link n')) (w : Link n' → Lg.𝔤) (hw : ∀ l, l ∉ Sup → w l = 0) :
    (Ext.nx1 Lg w) ^ 2 ≤ Sup.card * ∑ l, ‖w l‖ ^ 2 := by
  have h1 : Ext.nx1 Lg w = ∑ l ∈ Sup, ‖w l‖ := by
    unfold Ext.nx1
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro l _ hl
    rw [hw l hl, norm_zero]
  rw [h1]
  calc (∑ l ∈ Sup, ‖w l‖) ^ 2 ≤ Sup.card * ∑ l ∈ Sup, ‖w l‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ Sup.card * ∑ l, ‖w l‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

/-- the flat solution is bounded by its source: `nx1 x¹ ≤ Cz · 432 M |Bx| · |Sup| · nx1 A`. -/
theorem x1_l1 (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (M : ℝ) (hm : ∀ I J d, |m I J d| ≤ M)
    (N : ℕ) (S : Finset (Cube.CS n' N)) (Sup : Finset (Link n'))
    (hsup : ∀ y, XSL Lg N S y → ∀ l, l ∉ Sup → y l = 0)
    (A x1 : Link n' → Lg.𝔤) (hx1 : Estat Lg R m (1 : Conf n' G) N S A x1)
    (Cz : ℝ) (hCz : 0 < Cz)
    (hCoer : ∀ w : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → w l = 0) →
      ∑ l, ‖w l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m (1 : Conf n' G) w w) :
    Ext.nx1 Lg x1 ≤ Cz * (432 * M * (Cube7.Bx R).card * Ext.nx1 Lg A) * Sup.card := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0 0 0)
  have hB : (0 : ℝ) ≤ (Cube7.Bx R).card := Nat.cast_nonneg _
  set B : ℝ := 432 * M * (Cube7.Bx R).card * Ext.nx1 Lg A with hBd
  have nA := Ext.nx1_nonneg Lg A
  have B0 : 0 ≤ B := by rw [hBd]; have := Ext.nx1_nonneg Lg A; positivity
  have n1 := Ext.nx1_nonneg Lg x1
  have hx1m : XSL Lg N S x1 := hx1.1
  have st := hx1.2 x1 hx1m
  rw [Ext.Hb_add_left] at st
  have hHb : Ext.Hb Lg R m (1 : Conf n' G) x1 x1 = - Ext.Hb Lg R m (1 : Conf n' G) A x1 := by linarith
  have hb := Hb_le_nx Lg R m M hm (1 : Conf n' G) A x1
  have hbA : -Ext.Hb Lg R m (1 : Conf n' G) A x1 ≤ B * Ext.nx1 Lg x1 := by
    have := (abs_le.1 hb).1
    rw [hBd]; nlinarith
  have co := hCoer x1 hx1m.1
  have l2 : ∑ l, ‖x1 l‖ ^ 2 ≤ Cz * (B * Ext.nx1 Lg x1) := by
    refine co.trans ?_
    rw [hHb]
    exact mul_le_mul_of_nonneg_left hbA hCz.le
  have cs := nx1_sq_le Lg Sup x1 (hsup x1 hx1m)
  have hS0 : (0 : ℝ) ≤ Sup.card := Nat.cast_nonneg _
  -- (nx1)² ≤ |Sup| Cz B nx1
  have key : (Ext.nx1 Lg x1) ^ 2 ≤ Sup.card * (Cz * (B * Ext.nx1 Lg x1)) :=
    cs.trans (mul_le_mul_of_nonneg_left l2 hS0)
  by_cases h0 : Ext.nx1 Lg x1 = 0
  · rw [h0]; positivity
  · have hpos : 0 < Ext.nx1 Lg x1 := lt_of_le_of_ne n1 (Ne.symm h0)
    have : Ext.nx1 Lg x1 * Ext.nx1 Lg x1 ≤ (Sup.card * (Cz * B)) * Ext.nx1 Lg x1 := by nlinarith
    have := le_of_mul_le_mul_right this hpos
    nlinarith

end Blk
end Lat3
end UVLean
