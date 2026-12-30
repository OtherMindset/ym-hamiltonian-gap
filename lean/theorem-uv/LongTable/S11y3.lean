/- Reply 27, item 2: relative closeness of `Hb U` to `Hb 1` on fields supported on a finite set of links,
from `Hb_close_loc` and coercivity of `Hb 1`.  No `sorry`. -/
import LongTable.S11y2
import LongTable.S10e4

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

/-- `|Hb U x x − Hb 1 x x| ≤ δ Hb 1 x x` for `x` supported on `Sup` (and on free links), with
`δ = 432 M |Bx R| C (t+3Rt) |Sup| Cz`. -/
theorem Hb_rel_close (E : LieEst Lg) (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (M : ℝ)
    (hm : ∀ I J d, |m I J d| ≤ M) (U : Conf n' G) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (Sup : Finset (Link n'))
    (hgood : ∀ l ∈ Sup, ∀ e ∈ Bx (R + 1), ∀ ν, Lg.dist1 (U (l.1 + dsp n' e, ν)) ≤ t)
    {Cz : ℝ} (hCz : 0 < Cz)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m 1 x x)
    {δ : ℝ} (hδ : 432 * M * (Bx R).card * E.C * (t + 3 * R * t) * (Sup.card : ℝ) * Cz ≤ δ)
    (hK : 0 ≤ 432 * M * (Bx R).card * E.C * (t + 3 * R * t))
    (x : Link n' → Lg.𝔤) (hx0 : ∀ l, ¬ isFree N l → x l = 0) (hxs : ∀ l, l ∉ Sup → x l = 0) :
    |Ext.Hb Lg R m U x x - Ext.Hb Lg R m 1 x x| ≤ δ * Ext.Hb Lg R m 1 x x := by
  set K := 432 * M * (Bx R).card * E.C * (t + 3 * R * t) with hKd
  have hg : ∀ l : Link n', (x l ≠ 0 ∨ x l ≠ 0) → ∀ e ∈ Bx (R + 1), ∀ ν,
      Lg.dist1 (U (l.1 + dsp n' e, ν)) ≤ t := by
    intro l hl e he ν
    refine hgood l ?_ e he ν
    by_contra hn
    rcases hl with h | h <;> exact h (hxs l hn)
  have h1 := Ext.Hb_close_loc Lg E R m M hm U x x t ht hg
  have hn1 : Ext.nx1 Lg x = ∑ l ∈ Sup, ‖x l‖ := by
    unfold Ext.nx1
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => ?_)
    simp [hxs l hl]
  have hcs : (Ext.nx1 Lg x) ^ 2 ≤ (Sup.card : ℝ) * ∑ l, ‖x l‖ ^ 2 := by
    rw [hn1]
    calc (∑ l ∈ Sup, ‖x l‖) ^ 2 ≤ (Sup.card : ℝ) * ∑ l ∈ Sup, ‖x l‖ ^ 2 := by
          have := sq_sum_le_card_mul_sum_sq (s := Sup) (f := fun l => ‖x l‖)
          simpa using this
      _ ≤ (Sup.card : ℝ) * ∑ l, ‖x l‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have hc := hCoer x hx0
  have hHb0 : 0 ≤ Ext.Hb Lg R m 1 x x := by
    have : 0 ≤ ∑ l, ‖x l‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  have hn0 := Ext.nx1_nonneg Lg x
  calc |Ext.Hb Lg R m U x x - Ext.Hb Lg R m 1 x x| ≤ K * Ext.nx1 Lg x * Ext.nx1 Lg x := h1
    _ = K * (Ext.nx1 Lg x) ^ 2 := by ring
    _ ≤ K * ((Sup.card : ℝ) * ∑ l, ‖x l‖ ^ 2) := mul_le_mul_of_nonneg_left hcs hK
    _ ≤ K * ((Sup.card : ℝ) * (Cz * Ext.Hb Lg R m 1 x x)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) hK
    _ = (K * (Sup.card : ℝ) * Cz) * Ext.Hb Lg R m 1 x x := by ring
    _ ≤ δ * Ext.Hb Lg R m 1 x x := mul_le_mul_of_nonneg_right hδ hHb0

end Blk
end Lat3
end UVLean
