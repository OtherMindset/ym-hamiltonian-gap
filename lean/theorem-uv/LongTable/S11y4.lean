/- Reply 27, item 2: `|log Z_c(U) − log Z_c(1)| ≤ (d_c/2)|log(1−δ)|` with the concrete `δ` of `Hb_rel_close`;
with `Zg_gauge`, the same for the gauge transform of `U`.  No `sorry`. -/
import LongTable.S11y3

open scoped Classical
open MeasureTheory Module

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

/-- the links touching `{c} ∪ S_c` -/
noncomputable def SupC (c : Cube.CS n' N) : Finset (Link n') :=
  Finset.univ.filter fun l => isFree N l ∧ ∃ c' ∈ insert c (Sc N lab r c), linkInClosedCell N c' l

theorem hcmp_of_good (E : LieEst Lg) (M : ℝ) (hm : ∀ I J d, |m I J d| ≤ M) (t : ℝ) (ht : 0 ≤ t)
    (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (c : Cube.CS n' N)
    (hgood : ∀ l ∈ SupC N lab r c, ∀ e ∈ Bx (R + 1), ∀ ν, Lg.dist1 (U (l.1 + dsp n' e, ν)) ≤ t)
    {Cz : ℝ} (hCz : 0 < Cz)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m 1 x x)
    {δ : ℝ} (hδ : 432 * M * (Bx R).card * E.C * (t + 3 * R * t) * ((SupC N lab r c).card : ℝ) * Cz ≤ δ)
    (hK : 0 ≤ 432 * M * (Bx R).card * E.C * (t + 3 * R * t)) (hδ1 : δ < 1) (ζ y : Link n' → Lg.𝔤)
    (hy : XSL Lg N (Sc N lab r c) y) :
    (1 - δ) * Ext.Hb Lg R m 1 (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y) ≤
        Ext.Hb Lg R m U (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y) ∧
      Ext.Hb Lg R m U (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y) ≤
        (1 - δ)⁻¹ * Ext.Hb Lg R m 1 (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y) := by
  set x := ownVec Lg N lab c ζ + y with hx
  have hx0 : ∀ l, ¬ isFree N l → x l = 0 := by
    intro l hl
    have h1 : ownVec Lg N lab c ζ l = 0 := by
      unfold ownVec; rw [if_neg]; exact fun h => hl h.1
    simp [hx, h1, hy.1 l hl]
  have hxs : ∀ l, l ∉ SupC N lab r c → x l = 0 := by
    intro l hl
    have hf : ¬ isFree N l ∨ ∀ c' ∈ insert c (Sc N lab r c), ¬ linkInClosedCell N c' l := by
      by_contra hcon
      push Not at hcon
      exact hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon.1, hcon.2⟩)
    by_cases hfr : isFree N l
    · have hnc : ∀ c' ∈ insert c (Sc N lab r c), ¬ linkInClosedCell N c' l := hf.resolve_left (not_not.2 hfr)
      have h1 : ownVec Lg N lab c ζ l = 0 := by
        unfold ownVec; rw [if_neg]; exact fun h => hnc c (Finset.mem_insert_self _ _) h.2.1
      have h2 : y l = 0 := by
        obtain ⟨c', hc'⟩ := cell_exists N hN hd l
        refine hy.2 c' (fun hmem => hnc c' (Finset.mem_insert_of_mem hmem) hc') l hc'
      simp [hx, h1, h2]
    · exact hx0 l hfr
  have key := Hb_rel_close Lg E R m M hm U t ht N (SupC N lab r c) hgood hCz hCoer hδ hK x hx0 hxs
  have hH0 : 0 ≤ Ext.Hb Lg R m 1 x x := by
    have := hCoer x hx0
    have h0 : 0 ≤ ∑ l, ‖x l‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  have hδ0 : 0 ≤ δ := by
    have : 0 ≤ 432 * M * (Bx R).card * E.C * (t + 3 * R * t) * ((SupC N lab r c).card : ℝ) * Cz :=
      mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) hCz.le
    linarith
  rw [abs_le] at key
  constructor
  · nlinarith [key.1, key.2]
  · have hpos : 0 < 1 - δ := by linarith
    rw [← div_eq_inv_mul, le_div_iff₀ hpos]
    nlinarith [key.2, mul_nonneg hH0 (mul_nonneg hδ0 hδ0)]

end Blk
end Lat3
end UVLean
