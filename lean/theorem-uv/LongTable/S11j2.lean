/- Reply 24, job B2 (part 2): coercivity of `H_V` on `𝓧_S`, from A6 (both halves). No `sorry`. -/
import LongTable.S11j1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)]

theorem Hb_coer (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (hn2 : ∀ i, 2 ≤ n i) (V : Conf n G) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : ∀ z I, Lg.dist1 (hol V z I) ≤ s)
    (hsmall : 144 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (E.C * (2 * s)) ^ 2 ≤ 1)
    (κ : ℝ) (hκ : 0 < κ) (R W : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (hm : KernelOK κ R m) (hW1 : 1 ≤ W)
    (hW : 24 * κ ^ 2 * R * Cov.cR R ≤ W) (hnW : ∀ i, W + R + 1 ≤ n' i) (s' : ℝ) (hs0' : 0 ≤ s')
    (hs' : 6 * R * W * E.C * s' ≤ (8 * κ ^ 2 * Cov.cR R)⁻¹)
    (hpl : ∀ z I, Lg.dist1 (hol (Ucfg N (1 : Link n' → G) V) z I) ≤ s')
    (x : Link n' → Lg.𝔤) (hx : ∀ l, ¬ isFree N l → x l = 0) (hne : x ≠ 0) :
    0 < Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) x x := by
  have hA := A6_lower Lg E E3 hρ N hN h hn hn2 V s hs0 hs x hx hsmall
  have hP := (Ext.A6_pos Lg R m (Ucfg N (1 : Link n' → G) V) E κ W hm hW1 hW hnW s' hs0' hs' hpl
    (Ext.L0 Lg (Ucfg N (1 : Link n' → G) V) x)).1
  have hsum : 0 < ∑ l : Link n', ‖x l‖ ^ 2 := by
    obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun l => ‖x l‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ l))
  have hc : 0 < 36 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 := by
    have : 0 < Lg.ρ := lt_of_lt_of_le one_pos hρ
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hsq : 0 < Cov.sq (Ext.L0 Lg (Ucfg N (1 : Link n' → G) V) x) := by
    by_contra hc'; push Not at hc'
    have := mul_nonpos_of_nonneg_of_nonpos hc.le hc'
    linarith
  have : Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) x x =
      Ext.qb Lg R m (Ext.T0 Lg (Ucfg N (1 : Link n' → G) V)) (Ext.L0 Lg (Ucfg N (1 : Link n' → G) V) x)
        (Ext.L0 Lg (Ucfg N (1 : Link n' → G) V) x) := by
    unfold Ext.Hb; ring
  rw [this]
  exact lt_of_lt_of_le (by positivity) hP

end Blk
end Lat3
end UVLean
