/- C5, steps 1 and 2 combined: from `|L_u(x♭)| ≤ p/4` (B3) and `|L⁰_u(y)| ≤ p/4` to `x♭ + y ∈ 𝒢(V)`. No `sorry`. -/
import LongTable.S11x13
import LongTable.S11x12
import LongTable.S10j3

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk
open Cube7

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)
variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

/-- the good set as a subset of fields on all links -/
def GsetL (N : ℕ) (V : Conf n G) (p g : ℝ) : Set (Link n' → Lg.𝔤) :=
  {x | (fun e : Xfree n' N => x e.1) ∈ Gset (n' := n') Lg N V p g}

open Classical in
theorem ext0_restr (N : ℕ) (x : Link n' → Lg.𝔤) (hx : ∀ l, ¬ isFree N l → x l = 0) :
    ext0 Lg N (fun e : Xfree n' N => x e.1) = x := by
  funext l
  unfold ext0
  by_cases hl : isFree N l
  · rw [dif_pos hl]
  · rw [dif_neg hl, hx l hl]

/-- **Steps 1 + 2.** -/
theorem C5_good (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (V : Conf n G) (g : ℝ) (hg : 0 < g) (p P t : ℝ)
    (hp : 0 ≤ p) (hP0 : 0 ≤ P) (ht : 0 ≤ t)
    (hvd : ∀ z I, Lg.dist1 (hol (Ucfg N (1 : Link n' → G) V) z I) < 1 / 4)
    (hphi : ∀ z I, ‖Ext.phiC Lg g (Ucfg N (1 : Link n' → G) V) z I‖ ≤ P)
    (hk : ∀ q : Site n, ∃ k : Site n' → G, ∀ z I, PlaqIn (N : ℤ) z I →
      Lg.dist1 (gact k (Ucfg N (1 : Link n' → G) V) (embSite N n' q + dsp n' z, (planeDirs I).1)) ≤ t ∧
      Lg.dist1 (gact k (Ucfg N (1 : Link n' → G) V) (embSite N n' q + dsp n' z, (planeDirs I).2)) ≤ t)
    (hsmall : 2 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * E.C * t ≤ 1 / 2)
    (hxN : 2 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * (p / 2 + P) ≤ (N : ℝ) ^ 4)
    (hS : g * (4 * (N : ℝ) ^ 4 + P) ≤ 1 / 100) (hcurv : E.C * g * (4 * (N : ℝ) ^ 4 + P) ^ 2 ≤ p / 2)
    (xf y : Link n' → Lg.𝔤) (hxf : ∀ l, ¬ isFree N l → xf l = 0) (hy : ∀ l, ¬ isFree N l → y l = 0)
    (Hpt : ∀ z I, ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) V) xf z I‖ ≤ p / 4)
    (Hy : ∀ z I, ‖Ext.L0 Lg (Ucfg N (1 : Link n' → G) V) y z I‖ ≤ p / 4) :
    xf + y ∈ GsetL (n' := n') Lg N V p g := by
  set U := Ucfg N (1 : Link n' → G) V with hU
  set x := xf + y with hx
  have hx0 : ∀ l, ¬ isFree N l → x l = 0 := fun l hl => by
    simp [hx, hxf l hl, hy l hl]
  have hLc : ∀ z I, ‖Ext.Lc Lg g U x z I‖ ≤ p / 2 := fun z I => by
    have e : Ext.Lc Lg g U x z I = Ext.Lc Lg g U xf z I + Ext.L0 Lg U y z I := by
      unfold Ext.Lc; rw [hx, Ext.L0_add]; simp only [Pi.add_apply]; abel
    rw [e]
    calc ‖Ext.Lc Lg g U xf z I + Ext.L0 Lg U y z I‖ ≤ ‖Ext.Lc Lg g U xf z I‖ + ‖Ext.L0 Lg U y z I‖ := norm_add_le _ _
      _ ≤ p / 4 + p / 4 := add_le_add (Hpt z I) (Hy z I)
      _ = p / 2 := by ring
  have hL0 : ∀ z I, ‖Ext.L0 Lg U x z I‖ ≤ p / 2 + P := fun z I => by
    have e : Ext.L0 Lg U x z I = Ext.Lc Lg g U x z I - Ext.phiC Lg g U z I := by
      unfold Ext.Lc; abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (hLc z I) (hphi z I))
  have hxb : ∀ l, ‖x l‖ ≤ 2 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * (p / 2 + P) := fun l =>
    free_bound_all Lg E E3 hρ N hN h hn U x hx0 t ht hk (p / 2 + P) (by linarith)
      (fun q z I _ => hL0 _ I) hsmall l
  have hxN' : ∀ l, ‖x l‖ ≤ (N : ℝ) ^ 4 := fun l => (hxb l).trans hxN
  have hN4 : 0 ≤ (N : ℝ) ^ 4 := by positivity
  refine ⟨fun e => hxN' e.1, ?_⟩
  rw [ext0_restr Lg N x hx0]
  exact Uxv_Dgood Lg E E3 hρ g hg U x ((N : ℝ) ^ 4) P p hN4 hP0 hvd hphi hxN' hLc hS hcurv

end Blk
end Lat3
end UVLean
