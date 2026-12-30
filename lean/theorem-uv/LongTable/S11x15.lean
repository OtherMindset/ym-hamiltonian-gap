/- **C5.** For `V` with the gauge/smallness data below, the integral over the complement of `𝒢(V)` is at most `θ` times the
whole integral. All hypotheses are visible. No `sorry`. -/
import LongTable.S11x11
import LongTable.S11x14

open scoped Classical
open MeasureTheory Module

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 UVLean.Lat3.Cov

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n n' : Tor} [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (V : Conf n G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y →
  y ≠ 0 → 0 < Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) y y)
include hcoer

set_option maxHeartbeats 1600000 in
theorem C5_complete (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ)
    (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (h4 : ∀ i, 4 ≤ n' i / N) (h2 : ∀ i, 2 ≤ n' i / N)
    (hlab : Function.Injective lab) (hRN4 : 4 * R + 4 ≤ N)
    (E2 : LieEst2 Lg) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf) (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) (g : ℝ) (hg : 0 < g)
    (xf : Link n' → Lg.𝔤) (hxf : ∀ l, ¬ isFree N l → xf l = 0)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) x x)
    {δ0 : ℝ} (hδ00 : 0 ≤ δ0) (hδ0h : δ0 ≤ 1 / 2)
    (hC3 : ∀ ζ : Fr N n' → Lg.𝔤,
      |Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) (extZ Lg N (Bmap Lg R m (Ucfg N (1 : Link n' → G) V) N lab r hcoer ζ))
          (extZ Lg N (Bmap Lg R m (Ucfg N (1 : Link n' → G) V) N lab r hcoer ζ)) -
        sForm Lg R m (Ucfg N (1 : Link n' → G) V) N lab r ζ| ≤
        δ0 * sForm Lg R m (Ucfg N (1 : Link n' → G) V) N lab r ζ)
    (J : (Fr N n' → Lg.𝔤) →ₗ[ℝ] ℝ) {j2 : ℝ} (hj2 : 0 ≤ j2)
    (hJ : ∀ y : Fr N n' → Lg.𝔤, (J y) ^ 2 ≤ j2 * ∑ l, ‖extZ Lg N y l‖ ^ 2)
    {Φ0 Λ T : ℝ} (hT : 0 ≤ T) {b1 : ℝ} (hb1 : 0 ≤ b1)
    (hrtb : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'),
      |Ext.rtz Lg N jf m ω g (Ucfg N (1 : Link n' → G) V) (xf + extZ Lg N y) z| ≤ b1)
    (hΛ : (Fintype.card (Site n') : ℝ) * b1 ≤ Λ)
    (hδ : Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2 ≤ 1 / 8)
    (hη : (Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * (Λ + Real.log 2) + 1 - T / 8) ≤ 1 / 2)
    {ebar : ℝ}
    (hebar : (Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2) * (1 + T) +
        2 * ((Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * (Λ + Real.log 2) + 1 - T / 8)) ≤ ebar)
    {κ : ℝ} (hκ : 0 < κ)
    (hA6 : ∀ x : Link n' → Lg.𝔤, 3 / (4 * κ) * Cov.sq (Ext.L0 Lg (Ucfg N (1 : Link n' → G) V) x) ≤
      Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) x x)
    {p s P t : ℝ} (hp : 0 ≤ p) (hP0 : 0 ≤ P) (ht : 0 ≤ t) (hs0 : 0 ≤ s)
    (hs : (finrank ℝ Lg.𝔤 : ℝ) * s ^ 2 ≤ (p / 4) ^ 2)
    -- smallness of the coarse field and the per-cell gauge (as in `C4_asm`)
    (hvd : ∀ z I, Lg.dist1 (hol (Ucfg N (1 : Link n' → G) V) z I) < 1 / 4)
    (hphi : ∀ z I, ‖Ext.phiC Lg g (Ucfg N (1 : Link n' → G) V) z I‖ ≤ P)
    (hk : ∀ q : Site n, ∃ k : Site n' → G, ∀ z I, PlaqIn (N : ℤ) z I →
      Lg.dist1 (gact k (Ucfg N (1 : Link n' → G) V) (embSite N n' q + dsp n' z, (planeDirs I).1)) ≤ t ∧
      Lg.dist1 (gact k (Ucfg N (1 : Link n' → G) V) (embSite N n' q + dsp n' z, (planeDirs I).2)) ≤ t)
    (hsmall : 2 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * E.C * t ≤ 1 / 2)
    (hxN : 2 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * (p / 2 + P) ≤ (N : ℝ) ^ 4)
    (hS : g * (4 * (N : ℝ) ^ 4 + P) ≤ 1 / 100) (hcurv : E.C * g * (4 * (N : ℝ) ^ 4 + P) ^ 2 ≤ p / 2)
    -- step 1: from `B3_complete`
    (Hpt : ∀ z I, ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) V) xf z I‖ ≤ p / 4) :
    ∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) (extZ Lg N y) (extZ Lg N y))) *
        ((if xf + extZ Lg N y ∈ GsetL (n' := n') Lg N V p g then (0 : ℝ) else 1) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g (Ucfg N (1 : Link n' → G) V) (xf + extZ Lg N y) z))) ≤
      (Real.exp (2 * ebar) - 1 +
        ((Fintype.card (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) : ℝ) *
          Real.exp (2 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) * ((N : ℝ) ^ 3 * b1))) *
          (2 * Real.exp (-(s ^ 2) / (4 * κ)))) * Real.exp (2 * ebar)) *
      ∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) (extZ Lg N y) (extZ Lg N y))) *
        Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g (Ucfg N (1 : Link n' → G) V) (xf + extZ Lg N y) z)) := by
  refine C5_final Lg R m (Ucfg N (1 : Link n' → G) V) N lab r hcoer hN hd h4 h2 hlab hRN4 E2 jf hjf ω hω g xf hxf hCz hP hCoer
    hδ00 hδ0h hC3 J hj2 hJ hT hb1 hrtb hΛ hδ hη hebar hκ hA6 hp hs0 hs (GsetL (n' := n') Lg N V p g) ?_
  intro y hy
  refine C5_good Lg E E3 hρ N hN h hn V g hg p P t hp hP0 ht hvd hphi hk hsmall hxN hS hcurv xf (extZ Lg N y) hxf
    (fun l hl => extZ_nonfree Lg N y l hl) Hpt hy

end Blk
end Lat3
end UVLean
