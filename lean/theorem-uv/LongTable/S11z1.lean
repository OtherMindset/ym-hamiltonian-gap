/- Reply 27: assembled C4.  `hP`, `hCoer` and `hC3` of `C4_lat` are derived from `Hb_bounds`, `Hb_coer_quant`, `C3_full`;
`hcoer` is a hypothesis only because `Bmap` needs it as an argument (a proof of a Prop, so no real hypothesis; derived in the proof body
for `hlow`).  No `sorry`. -/
import LongTable.S11t2
import LongTable.S11u9

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

set_option maxHeartbeats 1600000 in
theorem C4_asm (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n n' : Tor) (N : ℕ) [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)]
    [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, n' i = N * n i) → (∀ i, 4 ≤ n i) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → R + 2 ≤ N →
    (∀ i, R + 2 ≤ n' i / 2) →
    ∀ (κ : ℝ), 0 < κ → ∀ (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    ∀ (M : ℝ), 0 ≤ M → (∀ I J d, |m I J d| ≤ M) →
    -- coarse configuration, its smallness for the coercivity (A6 and A6_lower)
    ∀ (Vc : Conf n G) (s : ℝ), 0 ≤ s → (∀ z I, Lg.dist1 (hol Vc z I) ≤ s) →
    144 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (E.C * (2 * s)) ^ 2 ≤ 1 →
    ∀ (s' : ℝ), 0 ≤ s' → 6 * R * Wa * E.C * s' ≤ (8 * κ ^ 2 * Cov.cR R)⁻¹ →
    (∀ z I, Lg.dist1 (hol (Ucfg N (1 : Link n' → G) Vc) z I) ≤ s') →
    -- one gauge per cell, chosen after the cell
    ∀ (hh : Cube.CS n' N → Site n' → G) (t : ℝ), 0 ≤ t →
    ∀ (lab : Cube.CS n' N → ℝ), Function.Injective lab → ∀ (r : ℕ), 4 ≤ r →
    (∀ i, 2 * ((r + 1) * N) ≤ n' i) →
    (∀ c : Cube.CS n' N, ∀ l : Link n', isFree N l → (∀ c', c' ∉ Sc N lab r c → ¬ linkInClosedCell N c' l) →
      ∀ e' ∈ Bx (R + 1), ∀ ν, Lg.dist1 (gact (hh c) (Ucfg N (1 : Link n' → G) Vc) (l.1 + dsp n' e', ν)) ≤ t) →
    8 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
      (432 * M * (Bx R).card * E.C * (t + 3 * R * t)) ^ 2 * (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3) ^ 2 ≤ 1 / 2 →
    ∀ W : ℝ, 0 < W → C0 * κ ^ 2 * Real.log (2 * N) ≤ W →
    ∀ (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 →
        0 < Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) y y),
    ∀ (Cz δ0 : ℝ), Cz = 36 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3) →
    δ0 = (
      ((2 * Real.sqrt (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) * Real.exp (-((r : ℝ) - 3) / W) * (48 * (κ + 1 / (4 * κ)))) *
        Real.sqrt (3 * (2 * ((r + 2) * N) + 1) ^ 3) * (48 * (κ + 1 / (4 * κ))) *
        Real.sqrt (2 * (1 + (36 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3)) *
          (48 * (κ + 1 / (4 * κ)))))) *
        (2 * (2 * (r : ℝ) + 4) + 1) ^ 3 *
        (36 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3))
    ) →
    ∀ (J : (Fr N n' → Lg.𝔤) →ₗ[ℝ] ℝ) {j2 : ℝ}, 0 ≤ j2 →
    (∀ y : Fr N n' → Lg.𝔤, (J y) ^ 2 ≤ j2 * ∑ l, ‖extZ Lg N y l‖ ^ 2) →
    ∀ {F : (Fr N n' → Lg.𝔤) → ℝ}, Measurable F → ∀ {Φ0 Λ T : ℝ}, 0 ≤ Λ → 0 ≤ T →
    (∀ x, Real.exp (-Λ) ≤ F x ∧ F x ≤ Real.exp Λ) →
    Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2 ≤ 1 / 8 →
    (Real.sqrt 2) ^ Module.finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * Λ + 1 - T / 8) ≤ 1 / 2 →
    ∃ ε : ℝ, |ε| ≤ (Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2) * (1 + T) +
        2 * ((Real.sqrt 2) ^ Module.finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * Λ + 1 - T / 8)) ∧
      ∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) (extZ Lg N y) (extZ Lg N y))) * F y =
        Real.exp (-Φ0) * Gauss.Zg MeasureTheory.volume (sForm Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r) *
          Gauss.Eav MeasureTheory.volume (sForm Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r)
            (fun ζ => F (Bmap Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r hcoer ζ)) * Real.exp ε := by
  obtain ⟨C0, hC0, H⟩ := C3_full Lg E E3 hρ
  refine ⟨C0, hC0, ?_⟩
  intro n n' N _ _ _ hN2 h hn4 R hR hRN hRN2 hn2 κ hκ m hm Wa hWa1 hWa hn' M hM0 hmM Vc s hs0 hs hsmall0
    s' hs0' hs' hpl hh t ht lab hlab r hr hbig hgood hsmall W hWpos hW hcoer Cz δ0 hCzd hδ0d J j2 hj2 hJ F hFm
    Φ0 Λ T hΛ hT hF hδ hη
  have hN : 0 < N := by omega
  have hn : ∀ i, 0 < n i := fun i => by have := hn4 i; omega
  have hn2' : ∀ i, 2 ≤ n i := fun i => by have := hn4 i; omega
  have hd : ∀ i, N ∣ n' i := fun i => ⟨n i, h i⟩
  have hbd := Hb_bounds Lg E N Vc κ hκ R Wa m hm hWa1 hWa hn' s' hs0' hs' hpl
  have hlow : ∀ y : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → y l = 0) →
      ∑ l, ‖y l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) y y := fun y hy => by
    rw [hCzd]
    exact Hb_coer_quant Lg E E3 hρ N hN h hn hn2' Vc s hs0 hs hsmall0 κ hκ R Wa m hm hWa1 hWa hn' s' hs0' hs' hpl y hy
  have hρ0 : 0 < Lg.ρ := lt_of_lt_of_le one_pos hρ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hCz0 : 0 < Cz := by rw [hCzd]; positivity
  have hδ00 : 0 ≤ δ0 := by rw [hδ0d]; positivity
  have hC3 := H n n' N hN2 h hn4 R hR hRN hRN2 hn2 κ hκ m hm Wa hWa1 hWa hn' M hM0 hmM Vc s hs0 hs hsmall0
    s' hs0' hs' hpl hh t ht lab hlab r hr hbig hgood hsmall W hWpos hW hcoer
  have hC3' : ∀ ζ : Fr N n' → Lg.𝔤,
      |Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) (extZ Lg N (Bmap Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r hcoer ζ)) (extZ Lg N (Bmap Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r hcoer ζ)) -
        sForm Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r ζ| ≤ δ0 * sForm Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r ζ := by
    intro ζ
    have := hC3 ζ
    rw [hδ0d]
    exact this
  exact C4_lat Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r hcoer hN hd hlab hCz0 (fun y => (hbd y).1) hlow hδ00 hC3' J hj2 hJ hFm hΛ hT hF hδ hη

end Blk
end Lat3
end UVLean
