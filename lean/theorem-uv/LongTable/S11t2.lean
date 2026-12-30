/- Reply 25, job C3 (combined version): `C3_full` has no `hK`, `hdec`, `hlow`, `hP`, `hUp` and no `hcoer` as hypotheses;
they are derived from `Ec_l2`, `Ec_decay`, `Hb_coer_quant`, `Hb_bounds`. No `sorry`. -/
import LongTable.S11t1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

set_option maxHeartbeats 1600000 in
theorem C3_full (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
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
        0 < Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) y y)
      (ζ : Fr N n' → Lg.𝔤),
    |Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc)
        (extZ Lg N (Bmap Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r hcoer ζ))
        (extZ Lg N (Bmap Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r hcoer ζ)) -
      ∑ c, Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc)
        (Ec Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r c (extZ Lg N ζ))
        (Ec Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r c (extZ Lg N ζ))| ≤
      -- δ₀ with Cup = 48(κ+1/(4κ)), Cz = 36(8πρ)²N⁷(N+1)³(4κ/3), Cb the constant of `B1_decay`
      ((2 * Real.sqrt (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) * Real.exp (-((r : ℝ) - 3) / W) * (48 * (κ + 1 / (4 * κ)))) *
        Real.sqrt (3 * (2 * ((r + 2) * N) + 1) ^ 3) * (48 * (κ + 1 / (4 * κ))) *
        Real.sqrt (2 * (1 + (36 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3)) *
          (48 * (κ + 1 / (4 * κ)))))) *
        (2 * (2 * (r : ℝ) + 4) + 1) ^ 3 *
        (36 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3)) *
      ∑ c, Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc)
        (Ec Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r c (extZ Lg N ζ))
        (Ec Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r c (extZ Lg N ζ)) := by
  obtain ⟨C0, hC0, hB⟩ := Ec_decay Lg E E3 hρ
  refine ⟨C0, hC0, ?_⟩
  intro n n' N _ _ _ hN2 h hn4 R hR hRN hRN2 hn2 κ hκ m hm Wa hWa1 hWa hn' M hM0 hmM Vc s hs0 hs hsmall0
    s' hs0' hs' hpl hh t ht lab hlab r hr hbig hgood hsmall W hWpos hW hcoer ζ
  have hN : 0 < N := by omega
  have hn : ∀ i, 0 < n i := fun i => by have := hn4 i; omega
  have hn2' : ∀ i, 2 ≤ n i := fun i => by have := hn4 i; omega
  have hd : ∀ i, N ∣ n' i := fun i => ⟨n i, h i⟩
  have h4 : ∀ i, 4 ≤ n' i / N := fun i => by
    rw [h i, Nat.mul_div_cancel_left _ hN]; exact hn4 i
  set U := Ucfg N (1 : Link n' → G) Vc with hU
  set Cup : ℝ := 48 * (κ + 1 / (4 * κ)) with hCup
  set Cz : ℝ := 36 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3) with hCz
  have hρ0 : 0 < Lg.ρ := lt_of_lt_of_le one_pos hρ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hCup0 : 0 ≤ Cup := by positivity
  have hCz0 : 0 < Cz := by positivity
  have hbd := Hb_bounds Lg E N Vc κ hκ R Wa m hm hWa1 hWa hn' s' hs0' hs' hpl
  have hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y := fun y => (hbd y).1
  have hUp : ∀ y, Ext.Hb Lg R m U y y ≤ Cup * ∑ l, ‖y l‖ ^ 2 := fun y => (hbd y).2
  have hlow : ∀ y : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → y l = 0) →
      ∑ l, ‖y l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U y y := fun y hy =>
    Hb_coer_quant Lg E E3 hρ N hN h hn hn2' Vc s hs0 hs hsmall0 κ hκ R Wa m hm hWa1 hWa hn' s' hs0' hs' hpl y hy
  have hK0 : 0 ≤ 2 * (1 + Cz * Cup) := by positivity
  have hK : ∀ c ζ, ownVec Lg N lab c ζ = ζ →
      ∑ l, ‖Ec Lg R m U N lab r c ζ l‖ ^ 2 ≤ (2 * (1 + Cz * Cup)) * ∑ l, ‖ζ l‖ ^ 2 :=
    fun c ζ hζ => Ec_l2 Lg R m U N lab r hcoer hP Cup hCup0 hUp Cz hCz0.le hlow c ζ hζ
  set Cb : ℝ := 16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
    (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4 with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  have hdec : ∀ c ζ, ownVec Lg N lab c ζ = ζ → ∀ l : Link n', N * (r - 1) ≤ Cube.dst l.1 (cellRoot N c) →
      ‖(Ec Lg R m U N lab r c ζ - ζ) l‖ ≤
        (2 * Real.sqrt Cb * Real.exp (-((r : ℝ) - 3) / W) * Cup) * Real.sqrt (∑ l, ‖ζ l‖ ^ 2) := by
    intro c ζ hζ l hl
    have hsq := hB n' N hN2 hd h4 R hR hRN hRN2 hn2 κ m hm Wa hWa1 hWa hn' M hM0 hmM U hh t ht lab r hr
      hgood hsmall hcoer Cup hCup0 hP hUp W hWpos hW c ζ hζ l hl
    have e1 : Real.exp (-2 * ((r : ℝ) - 3) / W) = Real.exp (-((r : ℝ) - 3) / W) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e1] at hsq
    have hS : 0 ≤ ∑ l, ‖ζ l‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have : ‖(Ec Lg R m U N lab r c ζ - ζ) l‖ ^ 2 ≤
        ((2 * Real.sqrt Cb * Real.exp (-((r : ℝ) - 3) / W) * Cup) * Real.sqrt (∑ l, ‖ζ l‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCb0]
      nlinarith [hsq]
    exact le_of_sq_le_sq this (by positivity) |>.trans (le_refl _)
  have key := C3_main Lg R m U N lab r hcoer hlab hN hd hRN2 hn2 hbig hr hP Cup hCup0 hUp Cz hlow
    (2 * (1 + Cz * Cup)) (2 * Real.sqrt Cb * Real.exp (-((r : ℝ) - 3) / W) * Cup) hK0 (by positivity) hK hdec ζ
  exact key

end Blk
end Lat3
end UVLean
