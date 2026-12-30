/- Reply 24, B1 "Consequence": exponential decay of `x` away from the support of `j`. No `sorry`. -/
import LongTable.S11k1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- **B1, consequence.**  Under the hypotheses of `B1_gen_gauge`: if `j = 0` on links whose root is closer than
`ϱN` to `z₀`, then for every link `l₀` with root within `N` of `z₀`,
`‖x_{l₀}‖² ≤ 4 C_B1 e^{2/W} e^{-2ϱ/W} Σ‖j‖²`. -/
theorem B1_decay (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n' : Tor) (N : ℕ) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    ∀ (M : ℝ), 0 ≤ M → (∀ I J d, |m I J d| ≤ M) →
    ∀ (V : Conf n' G) (hh : Site n' → G) (t : ℝ), 0 ≤ t →
    ∀ (S : Finset (Cube.CS n' N)),
    (∀ l : Link n', isFree N l → (∀ c, c ∉ S → ¬ linkInClosedCell N c l) →
      ∀ e' ∈ Bx (R + 1), ∀ ν, Lg.dist1 (gact hh V (l.1 + dsp n' e', ν)) ≤ t) →
    8 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
      (432 * M * (Bx R).card * E.C * (t + 3 * R * t)) ^ 2 * (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3) ^ 2 ≤ 1 / 2 →
    ∀ (x : Link n' → Lg.𝔤),
    (∀ l, ¬ isFree N l → x l = 0) → (∀ c, c ∉ S → ∀ l, linkInClosedCell N c l → x l = 0) →
    ∀ j : Link n' → Lg.𝔤,
    (∀ y : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → y l = 0) → (∀ c, c ∉ S → ∀ l, linkInClosedCell N c l → y l = 0) →
      Ext.Hb Lg R m V x y = ∑ l, inner ℝ (y l) (j l)) →
    ∀ W : ℝ, 0 < W → C0 * κ ^ 2 * Real.log (2 * N) ≤ W →
    ∀ (z0 : Site n') (ϱ : ℝ), (∀ l, j l ≠ 0 → ϱ * N ≤ Cube.dst l.1 z0) →
    ∀ (a : ℕ) (l0 : Link n'), Cube.dst l0.1 z0 ≤ a * N →
    ‖x l0‖ ^ 2 ≤ 4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) * (Real.exp (2 * a / W) * Real.exp (-2 * ϱ / W)) *
      ∑ l : Link n', ‖j l‖ ^ 2 := by
  obtain ⟨C0, hC0, hB⟩ := B1_gen_gauge Lg E E3 hρ
  refine ⟨C0, hC0, ?_⟩
  intro n' N _ _ hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' M hM0 hmM V hh t ht S hgood hsmall x hx1 hx2 j hH W hWpos hW z0 ϱ hj a l0 hl0
  have hN : 0 < N := by omega
  have key := hB n' N hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' M hM0 hmM V hh t ht S hgood hsmall x hx1 hx2 j hH W hW
    (fun z : Site n' => Real.exp (-((Cube.dst z z0 : ℝ) / (N * W)))) (expw_ok N hN W hWpos z0)
  have hρ0 : 0 < Lg.ρ := lt_of_lt_of_le one_pos hρ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  exact weighted_to_pointwise Lg N hN W hWpos z0 x j _ key ϱ hj (by positivity) a l0 hl0

end Blk
end Lat3
end UVLean
