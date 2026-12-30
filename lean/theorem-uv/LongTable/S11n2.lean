/- Reply 24, B2 (cells): two local Dirichlet minimisers on balls of cells whose centres are at cell distance `≤ 2`
agree up to `e^{-(r₀-1)/W}` on the closed cells next to the centre. No `sorry`. -/
import LongTable.S11n1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- the ball `B_r(c)` of cells -/
def Ball {n' : Tor} (N : ℕ) [∀ i, NeZero (n' i / N)] (r : ℕ) (c : Cube.CS n' N) : Finset (Cube.CS n' N) :=
  Finset.univ.filter fun c' => Cube.cdc c' c ≤ r

theorem mem_Ball {n' : Tor} (N : ℕ) [∀ i, NeZero (n' i / N)] (r : ℕ) (c c' : Cube.CS n' N) :
    c' ∈ Ball N r c ↔ Cube.cdc c' c ≤ r := by simp [Ball]

theorem B2_cell (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n' : Tor) (N : ℕ) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → R + 2 ≤ N →
    (∀ i, R + 2 ≤ n' i / 2) →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    ∀ (M : ℝ), 0 ≤ M → (∀ I J d, |m I J d| ≤ M) →
    ∀ (V : Conf n' G) (hh : Site n' → G) (t : ℝ), 0 ≤ t →
    ∀ (r0 : ℕ), 3 ≤ r0 → ∀ (c c' : Cube.CS n' N), Cube.cdc c c' ≤ 2 →
    (∀ l : Link n', isFree N l → (∀ u, u ∉ Ball N r0 c → ¬ linkInClosedCell N u l) →
      ∀ e' ∈ Bx (R + 1), ∀ ν, Lg.dist1 (gact hh V (l.1 + dsp n' e', ν)) ≤ t) →
    8 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
      (432 * M * (Bx R).card * E.C * (t + 3 * R * t)) ^ 2 * (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3) ^ 2 ≤ 1 / 2 →
    ∀ (g : ℝ) (Cup : ℝ), 0 ≤ Cup →
    (∀ y, 0 ≤ Ext.Hb Lg R m V y y) → (∀ y, Ext.Hb Lg R m V y y ≤ Cup * ∑ l, ‖y l‖ ^ 2) →
    ∀ (x x' : Link n' → Lg.𝔤), DirStat Lg R m g V N (Ball N (r0 + 2) c) x →
      DirStat Lg R m g V N (Ball N (r0 + 2) c') x' →
    ∀ W : ℝ, 0 < W → C0 * κ ^ 2 * Real.log (2 * N) ≤ W →
    ∀ (u : Cube.CS n' N), Cube.cdc u c ≤ 1 → ∀ l0 : Link n', linkInClosedCell N u l0 →
    ‖(x - x') l0‖ ^ 2 ≤ 4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
      (Real.exp (2 * 2 / W) * Real.exp (-2 * ((r0 : ℝ) - 1) / W)) *
      (Cup ^ 2 * ∑ l, ‖(x - x') l‖ ^ 2) := by
  obtain ⟨C0, hC0, hB⟩ := B2_diff Lg E E3 hρ
  refine ⟨C0, hC0, ?_⟩
  intro n' N _ _ hN2 hd h4 R hR hRN hRN2 hn2 κ m hm Wa hWa1 hWa hn' M hM0 hmM V hh t ht r0 hr0 c c' hcc hgood hsmall
    g Cup hCup hP hUp x x' hx hx' W hWpos hW u hu l0 hl0
  have hN : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h01 : Ball N r0 c ⊆ Ball N (r0 + 2) c := fun v hv => by
    rw [mem_Ball] at hv ⊢; omega
  have h02 : Ball N r0 c ⊆ Ball N (r0 + 2) c' := fun v hv => by
    rw [mem_Ball] at hv ⊢
    have := Cube.cdc_tri v c c'; omega
  have hfar : ∀ l', (∃ v, v ∉ Ball N r0 c ∧ linkInClosedCell N v l') →
      (((r0 : ℝ) - 1) + 1) * N ≤ Cube.dst l'.1 (cellRoot N c) := by
    rintro l' ⟨v, hv, hl'⟩
    rw [mem_Ball] at hv
    have h1 := cell_far N hN hd v c l' hl'
    have h2 : (r0 + 1) * N ≤ Cube.dst l'.1 (cellRoot N c) + N := by
      have hv' : r0 + 1 ≤ Cube.cdc v c := by omega
      have : (r0 + 1) * N ≤ N * Cube.cdc v c := by rw [mul_comm N]; exact Nat.mul_le_mul_right N hv'
      omega
    have h3 : (r0 : ℝ) * N ≤ Cube.dst l'.1 (cellRoot N c) := by
      have : (((r0 + 1) * N : ℕ) : ℝ) ≤ ((Cube.dst l'.1 (cellRoot N c) + N : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this; linarith
    linarith
  have hl0dst : Cube.dst l0.1 (cellRoot N c) ≤ 2 * N := cell_near N hN hd h4 u c hu l0 hl0
  have hl0' : ∀ v, v ∉ Ball N r0 c → ¬ linkInClosedCell N v l0 := by
    intro v hv hvl
    rw [mem_Ball] at hv
    have h1 := cell_far N hN hd v c l0 hvl
    have : N * Cube.cdc v c ≤ 3 * N := by omega
    have : Cube.cdc v c ≤ 3 := by
      by_contra hcon; push Not at hcon
      have : 4 * N ≤ N * Cube.cdc v c := by rw [mul_comm N]; exact Nat.mul_le_mul_right N hcon
      omega
    omega
  have := hB n' N hN2 hd h4 R hR hRN hRN2 hn2 κ m hm Wa hWa1 hWa hn' M hM0 hmM V hh t ht (Ball N r0 c)
    (Ball N (r0 + 2) c) (Ball N (r0 + 2) c') h01 h02 hgood hsmall g Cup hCup hP hUp x x' hx hx' W hWpos hW
    (cellRoot N c) ((r0 : ℝ) - 1) hfar 2 l0 (by simpa [mul_comm] using hl0dst) hl0'
  simpa using this

end Blk
end Lat3
end UVLean
