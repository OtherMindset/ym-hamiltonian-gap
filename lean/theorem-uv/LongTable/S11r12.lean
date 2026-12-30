/- Reply 25, job C3 (part 9): decay of `E_cζ − ζ` away from `c`, from `B1_decay` with the gauge of `c`. No `sorry`.
The smallness hypothesis `hgood` takes a gauge `hh c` per cell, chosen after the cell. -/
import LongTable.S11r11

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem Ec_decay (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n' : Tor) (N : ℕ) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → R + 2 ≤ N →
    (∀ i, R + 2 ≤ n' i / 2) →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    ∀ (M : ℝ), 0 ≤ M → (∀ I J d, |m I J d| ≤ M) →
    ∀ (V : Conf n' G) (hh : Cube.CS n' N → Site n' → G) (t : ℝ), 0 ≤ t →
    ∀ (lab : Cube.CS n' N → ℝ) (r : ℕ), 4 ≤ r →
    (∀ c : Cube.CS n' N, ∀ l : Link n', isFree N l → (∀ c', c' ∉ Sc N lab r c → ¬ linkInClosedCell N c' l) →
      ∀ e' ∈ Bx (R + 1), ∀ ν, Lg.dist1 (gact (hh c) V (l.1 + dsp n' e', ν)) ≤ t) →
    8 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
      (432 * M * (Bx R).card * E.C * (t + 3 * R * t)) ^ 2 * (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3) ^ 2 ≤ 1 / 2 →
    ∀ (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m V y y)
      (Cup : ℝ), 0 ≤ Cup →
    (∀ y, 0 ≤ Ext.Hb Lg R m V y y) → (∀ y, Ext.Hb Lg R m V y y ≤ Cup * ∑ l, ‖y l‖ ^ 2) →
    ∀ W : ℝ, 0 < W → C0 * κ ^ 2 * Real.log (2 * N) ≤ W →
    ∀ (c : Cube.CS n' N) (ζ : Link n' → Lg.𝔤), ownVec Lg N lab c ζ = ζ →
    ∀ l0 : Link n', N * (r - 1) ≤ Cube.dst l0.1 (cellRoot N c) →
    ‖(Ec Lg R m V N lab r c ζ - ζ) l0‖ ^ 2 ≤
      4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) * Real.exp (-2 * ((r : ℝ) - 3) / W) *
      (Cup ^ 2 * ∑ l, ‖ζ l‖ ^ 2) := by
  obtain ⟨C0, hC0, hB⟩ := B1_decay Lg E E3 hρ
  refine ⟨C0, hC0, ?_⟩
  intro n' N _ _ hN2 hd h4 R hR hRN hRN2 hn2 κ m hm Wa hWa1 hWa hn' M hM0 hmM V hh t ht lab r hr hgood hsmall
    hcoer Cup hCup hP hUp W hWpos hW c ζ hζ l0 hl0
  have hN : 0 < N := by omega
  set y0 := Ec Lg R m V N lab r c ζ - ζ with hy0
  have hst := Ec_stat Lg R m V N lab r c (hcoer c) ζ
  rw [hζ] at hst
  set j : Link n' → Lg.𝔤 := fun l => -(rv Lg R m V ζ l) with hj
  have hHb : ∀ y : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → y l = 0) →
      (∀ c', c' ∉ Sc N lab r c → ∀ l, linkInClosedCell N c' l → y l = 0) →
      Ext.Hb Lg R m V y0 y = ∑ l, inner ℝ (y l) (j l) := by
    intro y hy1 hy2
    have h1 := hst.2 y ⟨hy1, hy2⟩
    rw [show ζ + (Ec Lg R m V N lab r c ζ - ζ) = ζ + y0 from rfl, Ext.Hb_add_left Lg R m V,
      Hb_eq_rv Lg R m V ζ y] at h1
    have : ∑ l, inner ℝ (y l) (j l) = -∑ l, inner ℝ (y l) (rv Lg R m V ζ l) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by simp [hj]
    rw [this]; linarith
  have hjsupp : ∀ l, j l ≠ 0 → ((r : ℝ) - 3) * N ≤ Cube.dst l.1 l0.1 := by
    intro l hl
    have hl' : rv Lg R m V ζ l ≠ 0 := fun h => hl (by simp [hj, h])
    obtain ⟨l', hl'0, hll'⟩ := rv_local Lg R m V ζ hn2 l hl'
    have hown : Own N lab c l' := by
      by_contra h; exact hl'0 (by rw [← hζ]; simp [ownVec, h])
    have hnear := cell_near' N hN hd 0 (fun i => by have := hd i; have := h4 i; nlinarith [Nat.div_mul_cancel (hd i)])
      c c (by simp [cdc_self]) l' hown.2.1
    have tri1 := dst_tri l0.1 l.1 (cellRoot N c)
    have tri2 := dst_tri l.1 l'.1 (cellRoot N c)
    have hs : Cube.dst l0.1 l.1 = Cube.dst l.1 l0.1 := Cube.dst_symm _ _
    have e3 : N * (r - 3) + 2 * N ≤ N * (r - 1) := by
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
      simp only [Nat.add_sub_cancel, show s + 3 - 1 = s + 2 by omega]; nlinarith
    have hnat : N * (r - 3) ≤ Cube.dst l.1 l0.1 := by
      have : Cube.dst l'.1 (cellRoot N c) ≤ N := by simpa using hnear
      omega
    have : ((r : ℝ) - 3) * N = ((N * (r - 3) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; exact_mod_cast hnat
  have hmain := hB n' N hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' M hM0 hmM V (hh c) t ht (Sc N lab r c)
    (hgood c) hsmall y0 hst.1.1 hst.1.2 j hHb W hWpos hW l0.1 ((r : ℝ) - 3) hjsupp 0 l0
    (by simp [Cube.dst, Cube.cd])
  have hjn : ∑ l, ‖j l‖ ^ 2 ≤ Cup ^ 2 * ∑ l, ‖ζ l‖ ^ 2 := by
    have := rv_l2 Lg R m V ζ hP Cup hCup hUp
    simpa [hj] using this
  refine hmain.trans ?_
  have : Real.exp (2 * ((0 : ℕ) : ℝ) / W) = 1 := by simp
  rw [this, one_mul]
  exact mul_le_mul_of_nonneg_left hjn (by positivity)

end Blk
end Lat3
end UVLean
