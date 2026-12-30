/- Reply 24, job B1, general `V`: the same with a gauge transformation `hh` (e.g. `box_gauge`). No `sorry`. -/
import LongTable.S11i5

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem xg_inv' (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)] (hh : Site n → G) (y : Link n → Lg.𝔤) :
    Ext.xg Lg hh (Ext.xg Lg (fun z => (hh z)⁻¹) y) = y := by
  have := Ext.xg_inv Lg (fun z => (hh z)⁻¹) y
  simpa using this

/-- **B1 for general `V` with a gauge `hh`.** -/
theorem B1_gen_gauge (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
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
    ∀ W : ℝ, C0 * κ ^ 2 * Real.log (2 * N) ≤ W → ∀ w : Site n' → ℝ, Cube.WeightOK N W w →
    ∑ l : Link n', w l.1 ^ 2 * ‖x l‖ ^ 2 ≤
      4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) * ∑ l : Link n', w l.1 ^ 2 * ‖j l‖ ^ 2 := by
  obtain ⟨C0, hC0, hB⟩ := B1_gen Lg E E3 hρ
  refine ⟨C0, hC0, ?_⟩
  intro n' N _ _ hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' M hM0 hmM V hh t ht S hgood hsmall x hx1 hx2 j hH W hW w hw
  have := hB n' N hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' M hM0 hmM (gact hh V) t ht S hgood hsmall
    (Ext.xg Lg hh x) (fun l hl => by rw [(Ext.xg_eq_zero Lg hh x l)]; exact hx1 l hl)
    (fun c hc l hl => by rw [(Ext.xg_eq_zero Lg hh x l)]; exact hx2 c hc l hl)
    (Ext.xg Lg hh j) (fun y' h1 h2 => by
      set y := Ext.xg Lg (fun z => (hh z)⁻¹) y' with hy
      have hy1 : ∀ l, ¬ isFree N l → y l = 0 := fun l hl => by
        rw [hy, Ext.xg_eq_zero]; exact h1 l hl
      have hy2 : ∀ c, c ∉ S → ∀ l, linkInClosedCell N c l → y l = 0 := fun c hc l hl => by
        rw [hy, Ext.xg_eq_zero]; exact h2 c hc l hl
      have e1 : y' = Ext.xg Lg hh y := (xg_inv' Lg hh y').symm
      rw [e1, Ext.Hb_gauge, hH y hy1 hy2, ← Ext.xg_inner Lg hh j y])
    W hW w hw
  simpa [Ext.xg_norm] using this

end Blk
end Lat3
end UVLean
