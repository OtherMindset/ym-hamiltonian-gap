/- Reply 29, T6: `ρ_c` and `t_c` of two tori agree for matching data.  No `sorry`. -/
import LongTable.S12k3

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)
variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (N : ℕ) [∀ i, NeZero (n₁ i / N)]
  [∀ i, NeZero (n₂ i / N)]

theorem rhoC_chart (R Wc r : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂) (hRN4 : 4 * R + 4 ≤ N)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (hU : ∀ p μ, InCube ((N * Wc : ℕ) : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ))
    (lab₁ : Cube.CS n₁ N → ℝ) (lab₂ : Cube.CS n₂ N → ℝ) (hlm : LabMatch N Wc o₁ o₂ lab₁ lab₂)
    (hr₁ : ∀ j, r ≤ (n₁ j / N) / 2) (hr₂ : ∀ j, r ≤ (n₂ j / N) / 2)
    (hcoer₁ : ∀ c : Cube.CS n₁ N, ∀ y, XSL Lg N (Sc N lab₁ r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₁ y y)
    (hcoer₂ : ∀ c : Cube.CS n₂ N, ∀ y, XSL Lg N (Sc N lab₂ r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₂ y y)
    (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ)
    (xf₁ : Link n₁ → Lg.𝔤) (xf₂ : Link n₂ → Lg.𝔤)
    (hxf : Ext.MatchLink Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) xf₁ xf₂)
    (ζ₁ : Fr N n₁ → Lg.𝔤) (ζ₂ : Fr N n₂ → Lg.𝔤)
    (hζ : Ext.MatchLink Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) (extZ Lg N ζ₁) (extZ Lg N ζ₂))
    (k : ZP) (hk : ∀ j, 2 * (r : ℤ) + 4 ≤ k j ∧ k j + 2 * r + 4 ≤ Wc) :
    rhoC Lg R m U₂ N lab₂ r hcoer₂ jf ω g xf₂ (cellAt N o₂ k) ζ₂ =
      rhoC Lg R m U₁ N lab₁ r hcoer₁ jf ω g xf₁ (cellAt N o₁ k) ζ₁ := by
  obtain ⟨Wc', rfl⟩ : ∃ Wc', Wc = Wc' + 4 * r + 4 := ⟨Wc - (4 * r + 4), by
    have := (hk 0).1; have := (hk 0).2; omega⟩
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hkM₁ : ∀ j, 0 ≤ k j ∧ k j < (n₁ j / N : ℕ) := fun j => by
    have := hk j; have := ch.hs₁ j; omega
  have hkM₂ : ∀ j, 0 ≤ k j ∧ k j < (n₂ j / N : ℕ) := fun j => by
    have := hk j; have := ch.hs₂ j; omega
  unfold rhoC
  rw [cell_sum N hN ch.hd₁ o₁ k hkM₁, cell_sum N hN ch.hd₂ o₂ k hkM₂]
  -- the base point of the window
  set s : ZP := fun _ => 2 * (r : ℤ) + 2 with hs
  have hs0 : ∀ (n : Tor) [∀ i, NeZero (n i)] [∀ i, NeZero (n i / N)] (hd : ∀ i, N ∣ n i) (o : Cube.CS n N) (p : ZP),
      cellRoot N o + dsp n p = cellRoot N (cellAt N o s) + dsp n (p - fun j => (N : ℤ) * s j) := by
    intro n _ _ hd o p
    rw [cellRoot_cellAt N hN hd o s, add_assoc, ← dsp_add']
    congr 2; funext j; simp
  have hWc : ((N * (Wc' : ℕ) : ℕ) : ℤ) = N * Wc' := by push_cast; ring
  have hsh : ∀ (q : ZP) (μ : Fin 3), InCube ((N * Wc' : ℕ) : ℤ) q μ →
      InCube ((N * (Wc' + 4 * r + 4) : ℕ) : ℤ) ((fun j => (N : ℤ) * s j) + q) μ := by
    intro q μ hq
    refine ⟨fun j => ?_, ?_⟩
    · have := hq.1 j
      push_cast at this ⊢
      simp only [Pi.add_apply, hs]
      constructor <;> nlinarith [Nat.zero_le r]
    · have := hq.2
      push_cast at this ⊢
      simp only [Pi.add_apply, hs]
      nlinarith [Nat.zero_le r]
  have hU' : ∀ q μ, InCube ((N * Wc' : ℕ) : ℤ) q μ →
      U₁ (cellRoot N (cellAt N o₁ s) + dsp n₁ q, μ) = U₂ (cellRoot N (cellAt N o₂ s) + dsp n₂ q, μ) := by
    intro q μ hq
    rw [cellRoot_cellAt N hN ch.hd₁, cellRoot_cellAt N hN ch.hd₂, add_assoc, add_assoc, ← dsp_add', ← dsp_add']
    exact hU _ μ (hsh q μ hq)
  have ha : Ext.MatchLink Lg (N * Wc') (cellRoot N (cellAt N o₁ s)) (cellRoot N (cellAt N o₂ s))
      (xf₁ + extZ Lg N (Bmap Lg R m U₁ N lab₁ r hcoer₁ ζ₁)) (xf₂ + extZ Lg N (Bmap Lg R m U₂ N lab₂ r hcoer₂ ζ₂)) := by
    intro q μ hq
    have hq' := hsh q μ hq
    show (xf₁ + _) (cellRoot N (cellAt N o₁ s) + dsp n₁ q, μ) = (xf₂ + _) (cellRoot N (cellAt N o₂ s) + dsp n₂ q, μ)
    rw [cellRoot_cellAt N hN ch.hd₁, cellRoot_cellAt N hN ch.hd₂, add_assoc, add_assoc, ← dsp_add', ← dsp_add']
    simp only [Pi.add_apply]
    rw [hxf _ μ hq', extZ_Bmap Lg R m U₁ N lab₁ r hcoer₁, extZ_Bmap Lg R m U₂ N lab₂ r hcoer₂]
    simp only [Finset.sum_apply]
    have hdeep : ∀ j, (N : ℤ) * (2 * r + 2) ≤ ((fun j => (N : ℤ) * s j) + q) j ∧
        ((fun j => (N : ℤ) * s j) + q) j ≤ N * ((Wc' + 4 * r + 4 : ℕ) - 2 * r - 2) := by
      intro j
      have := hq.1 j
      push_cast at this ⊢
      simp only [Pi.add_apply, hs]
      constructor <;> nlinarith [Nat.zero_le r]
    have e := sumEc_chart Lg N R m r (Wc' + 4 * r + 4) hN ch U₁ U₂ o₁ o₂ hU lab₁ lab₂ hlm hr₁ hr₂ hcoer₁ hcoer₂
      _ _ hζ ((fun j => (N : ℤ) * s j) + q) μ hdeep
    exact congrArg₂ _ rfl e.symm
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpb := (mem_Pbox N k p).1 hp
  rw [hs0 n₁ ch.hd₁ o₁ p, hs0 n₂ ch.hd₂ o₂ p]
  refine (Ext.rtz_chart Lg N hN ch.hd₁ ch.hd₂ _ _ (N * Wc') jf m ω g U₁ U₂ hU' _ _ ha _ ?_).symm
  intro i
  have h1 := hpb i; have h2 := hk i
  simp only [Pi.sub_apply, hs]
  have hR : (4 * R + 4 : ℤ) ≤ N := by exact_mod_cast hRN4
  have kk1 : (2 * (r : ℤ) + 4) ≤ k i := h2.1
  have kk2 : k i ≤ Wc' + 2 * (r : ℤ) := by have := h2.2; push_cast at this; linarith
  have a := mul_le_mul_of_nonneg_left kk1 hN'.le
  have b := mul_le_mul_of_nonneg_left kk2 hN'.le
  have c := h1.1
  have d := h1.2
  constructor <;> nlinarith [Nat.zero_le r, Nat.zero_le R]

end Blk
end Lat3
end UVLean
