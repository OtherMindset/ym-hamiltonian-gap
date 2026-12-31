/- Reply 29, T3: `DirStat` and `Estat` transfer between two tori. No `sorry`. -/
import LongTable.S12i4
import LongTable.S11j1
import LongTable.S11p1

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Ext

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

theorem push_add {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (W : ℕ) (hW2 : ∀ i, W < n₂ i)
    (x₁ : Site n₁) (x₂ : Site n₂) (a b : Link n₁ → Lg.𝔤) :
    push Lg W x₁ x₂ (a + b) = push Lg W x₁ x₂ a + push Lg W x₁ x₂ b := by
  funext l
  by_cases h : ∃ q : ZP × Fin 3, InCube (W : ℤ) q.1 q.2 ∧ (x₂ + dsp n₂ q.1, q.2) = l
  · obtain ⟨⟨q, μ⟩, hq, rfl⟩ := h
    simp only [Pi.add_apply]
    rw [push_apply Lg W hW2 _ _ _ q μ hq, push_apply Lg W hW2 _ _ _ q μ hq, push_apply Lg W hW2 _ _ _ q μ hq]
    rfl
  · simp only [Pi.add_apply]
    rw [push_zero Lg W _ _ _ l h, push_zero Lg W _ _ _ l h, push_zero Lg W _ _ _ l h]; simp

end Ext

namespace Blk

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (N : ℕ) [∀ i, NeZero (n₁ i / N)]
  [∀ i, NeZero (n₂ i / N)]

/-- the data of a chart on two tori -/
structure ChartOK (R Wc N : ℕ) (hN : 0 < N) (n₁ n₂ : Tor) : Prop where
  hd₁ : ∀ i, N ∣ n₁ i
  hd₂ : ∀ i, N ∣ n₂ i
  hs₁ : ∀ j, Wc + 2 ≤ n₁ j / N
  hs₂ : ∀ j, Wc + 2 ≤ n₂ j / N
  hNR : R + 2 ≤ N

theorem DirStat_transfer (R Wc : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (hU : ∀ p μ, InCube ((N * Wc : ℕ) : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ))
    (K : Finset ZP) (hK : ∀ k ∈ K, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2) (x : Link n₁ → Lg.𝔤)
    (hx : DirStat Lg R m g U₁ N (cellSet N o₁ K) x) :
    DirStat Lg R m g U₂ N (cellSet N o₂ K) (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) x) := by
  have hW1 := W_lt N Wc hN ch.hd₁ ch.hs₁
  have hW2 := W_lt N Wc hN ch.hd₂ ch.hs₂
  refine ⟨XSL_push Lg N R Wc hN ch.hd₁ ch.hd₂ ch.hs₁ ch.hs₂ ch.hNR o₁ o₂ K hK x hx.1, fun y₂ hy₂ => ?_⟩
  have sb₂ := XSL_supp Lg N R Wc hN ch.hd₂ ch.hNR o₂ K hK y₂ hy₂
  have sa := XSL_supp Lg N R Wc hN ch.hd₁ ch.hNR o₁ K hK x hx.1
  have hy₁ : XSL Lg N (cellSet N o₁ K) (Ext.push Lg (N * Wc) (cellRoot N o₂) (cellRoot N o₁) y₂) :=
    XSL_push Lg N R Wc hN ch.hd₂ ch.hd₁ ch.hs₂ ch.hs₁ ch.hNR o₂ o₁ K hK y₂ hy₂
  have sb₁ := XSL_supp Lg N R Wc hN ch.hd₁ ch.hNR o₁ K hK _ hy₁
  have e := (Ext.push_push Lg R (N * Wc) hW1 hW2 (cellRoot N o₁) (cellRoot N o₂) y₂ sb₂).2
  have hm : Ext.MatchLink Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) (Ext.push Lg (N * Wc) (cellRoot N o₂) (cellRoot N o₁) y₂) y₂ := by
    have := Ext.push_match Lg (N * Wc) hW2 (cellRoot N o₁) (cellRoot N o₂) (Ext.push Lg (N * Wc) (cellRoot N o₂) (cellRoot N o₁) y₂)
    rwa [e] at this
  have h1 := Ext.Hb_transfer Lg R m (N * Wc) hW1 hW2 (cellRoot N o₁) (cellRoot N o₂) U₁ U₂ hU x _ _ y₂
    sa sb₁ (Ext.push_supp Lg R (N * Wc) hW1 hW2 _ _ x sa) sb₂ (Ext.push_match Lg _ hW2 _ _ x) hm
  have h2 := Ext.lb_transfer Lg R m (N * Wc) hW1 hW2 g (cellRoot N o₁) (cellRoot N o₂) U₁ U₂ hU _ _ sb₁ sb₂ hm
  rw [← h1, ← h2]
  exact hx.2 _ hy₁

theorem Estat_transfer (R Wc : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (hU : ∀ p μ, InCube ((N * Wc : ℕ) : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ))
    (K : Finset ZP) (hK : ∀ k ∈ K, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2) (ζ y0 : Link n₁ → Lg.𝔤)
    (hζ : Ext.SuppBox Lg R (N * Wc) (cellRoot N o₁) ζ)
    (hx : Estat Lg R m U₁ N (cellSet N o₁ K) ζ y0) :
    Estat Lg R m U₂ N (cellSet N o₂ K) (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ζ)
      (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) y0) := by
  have hW1 := W_lt N Wc hN ch.hd₁ ch.hs₁
  have hW2 := W_lt N Wc hN ch.hd₂ ch.hs₂
  refine ⟨XSL_push Lg N R Wc hN ch.hd₁ ch.hd₂ ch.hs₁ ch.hs₂ ch.hNR o₁ o₂ K hK y0 hx.1, fun y₂ hy₂ => ?_⟩
  have sb₂ := XSL_supp Lg N R Wc hN ch.hd₂ ch.hNR o₂ K hK y₂ hy₂
  have s0 := XSL_supp Lg N R Wc hN ch.hd₁ ch.hNR o₁ K hK y0 hx.1
  have sa : Ext.SuppBox Lg R (N * Wc) (cellRoot N o₁) (ζ + y0) := by
    intro z μ hne
    by_cases h1 : ζ (z, μ) = 0
    · have : y0 (z, μ) ≠ 0 := by simpa [h1] using hne
      exact s0 z μ this
    · exact hζ z μ h1
  have hy₁ : XSL Lg N (cellSet N o₁ K) (Ext.push Lg (N * Wc) (cellRoot N o₂) (cellRoot N o₁) y₂) :=
    XSL_push Lg N R Wc hN ch.hd₂ ch.hd₁ ch.hs₂ ch.hs₁ ch.hNR o₂ o₁ K hK y₂ hy₂
  have sb₁ := XSL_supp Lg N R Wc hN ch.hd₁ ch.hNR o₁ K hK _ hy₁
  have e := (Ext.push_push Lg R (N * Wc) hW1 hW2 (cellRoot N o₁) (cellRoot N o₂) y₂ sb₂).2
  have hm : Ext.MatchLink Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) (Ext.push Lg (N * Wc) (cellRoot N o₂) (cellRoot N o₁) y₂) y₂ := by
    have := Ext.push_match Lg (N * Wc) hW2 (cellRoot N o₁) (cellRoot N o₂) (Ext.push Lg (N * Wc) (cellRoot N o₂) (cellRoot N o₁) y₂)
    rwa [e] at this
  have h1 := Ext.Hb_transfer Lg R m (N * Wc) hW1 hW2 (cellRoot N o₁) (cellRoot N o₂) U₁ U₂ hU (ζ + y0) _
    (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) (ζ + y0)) y₂
    sa sb₁ (Ext.push_supp Lg R (N * Wc) hW1 hW2 _ _ _ sa) sb₂ (Ext.push_match Lg _ hW2 _ _ _) hm
  rw [← Ext.push_add Lg _ hW2, ← h1]
  exact hx.2 _ hy₁

end Blk
end Lat3
end UVLean
