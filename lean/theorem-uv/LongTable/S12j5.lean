/- Reply 29, T4: the block forms `a_c` of two tori agree for matching fields.  No `sorry`. -/
import LongTable.S12j4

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

theorem HbEc_match (R Wc r : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (hU : ∀ p μ, InCube ((N * Wc : ℕ) : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ))
    (lab₁ : Cube.CS n₁ N → ℝ) (lab₂ : Cube.CS n₂ N → ℝ) (hlm : LabMatch N Wc o₁ o₂ lab₁ lab₂)
    (hr₁ : ∀ j, r ≤ (n₁ j / N) / 2) (hr₂ : ∀ j, r ≤ (n₂ j / N) / 2)
    (k : ZP) (hk : ∀ j, (r : ℤ) + 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 - r)
    (hc₁ : ∀ y, XSL Lg N (Sc N lab₁ r (cellAt N o₁ k)) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₁ y y)
    (hc₂ : ∀ y, XSL Lg N (Sc N lab₂ r (cellAt N o₂ k)) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₂ y y)
    (ν₁ : Link n₁ → Lg.𝔤) (ν₂ : Link n₂ → Lg.𝔤)
    (hν : Ext.MatchLink Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ν₁ ν₂) :
    Ext.Hb Lg R m U₂ (Ec Lg R m U₂ N lab₂ r (cellAt N o₂ k) ν₂) (Ec Lg R m U₂ N lab₂ r (cellAt N o₂ k) ν₂) =
      Ext.Hb Lg R m U₁ (Ec Lg R m U₁ N lab₁ r (cellAt N o₁ k) ν₁) (Ec Lg R m U₁ N lab₁ r (cellAt N o₁ k) ν₁) := by
  have hW1 := W_lt N Wc hN ch.hd₁ ch.hs₁
  have hW2 := W_lt N Wc hN ch.hd₂ ch.hs₂
  have e := Ec_match Lg N R Wc r hN ch m U₁ U₂ o₁ o₂ hU lab₁ lab₂ hlm hr₁ hr₂ k hk hc₁ hc₂ ν₁ ν₂ hν
  have s1 := Ec_supp Lg N R m U₁ lab₁ r Wc hN ch.hd₁ ch.hNR o₁ hr₁ k hk hc₁ ν₁
  have s2 := Ec_supp Lg N R m U₂ lab₂ r Wc hN ch.hd₂ ch.hNR o₂ hr₂ k hk hc₂ ν₂
  rw [e]
  have mt := Ext.push_match Lg (N * Wc) hW2 (cellRoot N o₁) (cellRoot N o₂) (Ec Lg R m U₁ N lab₁ r (cellAt N o₁ k) ν₁)
  have s2' := Ext.push_supp Lg R (N * Wc) hW1 hW2 (cellRoot N o₁) (cellRoot N o₂) _ s1
  exact (Ext.Hb_transfer Lg R m (N * Wc) hW1 hW2 (cellRoot N o₁) (cellRoot N o₂) U₁ U₂ hU _ _ _ _ s1 s1 s2' s2' mt mt).symm

end Blk
end Lat3
end UVLean
