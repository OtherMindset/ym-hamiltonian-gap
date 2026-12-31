/- Reply 29, T4/T5: `Σ_{c∈A} a_c` agrees on the two tori under the bijection of owned links.  No `sorry`. -/
import LongTable.S12j6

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

theorem cellAt_inj_on {n' : Tor} [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)] (Wc : ℕ) (hs : ∀ j, Wc + 2 ≤ n' j / N)
    (o : Cube.CS n' N) (K : Finset ZP) (hK : ∀ k ∈ K, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2) :
    Set.InjOn (cellAt N o) K := by
  intro k hk k' hk' e
  refine cellAt_inj N o k k' (fun j => ?_) e
  have a := hK k hk j; have b := hK k' hk' j; have c := hs j
  omega

theorem wA_transfer (R Wc r : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (hU : ∀ p μ, InCube ((N * Wc : ℕ) : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ))
    (lab₁ : Cube.CS n₁ N → ℝ) (lab₂ : Cube.CS n₂ N → ℝ) (hlm : LabMatch N Wc o₁ o₂ lab₁ lab₂)
    (hl₁ : Function.Injective lab₁) (hl₂ : Function.Injective lab₂)
    (hr₁ : ∀ j, r ≤ (n₁ j / N) / 2) (hr₂ : ∀ j, r ≤ (n₂ j / N) / 2)
    (K : Finset ZP) (hK : ∀ k ∈ K, ∀ j, (r : ℤ) + 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 - r)
    (hc₁ : ∀ k ∈ K, ∀ y, XSL Lg N (Sc N lab₁ r (cellAt N o₁ k)) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₁ y y)
    (hc₂ : ∀ k ∈ K, ∀ y, XSL Lg N (Sc N lab₂ r (cellAt N o₂ k)) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₂ y y)
    (z : {x : Fr N n₁ // Gauss.inAo (ownerOf N lab₁ hN ch.hd₁) (cellSet N o₁ K) x = true} → Lg.𝔤) :
    Gauss.wAo (ownerOf N lab₂ hN ch.hd₂) (aBlock Lg R m U₂ N lab₂ r hN ch.hd₂ hl₂) (cellSet N o₂ K)
        (fun b => z ((ownEquiv N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm hl₁ hl₂ K
          (fun k hk j => ⟨by have := hK k hk j; omega, by have := hK k hk j; omega⟩)).symm b)) =
      Gauss.wAo (ownerOf N lab₁ hN ch.hd₁) (aBlock Lg R m U₁ N lab₁ r hN ch.hd₁ hl₁) (cellSet N o₁ K) z := by
  have hK0 : ∀ k ∈ K, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 := fun k hk j => ⟨by have := hK k hk j; omega, by have := hK k hk j; omega⟩
  have hm := field_match Lg N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm hl₁ hl₂ K hK0 z
  unfold Gauss.wAo
  have s1 : ∀ F : Cube.CS n₁ N → ℝ, ∑ c ∈ cellSet N o₁ K, F c = ∑ k ∈ K, F (cellAt N o₁ k) := fun F =>
    Finset.sum_image (cellAt_inj_on N Wc ch.hs₁ o₁ K hK0)
  have s2 : ∀ F : Cube.CS n₂ N → ℝ, ∑ c ∈ cellSet N o₂ K, F c = ∑ k ∈ K, F (cellAt N o₂ k) := fun F =>
    Finset.sum_image (cellAt_inj_on N Wc ch.hs₂ o₂ K hK0)
  rw [s1, s2]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [aBlock_eq_Hb Lg N R m U₁ lab₁ r hN ch.hd₁ hl₁ (cellAt N o₁ k) (Gauss.extAo (ownerOf N lab₁ hN ch.hd₁) (cellSet N o₁ K) z),
    aBlock_eq_Hb Lg N R m U₂ lab₂ r hN ch.hd₂ hl₂ (cellAt N o₂ k) (Gauss.extAo (ownerOf N lab₂ hN ch.hd₂) (cellSet N o₂ K) _)]
  exact HbEc_match Lg N R Wc r hN ch m U₁ U₂ o₁ o₂ hU lab₁ lab₂ hlm hr₁ hr₂ k (hK k hk) (hc₁ k hk) (hc₂ k hk) _ _ hm

end Blk
end Lat3
end UVLean
