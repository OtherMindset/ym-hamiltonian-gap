/- Reply 29, T5: `Z_c` of two tori agree (the case `A = {c}`).  No `sorry`. -/
import LongTable.S12k5
import LongTable.S12k6
import LongTable.S12j7

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)
variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (N : ℕ) [∀ i, NeZero (n₁ i / N)]
  [∀ i, NeZero (n₂ i / N)]

section tr
variable {R Wc r : ℕ} {hN : 0 < N} {m : Fin 3 → Fin 3 → ZP → ℝ} {jf : Lg.𝔤 → ℝ} {ω : (CubeLink R → G) → ℝ} {g : ℝ}
  (T : Tr (n₁ := n₁) (n₂ := n₂) Lg N R Wc r hN m jf ω g)

/-- **`Z_c` transfer.** -/
theorem Zcell_transfer (k : ZP) (hk : ∀ j, (r : ℤ) + 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 - r) :
    Zcell Lg R m T.U₂ N T.lab₂ r hN T.ch.hd₂ T.hl₂ (cellAt N T.o₂ k) =
      Zcell Lg R m T.U₁ N T.lab₁ r hN T.ch.hd₁ T.hl₁ (cellAt N T.o₁ k) := by
  have hKs : ∀ k' ∈ ({k} : Finset ZP), ∀ j, (r : ℤ) + 1 ≤ k' j ∧ k' j ≤ (Wc : ℤ) - 2 - r := by
    intro k' hk' j; rw [Finset.mem_singleton.1 hk']; exact hk j
  have hKs0 : ∀ k' ∈ ({k} : Finset ZP), ∀ j, 1 ≤ k' j ∧ k' j ≤ (Wc : ℤ) - 2 := fun k' h j => by
    have := hKs k' h j; have := Nat.zero_le r; omega
  have hs : cellSet N T.o₁ {k} = {cellAt N T.o₁ k} := by simp [cellSet]
  have hs' : cellSet N T.o₂ {k} = {cellAt N T.o₂ k} := by simp [cellSet]
  unfold Zcell
  rw [Gauss.Z_single volume, Gauss.Z_single volume]
  rw [← hs, ← hs']
  let e := ownEquiv N R Wc hN T.ch T.o₁ T.o₂ T.lab₁ T.lab₂ T.hlm T.hl₁ T.hl₂ {k} hKs0
  rw [← Gauss.integral_transport volume e (fun y => Real.exp (-((1 / 2) *
    Gauss.wAo (ownerOf N T.lab₂ hN T.ch.hd₂) (aBlock Lg R m T.U₂ N T.lab₂ r hN T.ch.hd₂ T.hl₂) (cellSet N T.o₂ {k}) y)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [wA_transfer Lg N R Wc r hN T.ch m T.U₁ T.U₂ T.o₁ T.o₂ T.hU T.lab₁ T.lab₂ T.hlm T.hl₁ T.hl₂ T.hr₁ T.hr₂
      {k} hKs (fun k _ => T.hcoer₁ _) (fun k _ => T.hcoer₂ _) z]

end tr
end Blk
end Lat3
end UVLean
