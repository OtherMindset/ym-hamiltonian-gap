/- Reply 29, T1: `ownVec` and `Sc` on two tori. No `sorry`. -/
import LongTable.S12i6

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (N : ℕ) [∀ i, NeZero (n₁ i / N)]
  [∀ i, NeZero (n₂ i / N)]

theorem ownVec_push (R Wc : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂) (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (lab₁ : Cube.CS n₁ N → ℝ) (lab₂ : Cube.CS n₂ N → ℝ) (hlm : LabMatch N Wc o₁ o₂ lab₁ lab₂)
    (k : ZP) (hk : IdxBox Wc k) (ζ : Link n₁ → Lg.𝔤) :
    ownVec Lg N lab₂ (cellAt N o₂ k) (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ζ) =
      Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) (ownVec Lg N lab₁ (cellAt N o₁ k) ζ) := by
  have hW2 := W_lt N Wc hN ch.hd₂ ch.hs₂
  funext l
  by_cases h : ∃ q : ZP × Fin 3, InCube ((N * Wc : ℕ) : ℤ) q.1 q.2 ∧ (cellRoot N o₂ + dsp n₂ q.1, q.2) = l
  · obtain ⟨⟨q, μ⟩, hq, rfl⟩ := h
    have hq' : ∀ j, 0 ≤ q j ∧ q j ≤ (N : ℤ) * Wc := fun j => by
      have := hq.1 j; push_cast at this; exact this
    rw [Ext.push_apply Lg _ hW2 _ _ _ q μ hq]
    unfold ownVec
    rw [Ext.push_apply Lg _ hW2 _ _ _ q μ hq]
    have := Own_chart N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm k hk q μ hq'
    by_cases ho : Own N lab₁ (cellAt N o₁ k) (cellRoot N o₁ + dsp n₁ q, μ)
    · simp [ho, this.1 ho]
    · simp [ho, mt this.2 ho]
  · unfold ownVec
    rw [Ext.push_zero Lg _ _ _ _ l h, Ext.push_zero Lg _ _ _ _ l h]
    simp

/-- index set of `S_c` -/
noncomputable def ScIdx (lab' : ZP → ℝ) (r : ℕ) (k0 : ZP) : Finset ZP :=
  (Fintype.piFinset (fun j : Fin 3 => Finset.Icc (k0 j - r) (k0 j + r))).filter fun k => lab' k0 < lab' k

section one
variable {n' : Tor} [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)]

theorem Sc_eq (r : ℕ) (hr : ∀ j, r ≤ (n' j / N) / 2) (o : Cube.CS n' N) (lab : Cube.CS n' N → ℝ) (k0 : ZP) :
    Sc N lab r (cellAt N o k0) = cellSet N o (ScIdx (fun k => lab (cellAt N o k)) r k0) := by
  ext c'
  simp only [Sc, Finset.mem_filter, mem_Ball, cellSet, Finset.mem_image, ScIdx, Fintype.mem_piFinset, Finset.mem_Icc]
  have key : ∀ c' : Cube.CS n' N, cellAt N o (fun j => k0 j + ((c' j - cellAt N o k0 j).valMinAbs : ℤ)) = c' := by
    intro c'
    funext j
    have h := ZMod.coe_valMinAbs (c' j - cellAt N o k0 j)
    simp only [cellAt] at h ⊢
    rw [Int.cast_add, ← add_assoc, h]; ring
  constructor
  · rintro ⟨hc, hl⟩
    refine ⟨fun j => k0 j + ((c' j - cellAt N o k0 j).valMinAbs : ℤ), ⟨fun j => ?_, ?_⟩, key c'⟩
    · have h1 : Cube.cd (n' j / N) (c' j - cellAt N o k0 j) ≤ r := by
        have := Finset.le_sup (f := fun j => Cube.cd (n' j / N) (c' j - cellAt N o k0 j)) (Finset.mem_univ j)
        exact this.trans hc
      have h2 : ((c' j - cellAt N o k0 j).valMinAbs).natAbs ≤ r := h1
      dsimp only
      constructor <;> omega
    · rw [key c']; exact hl
  · rintro ⟨k', ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, h2⟩
    rw [cdc_cellAt N o k' k0 (fun j => by have := h1 j; have := hr j; omega)]
    refine Finset.sup_le fun j _ => ?_
    have := h1 j; omega

end one

end Blk
end Lat3
end UVLean
