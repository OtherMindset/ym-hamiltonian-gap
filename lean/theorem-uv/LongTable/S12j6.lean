/- Reply 29, T4/T5: the links owned by a set of chart cells on two tori are in bijection, and the zero extensions of
matching fields match.  No `sorry`. -/
import LongTable.S12j5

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
variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

section one
variable (lab : Cube.CS n' N → ℝ) (o : Cube.CS n' N) (Wc : ℕ) (K : Finset ZP)

/-- value of the zero extension at a chart link -/
theorem field_val (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab)
    (hs : ∀ j, Wc + 2 ≤ n' j / N) (hK : ∀ k ∈ K, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2)
    (z : {x : Fr N n' // Gauss.inAo (ownerOf N lab hN hd) (cellSet N o K) x = true} → Lg.𝔤)
    (q : ZP × Fin 3) (hq : ∀ j, 0 ≤ q.1 j ∧ q.1 j ≤ (N : ℤ) * Wc) :
    extZ Lg N (Gauss.extAo (ownerOf N lab hN hd) (cellSet N o K) z) (lk N o q.1 q.2) =
      if h : QP N lab o Wc K q then z (ownedEquiv N lab o Wc K hN hd hlab hs hK ⟨q, h⟩) else 0 := by
  by_cases h : QP N lab o Wc K q
  · rw [dif_pos h]
    have hf : isFree N (lk N o q.1 q.2) := (Classical.choose_spec h.2).2.1
    have hin : Gauss.inAo (ownerOf N lab hN hd) (cellSet N o K) ⟨lk N o q.1 q.2, hf⟩ = true := by
      simp only [Gauss.inAo, decide_eq_true_eq]
      exact (mem_owned N lab o K hN hd hlab ⟨_, hf⟩).2 h.2
    simp only [extZ, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hf, Gauss.extAo, dif_pos hin]
    rfl
  · rw [dif_neg h]
    simp only [extZ, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hf : isFree N (lk N o q.1 q.2)
    · rw [dif_pos hf]
      have hin : ¬ Gauss.inAo (ownerOf N lab hN hd) (cellSet N o K) ⟨lk N o q.1 q.2, hf⟩ = true := by
        intro hin
        simp only [Gauss.inAo, decide_eq_true_eq] at hin
        exact h ⟨hq, (mem_owned N lab o K hN hd hlab ⟨_, hf⟩).1 hin⟩
      simp [Gauss.extAo, hin]
    · rw [dif_neg hf]

end one

section two
variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] [∀ i, NeZero (n₁ i / N)]
  [∀ i, NeZero (n₂ i / N)]
  (R Wc : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂) (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
  (lab₁ : Cube.CS n₁ N → ℝ) (lab₂ : Cube.CS n₂ N → ℝ) (hlm : LabMatch N Wc o₁ o₂ lab₁ lab₂)
  (hl₁ : Function.Injective lab₁) (hl₂ : Function.Injective lab₂) (K : Finset ZP)
  (hK : ∀ k ∈ K, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2)

include ch hlm hK in
theorem QP_iff (q : ZP × Fin 3) : QP N lab₁ o₁ Wc K q ↔ QP N lab₂ o₂ Wc K q := by
  unfold QP
  refine and_congr_right fun hq => ?_
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, (Own_chart N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm k (fun j => ⟨by have := hK k hk j; omega, by have := hK k hk j; omega⟩) q.1 q.2 hq).1 h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, (Own_chart N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm k (fun j => ⟨by have := hK k hk j; omega, by have := hK k hk j; omega⟩) q.1 q.2 hq).2 h⟩

/-- the bijection of the links owned by the cells of `K` -/
noncomputable def ownEquiv :
    {x : Fr N n₁ // Gauss.inAo (ownerOf N lab₁ hN ch.hd₁) (cellSet N o₁ K) x = true} ≃
    {x : Fr N n₂ // Gauss.inAo (ownerOf N lab₂ hN ch.hd₂) (cellSet N o₂ K) x = true} :=
  (ownedEquiv N lab₁ o₁ Wc K hN ch.hd₁ hl₁ ch.hs₁ hK).symm.trans
    ((Equiv.subtypeEquivRight (QP_iff N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm K hK)).trans
      (ownedEquiv N lab₂ o₂ Wc K hN ch.hd₂ hl₂ ch.hs₂ hK))

theorem ownEquiv_symm_apply (q : ZP × Fin 3) (h : QP N lab₁ o₁ Wc K q) (h' : QP N lab₂ o₂ Wc K q) :
    (ownEquiv N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm hl₁ hl₂ K hK).symm
        (ownedEquiv N lab₂ o₂ Wc K hN ch.hd₂ hl₂ ch.hs₂ hK ⟨q, h'⟩) =
      ownedEquiv N lab₁ o₁ Wc K hN ch.hd₁ hl₁ ch.hs₁ hK ⟨q, h⟩ := by
  simp [ownEquiv]
  rfl

/-- the zero extensions of matching fields match on the chart cube -/
theorem field_match (z : {x : Fr N n₁ // Gauss.inAo (ownerOf N lab₁ hN ch.hd₁) (cellSet N o₁ K) x = true} → Lg.𝔤) :
    Ext.MatchLink Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂)
      (extZ Lg N (Gauss.extAo (ownerOf N lab₁ hN ch.hd₁) (cellSet N o₁ K) z))
      (extZ Lg N (Gauss.extAo (ownerOf N lab₂ hN ch.hd₂) (cellSet N o₂ K)
        (fun b => z ((ownEquiv N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm hl₁ hl₂ K hK).symm b)))) := by
  intro p μ hp
  have hq : ∀ j, 0 ≤ (p, μ).1 j ∧ (p, μ).1 j ≤ (N : ℤ) * Wc := fun j => by
    have := hp.1 j; push_cast at this; exact this
  have e1 := field_val Lg N lab₁ o₁ Wc K hN ch.hd₁ hl₁ ch.hs₁ hK (z) (p, μ) hq
  have e2 := field_val Lg N lab₂ o₂ Wc K hN ch.hd₂ hl₂ ch.hs₂ hK
    (fun b => z ((ownEquiv N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm hl₁ hl₂ K hK).symm b)) (p, μ) hq
  change extZ Lg N _ (lk N o₁ p μ) = extZ Lg N _ (lk N o₂ p μ)
  have e1' : extZ Lg N (Gauss.extAo (ownerOf N lab₁ hN ch.hd₁) (cellSet N o₁ K) z) (lk N o₁ (p, μ).1 (p, μ).2) = _ := e1
  rw [e1', e2]
  by_cases h : QP N lab₁ o₁ Wc K (p, μ)
  · have h' := (QP_iff N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm K hK _).1 h
    rw [dif_pos h, dif_pos h']
    rw [ownEquiv_symm_apply N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm hl₁ hl₂ K hK _ h h']
  · have h' : ¬ QP N lab₂ o₂ Wc K (p, μ) := fun hh => h ((QP_iff N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm K hK _).2 hh)
    rw [dif_neg h, dif_neg h']

end two

end Blk
end Lat3
end UVLean
