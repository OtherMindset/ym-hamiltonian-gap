/- Reply 29, T3 (part 1): push-forward of link fields between two chart cubes, and transfer of stationarity.
No `sorry`. -/
import LongTable.S12g4

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)]

open Classical in
/-- `ι_*`: transport a link field from the chart cube based at `x₁` to the one based at `x₂`; zero elsewhere -/
noncomputable def push (W : ℕ) (x₁ : Site n₁) (x₂ : Site n₂) (a : Link n₁ → Lg.𝔤) : Link n₂ → Lg.𝔤 :=
  fun l => if h : ∃ q : ZP × Fin 3, InCube (W : ℤ) q.1 q.2 ∧ (x₂ + dsp n₂ q.1, q.2) = l then
    a (x₁ + dsp n₁ h.choose.1, h.choose.2) else 0

theorem InCube_pt {W : ℤ} {p : ZP} {μ : Fin 3} (h : InCube W p μ) : ∀ i, 0 ≤ p i ∧ p i ≤ W := h.1

theorem push_apply (W : ℕ) (hW2 : ∀ i, W < n₂ i) (x₁ : Site n₁) (x₂ : Site n₂) (a : Link n₁ → Lg.𝔤)
    (p : ZP) (μ : Fin 3) (hp : InCube (W : ℤ) p μ) :
    push Lg W x₁ x₂ a (x₂ + dsp n₂ p, μ) = a (x₁ + dsp n₁ p, μ) := by
  classical
  have h : ∃ q : ZP × Fin 3, InCube (W : ℤ) q.1 q.2 ∧ (x₂ + dsp n₂ q.1, q.2) = (x₂ + dsp n₂ p, μ) := ⟨(p, μ), hp, rfl⟩
  unfold push
  rw [dif_pos h]
  have hs := h.choose_spec
  have e1 : h.choose.1 = p := chart_inj x₂ W hW2 (InCube_pt hs.1) (InCube_pt hp) (by
    have := congrArg Prod.fst hs.2; simpa using this)
  have e2 : h.choose.2 = μ := by have := congrArg Prod.snd hs.2; simpa using this
  rw [e1, e2]

theorem push_zero (W : ℕ) (x₁ : Site n₁) (x₂ : Site n₂) (a : Link n₁ → Lg.𝔤) (l : Link n₂)
    (hl : ¬ ∃ q : ZP × Fin 3, InCube (W : ℤ) q.1 q.2 ∧ (x₂ + dsp n₂ q.1, q.2) = l) :
    push Lg W x₁ x₂ a l = 0 := by
  classical
  unfold push; rw [dif_neg hl]

theorem push_match (W : ℕ) (hW2 : ∀ i, W < n₂ i) (x₁ : Site n₁) (x₂ : Site n₂) (a : Link n₁ → Lg.𝔤) :
    MatchLink Lg W x₁ x₂ a (push Lg W x₁ x₂ a) := fun p μ hp => (push_apply Lg W hW2 x₁ x₂ a p μ hp).symm

theorem push_supp (R W : ℕ) (hW1 : ∀ i, W < n₁ i) (hW2 : ∀ i, W < n₂ i) (x₁ : Site n₁) (x₂ : Site n₂)
    (a : Link n₁ → Lg.𝔤) (ha : SuppBox Lg R W x₁ a) : SuppBox Lg R W x₂ (push Lg W x₁ x₂ a) := by
  classical
  intro z μ hne
  by_cases h : ∃ q : ZP × Fin 3, InCube (W : ℤ) q.1 q.2 ∧ (x₂ + dsp n₂ q.1, q.2) = (z, μ)
  · have hs := h.choose_spec
    have hz : push Lg W x₁ x₂ a (z, μ) = a (x₁ + dsp n₁ h.choose.1, h.choose.2) := by
      unfold push; rw [dif_pos h]
    rw [hz] at hne
    obtain ⟨q, hq, hzq⟩ := ha _ _ hne
    have e : h.choose.1 = q := chart_inj x₁ W hW1 (InCube_pt hs.1)
      (fun i => ⟨by linarith [(hq i).1, (Nat.cast_nonneg R : (0:ℤ) ≤ R)], by linarith [(hq i).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]⟩) hzq
    refine ⟨q, hq, ?_⟩
    have := congrArg Prod.fst hs.2
    simp only at this
    rw [← this, e]
  · exact absurd (push_zero Lg W x₁ x₂ a (z, μ) h) hne

theorem push_push (R W : ℕ) (hW1 : ∀ i, W < n₁ i) (hW2 : ∀ i, W < n₂ i) (x₁ : Site n₁) (x₂ : Site n₂)
    (b : Link n₂ → Lg.𝔤) (hb : SuppBox Lg R W x₂ b) :
    push Lg W x₂ x₁ (push Lg W x₁ x₂ (push Lg W x₂ x₁ b)) = push Lg W x₂ x₁ b ∧
    push Lg W x₁ x₂ (push Lg W x₂ x₁ b) = b := by
  classical
  have key : push Lg W x₁ x₂ (push Lg W x₂ x₁ b) = b := by
    funext l
    by_cases h : ∃ q : ZP × Fin 3, InCube (W : ℤ) q.1 q.2 ∧ (x₂ + dsp n₂ q.1, q.2) = l
    · obtain ⟨⟨p, μ⟩, hp, rfl⟩ := h
      rw [push_apply Lg W hW2 _ _ _ p μ hp, push_apply Lg W hW1 _ _ _ p μ hp]
    · rw [push_zero Lg W _ _ _ l h]
      by_contra hne
      have hne' : b (l.1, l.2) ≠ 0 := by simpa using Ne.symm hne
      obtain ⟨q, hq, hzq⟩ := hb l.1 l.2 hne'
      apply h
      refine ⟨(q, l.2), ⟨fun i => ⟨by linarith [(hq i).1, (Nat.cast_nonneg R : (0:ℤ) ≤ R)], by linarith [(hq i).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]⟩, by linarith [(hq l.2).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]⟩, ?_⟩
      rw [← hzq]
  exact ⟨by rw [key], key⟩

variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)

/-- **T3 (stationarity transfers).** -/
theorem stat_transfer (W : ℕ) (hW1 : ∀ i, W < n₁ i) (hW2 : ∀ i, W < n₂ i)
    (g : ℝ) (x₁ : Site n₁) (x₂ : Site n₂) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (a : Link n₁ → Lg.𝔤) (ha : SuppBox Lg R W x₁ a)
    (hstat : ∀ y : Link n₁ → Lg.𝔤, SuppBox Lg R W x₁ y → Hb Lg R m U₁ a y + lb Lg R m g U₁ y = 0)
    (y₂ : Link n₂ → Lg.𝔤) (hy₂ : SuppBox Lg R W x₂ y₂) :
    Hb Lg R m U₂ (push Lg W x₁ x₂ a) y₂ + lb Lg R m g U₂ y₂ = 0 := by
  have hy₁ : SuppBox Lg R W x₁ (push Lg W x₂ x₁ y₂) := push_supp Lg R W hW2 hW1 x₂ x₁ y₂ hy₂
  have e := (push_push Lg R W hW1 hW2 x₁ x₂ y₂ hy₂).2
  have hm : MatchLink Lg W x₁ x₂ (push Lg W x₂ x₁ y₂) y₂ := by
    have := push_match Lg W hW2 x₁ x₂ (push Lg W x₂ x₁ y₂); rwa [e] at this
  have h1 := Hb_transfer Lg R m W hW1 hW2 x₁ x₂ U₁ U₂ hU a (push Lg W x₂ x₁ y₂) (push Lg W x₁ x₂ a) y₂
    ha hy₁ (push_supp Lg R W hW1 hW2 x₁ x₂ a ha) hy₂ (push_match Lg W hW2 x₁ x₂ a) hm
  have h2 := lb_transfer Lg R m W hW1 hW2 g x₁ x₂ U₁ U₂ hU _ _ hy₁ hy₂ hm
  rw [← h1, ← h2]
  exact hstat _ hy₁

end Ext
end Lat3
end UVLean
