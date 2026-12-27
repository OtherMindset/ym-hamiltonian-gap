/- Reply 17, D4 (part 5): the choice of the cell gauges `χ_c` and the priority.  No `sorry`. -/
import LongTable.Glue6

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section
attribute [local instance] Classical.propDecidable

/-- what `lemma63` provides for the cell field `W` and the gauge `χ` -/
def GoodChi (N : ℕ) (W : Fld) (χ : Site → ℝ) : Prop :=
  (∀ s, χ s ≠ 0 → s ∈ Vf N) ∧ (∀ s, OnS N s → χ s = 0) ∧
  SupL N (addG N W χ) ∧ Ener N (addG N W χ) = Ener N W ∧
  (∀ μ s, OnEL N μ s → addG N W χ μ s = 0) ∧
  ∑ μ, nsq (addG N W χ μ) ≤ 200000 * Real.log (2 * N) * (N : ℝ) ^ 2 * Ener N W ∧
  ∀ (α : Fin 3) (σ : Bool), faceF N (addG N W χ) α σ ≤ 100000 * Real.log (2 * N) * N * Ener N W

theorem exists_chi {N : ℕ} (hN : 2 ≤ N) {W : Fld} (hW : SupL N W)
    (hS0 : ∀ μ s, OnEL N μ s → W μ s = 0) :
    ∃ χ : Site → ℝ, ((W = fun _ _ => 0) → χ = fun _ => 0) ∧ GoodChi N W χ := by
  by_cases h0 : W = fun _ _ => 0
  · refine ⟨fun _ => 0, fun _ => rfl, ?_⟩
    have hadd : addG N W (fun _ => 0) = W := by
      funext μ s; simp [addG, Dw]
    have hL : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
    refine ⟨fun s h => absurd rfl h, fun s _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hadd]; exact hW
    · exact Ener_addG _
    · intro μ s hs; rw [hadd]; exact hS0 μ s hs
    · rw [hadd]
      have : ∀ μ : Fin 3, nsq (W μ) = 0 := by intro μ; rw [h0]; simp [nsq]
      simp only [this, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) (by positivity)) (Ener_nonneg _ _)
    · intro α σ
      rw [hadd]
      have : faceF N W α σ = 0 := by rw [h0]; simp [faceF]
      rw [this]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) (by positivity)) (Ener_nonneg _ _)
  · obtain ⟨χ, h1, h2, h3, h4, h5, h6, h7⟩ := lemma63 hN hW hS0
    exact ⟨χ, fun h => absurd h h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem exists_pr {n : Lat3.Tor} {N : ℕ} (Y : Finset (CS n N)) (Z : CS n N → Prop) :
    ∃ pr : CS n N → ℕ, Set.InjOn pr (Y : Set (CS n N)) ∧
      ∀ c ∈ Y, ∀ c' ∈ Y, Z c → ¬ Z c' → pr c < pr c' := by
  set idx : CS n N → ℕ := fun c => if h : c ∈ Y then ((Y.equivFin ⟨c, h⟩ : Fin Y.card) : ℕ) else 0 with hidx
  have hlt : ∀ c ∈ Y, idx c < Y.card := by
    intro c hc; simp only [hidx, dif_pos hc]; exact (Y.equivFin ⟨c, hc⟩).2
  have hinj : ∀ c ∈ Y, ∀ c' ∈ Y, idx c = idx c' → c = c' := by
    intro c hc c' hc' h
    simp only [hidx, dif_pos hc, dif_pos hc'] at h
    have := Y.equivFin.injective (Fin.ext h)
    exact congrArg Subtype.val this
  refine ⟨fun c => if Z c then idx c else Y.card + idx c, ?_, ?_⟩
  · intro c hc c' hc' h
    simp only at h
    by_cases h1 : Z c <;> by_cases h2 : Z c'
    · simp only [if_pos h1, if_pos h2] at h; exact hinj c hc c' hc' h
    · simp only [if_pos h1, if_neg h2] at h; have := hlt c hc; omega
    · simp only [if_neg h1, if_pos h2] at h; have := hlt c' hc'; omega
    · simp only [if_neg h1, if_neg h2] at h; exact hinj c hc c' hc' (by omega)
  · intro c hc c' hc' h1 h2
    simp only [if_pos h1, if_neg h2]
    have := hlt c hc; omega

end
end Cube
end UVLean
