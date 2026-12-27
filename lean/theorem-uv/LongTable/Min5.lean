/- Reply 18, Lemma 6.6: existence of a minimiser (finite dimension).  No `sorry`. -/
import LongTable.Min4

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- the link fields with zero coarse sums on the cells of `Y` -/
def Kmod {n : Lat3.Tor} (N : ℕ) (Y : Finset (CS n N)) : Submodule ℝ (Lat3.Link n → ℝ) where
  carrier := {B | ∀ c ∈ Y, ∀ μ s, s ∈ Vf N → (∀ j, j ≠ μ → s j = 0 ∨ s j = N) →
      ∑ k ∈ Finset.range N, B (iota N c (Function.update s μ (k : ℤ)), μ) = 0}
  add_mem' := by
    intro A B hA hB c hc μ s hs hcor
    simp only [Pi.add_apply, Finset.sum_add_distrib, hA c hc μ s hs hcor, hB c hc μ s hs hcor, add_zero]
  zero_mem' := by intro c hc μ s hs hcor; simp
  smul_mem' := by
    intro t A hA c hc μ s hs hcor
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA c hc μ s hs hcor, mul_zero]

/-- restriction of the curl to `P` as a linear map -/
def Phi {n : Lat3.Tor} (P : Finset (Lat3.Site n × Fin 3)) : (Lat3.Link n → ℝ) →ₗ[ℝ] ((Lat3.Site n × Fin 3) → ℝ) where
  toFun A := fun u => if u ∈ P then dT A u else 0
  map_add' := by
    intro A B; funext u; by_cases hu : u ∈ P <;> simp [hu, dT] <;> ring
  map_smul' := by
    intro t A; funext u; by_cases hu : u ∈ P <;> simp [hu, dT] <;> ring

theorem Phi_apply {n : Lat3.Tor} (P : Finset (Lat3.Site n × Fin 3)) (A : Lat3.Link n → ℝ) (u : Lat3.Site n × Fin 3) :
    Phi P A u = if u ∈ P then dT A u else 0 := rfl

theorem exists_min {n : Lat3.Tor} [∀ i, NeZero (n i)] {N : ℕ} (Y : Finset (CS n N))
    (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ) (κ : ℝ) (hκ : 1 ≤ κ)
    (hlow : ∀ F, κ⁻¹ * dotP (plaqsY N Y) F F ≤ dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F))
    (a : CS n N × Fin 3 → ℝ) (A0 : Lat3.Link n → ℝ) (h0 : Feas N Y a A0) :
    ∃ Ab, Feas N Y a Ab ∧ ∀ A, Feas N Y a A → qf N Y m Ab ≤ qf N Y m A := by
  set P := plaqsY N Y with hP
  have hκ0 : 0 < κ := by linarith
  set Q : ((Lat3.Site n × Fin 3) → ℝ) → ℝ := fun F => dotP P F (mulP P m F) with hQ
  have hQc : Continuous Q := by
    simp only [hQ, dotP, mulP]
    fun_prop
  have hQq : ∀ A, Q (Phi P A) = qf N Y m A := by
    intro A
    simp only [hQ, qf, dotP, mulP]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [Phi_apply, if_pos hu]
    congr 1
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [Phi_apply, if_pos hv]
  -- the set of attainable curls
  set S : Set ((Lat3.Site n × Fin 3) → ℝ) := {F | ∃ A, Feas N Y a A ∧ Phi P A = F} with hS
  have hSeq : S = (fun F => Phi P A0 + F) '' ((Kmod N Y).map (Phi P) : Set _) := by
    ext F
    constructor
    · rintro ⟨A, hA, rfl⟩
      refine ⟨Phi P (fun l => A l - A0 l), ⟨fun l => A l - A0 l, (feas_sub hA h0).1, rfl⟩, ?_⟩
      show Phi P A0 + Phi P (fun l => A l - A0 l) = Phi P A
      rw [← map_add]; congr 1; funext l; simp
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      refine ⟨fun l => A0 l + 1 * B l, feas_add_adm h0 ⟨hB, fun c hc hcS => absurd hc hcS⟩ 1, ?_⟩
      have : (fun l => A0 l + 1 * B l) = A0 + B := by funext l; simp
      rw [this, map_add]
  have hSclosed : IsClosed S := by
    rw [hSeq]
    have : IsClosed ((Kmod N Y).map (Phi P) : Set ((Lat3.Site n × Fin 3) → ℝ)) :=
      Submodule.closed_of_finiteDimensional _
    exact (Homeomorph.addLeft (Phi P A0)).isClosed_image.mpr this
  set Q0 := Q (Phi P A0) with hQ0
  set T : Set ((Lat3.Site n × Fin 3) → ℝ) := S ∩ {F | Q F ≤ Q0} with hT
  have hTne : (Phi P A0) ∈ T := ⟨⟨A0, h0, rfl⟩, show Q (Phi P A0) ≤ Q0 from le_refl _⟩
  have hTcl : IsClosed T := hSclosed.inter (isClosed_le hQc continuous_const)
  have hTb : Bornology.IsBounded T := by
    refine (Metric.isBounded_closedBall (x := (0 : (Lat3.Site n × Fin 3) → ℝ)) (r := Real.sqrt (κ * |Q0|))).subset ?_
    intro F hF
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro u
    rw [Real.norm_eq_abs]
    by_cases hu : u ∈ P
    · have h1 : dotP P F F ≤ κ * Q F := by
        have := hlow F
        have h6 : κ * (κ⁻¹ * dotP P F F) ≤ κ * Q F := mul_le_mul_of_nonneg_left this hκ0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hκ0.ne', one_mul] at h6
      have h2 : F u ^ 2 ≤ dotP P F F := by
        unfold dotP
        have := Finset.single_le_sum (f := fun v => F v * F v) (fun v _ => mul_self_nonneg _) hu
        simpa [sq] using this
      have h3 : F u ^ 2 ≤ κ * |Q0| := by
        have : Q F ≤ |Q0| := hF.2.trans (le_abs_self _)
        nlinarith
      exact Real.abs_le_sqrt h3
    · have : F u = 0 := by
        obtain ⟨A, _, rfl⟩ := hF.1
        rw [Phi_apply, if_neg hu]
      rw [this]; simp only [abs_zero]; exact Real.sqrt_nonneg _
  have hTc : IsCompact T := Metric.isCompact_of_isClosed_isBounded hTcl hTb
  obtain ⟨F0, hF0T, hF0min⟩ := hTc.exists_isMinOn ⟨_, hTne⟩ hQc.continuousOn
  obtain ⟨Ab, hAb, hAbF⟩ := hF0T.1
  refine ⟨Ab, hAb, fun A hA => ?_⟩
  rw [← hQq, ← hQq, hAbF]
  by_cases hle : Q (Phi P A) ≤ Q0
  · exact hF0min ⟨⟨A, hA, rfl⟩, hle⟩
  · exact (hF0T.2.trans (not_le.mp hle).le)

end
end Cube
end UVLean
