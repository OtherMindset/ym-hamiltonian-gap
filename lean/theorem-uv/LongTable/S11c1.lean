/- Reply 24, job B1 step 3 (part 1): a bounded linear functional factoring through a linear map is
represented by a vector of the same norm. No `sorry`. -/
import Mathlib

namespace UVLean
namespace Lat3
namespace Blk

theorem riesz_range {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (φ : E →ₗ[ℝ] ℝ) (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |φ x| ≤ K * ‖A x‖) :
    ∃ σ : F, ‖σ‖ ≤ K ∧ ∀ x, φ x = inner ℝ σ (A x) := by
  have hker : LinearMap.ker A ≤ LinearMap.ker φ := by
    intro x hx
    have := hb x
    rw [LinearMap.mem_ker.mp hx] at this
    simp at this
    exact LinearMap.mem_ker.mpr this
  let ψ0 : (E ⧸ LinearMap.ker A) →ₗ[ℝ] ℝ := (LinearMap.ker A).liftQ φ hker
  let ψ : LinearMap.range A →ₗ[ℝ] ℝ := ψ0.comp (A.quotKerEquivRange.symm : LinearMap.range A →ₗ[ℝ] _)
  have hψ : ∀ x, ψ ⟨A x, LinearMap.mem_range_self A x⟩ = φ x := by
    intro x
    have : (A.quotKerEquivRange.symm ⟨A x, LinearMap.mem_range_self A x⟩) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    show ψ0 (A.quotKerEquivRange.symm ⟨A x, LinearMap.mem_range_self A x⟩) = φ x
    rw [this]; rfl
  let ψc : LinearMap.range A →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ψ
  set w : LinearMap.range A := (InnerProductSpace.toDual ℝ (LinearMap.range A)).symm ψc with hw
  have hwψ : ∀ v : LinearMap.range A, inner ℝ w v = ψ v := fun v => by
    rw [hw, InnerProductSpace.toDual_symm_apply]; rfl
  have hrep : ∀ x, φ x = inner ℝ (w : F) (A x) := fun x => by
    rw [← hψ x]
    have := hwψ ⟨A x, LinearMap.mem_range_self A x⟩
    rw [this.symm]; rfl
  refine ⟨(w : F), ?_, hrep⟩
  obtain ⟨x0, hx0⟩ := w.2
  have h1 : inner ℝ (w : F) (w : F) = φ x0 := by
    rw [hrep x0, hx0]
  have h2 : ‖(w : F)‖ ^ 2 ≤ K * ‖(w : F)‖ := by
    rw [← real_inner_self_eq_norm_sq, h1]
    have := hb x0
    rw [hx0] at this
    exact (le_abs_self _).trans this
  by_cases h0 : ‖(w : F)‖ = 0
  · rw [h0]; exact hK
  · have hp : 0 < ‖(w : F)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

end Blk
end Lat3
end UVLean
