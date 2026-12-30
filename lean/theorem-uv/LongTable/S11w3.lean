/- Reply 26, job G2: comparability passes to the minimised forms. No `sorry`. -/
import LongTable.S11w2

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [FiniteDimensional ℝ E₂]
variable (𝔥₁ 𝔥₂ : (E₁ × E₂) →ₗ[ℝ] (E₁ × E₂) →ₗ[ℝ] ℝ) (ξ₁ ξ₂ : E₁ →ₗ[ℝ] E₂)

theorem Hmin_le (hs : ∀ x y, 𝔥₁ x y = 𝔥₁ y x) (hst : ∀ ζ η, 𝔥₁ (ζ, ξ₁ ζ) (0, η) = 0)
    (hP : ∀ y, 0 ≤ qf 𝔥₁ y) (ζ : E₁) (ξ : E₂) : Hmin 𝔥₁ ξ₁ ζ ≤ qf 𝔥₁ (ζ, ξ) := by
  rw [H_split 𝔥₁ ξ₁ hs hst ζ ξ]
  linarith [hP (0, ξ - ξ₁ ζ)]

/-- **G2** -/
theorem G2 {δ : ℝ} (hδ : δ < 1)
    (hs₁ : ∀ x y, 𝔥₁ x y = 𝔥₁ y x) (hs₂ : ∀ x y, 𝔥₂ x y = 𝔥₂ y x)
    (hst₁ : ∀ ζ η, 𝔥₁ (ζ, ξ₁ ζ) (0, η) = 0) (hst₂ : ∀ ζ η, 𝔥₂ (ζ, ξ₂ ζ) (0, η) = 0)
    (hP₁ : ∀ y, 0 ≤ qf 𝔥₁ y) (hP₂ : ∀ y, 0 ≤ qf 𝔥₂ y)
    (hle : ∀ x, (1 - δ) * qf 𝔥₁ x ≤ qf 𝔥₂ x) (hge : ∀ x, qf 𝔥₂ x ≤ (1 - δ)⁻¹ * qf 𝔥₁ x) (ζ : E₁) :
    (1 - δ) * Hmin 𝔥₁ ξ₁ ζ ≤ Hmin 𝔥₂ ξ₂ ζ ∧ Hmin 𝔥₂ ξ₂ ζ ≤ (1 - δ)⁻¹ * Hmin 𝔥₁ ξ₁ ζ := by
  have h0 : 0 < 1 - δ := by linarith
  constructor
  · -- `H₁^E ≤ H₁(ζ,ξ₂ζ) ≤ (1-δ)⁻¹ H₂(ζ,ξ₂ζ)`
    have a := Hmin_le 𝔥₁ ξ₁ hs₁ hst₁ hP₁ ζ (ξ₂ ζ)
    have b := hle (ζ, ξ₂ ζ)
    have : qf 𝔥₂ (ζ, ξ₂ ζ) = Hmin 𝔥₂ ξ₂ ζ := rfl
    rw [this] at b
    nlinarith [mul_le_mul_of_nonneg_left a h0.le]
  · have a := Hmin_le 𝔥₂ ξ₂ hs₂ hst₂ hP₂ ζ (ξ₁ ζ)
    have b := hge (ζ, ξ₁ ζ)
    have : qf 𝔥₁ (ζ, ξ₁ ζ) = Hmin 𝔥₁ ξ₁ ζ := rfl
    rw [this] at b
    exact a.trans b

end Gauss
end UVLean
