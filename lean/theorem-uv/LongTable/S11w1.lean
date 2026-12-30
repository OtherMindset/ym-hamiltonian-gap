/- Reply 26, job G1: marginal of a Gaussian law. `X = E₁ × E₂`, `H` positive definite on `X`, `ξ*` the linear
minimiser in the second variable (stationarity visible), `H^E(ζ) = H(ζ, ξ*ζ)`. Then the marginal of `γ_H`
on `E₁` is `γ_{H^E}`. No `sorry`. -/
import LongTable.S11v7

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [FiniteDimensional ℝ E₂] (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure] (μ₂ : Measure E₂) [μ₂.IsAddHaarMeasure]
variable (𝔥 : (E₁ × E₂) →ₗ[ℝ] (E₁ × E₂) →ₗ[ℝ] ℝ) (ξs : E₁ →ₗ[ℝ] E₂)

/-- the form `H^E` -/
theorem cont_diag_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Continuous (fun x => B x x) := by
  let B1 : E →ₗ[ℝ] (E →L[ℝ] ℝ) := (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ B
  let B2 : E →L[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap B1
  have h := B2.continuous₂
  exact h.comp (continuous_id.prodMk continuous_id)

noncomputable def Hmin (ζ : E₁) : ℝ := qf 𝔥 (ζ, ξs ζ)

theorem H_split (hs : ∀ x y, 𝔥 x y = 𝔥 y x) (hst : ∀ ζ η, 𝔥 (ζ, ξs ζ) (0, η) = 0) (ζ : E₁) (ξ : E₂) :
    qf 𝔥 (ζ, ξ) = Hmin 𝔥 ξs ζ + qf 𝔥 (0, ξ - ξs ζ) := by
  have e : ((ζ, ξ) : E₁ × E₂) = (ζ, ξs ζ) + (0, ξ - ξs ζ) := by ext <;> simp
  unfold qf Hmin
  rw [e]
  simp only [map_add, LinearMap.add_apply]
  rw [hst ζ (ξ - ξs ζ), hs (0, ξ - ξs ζ) (ζ, ξs ζ), hst ζ (ξ - ξs ζ)]
  simp only [qf]; ring


theorem PD_Hmin (hs : ∀ x y, 𝔥 x y = 𝔥 y x) (hpd : PD (qf 𝔥)) : PD (Hmin 𝔥 ξs) := by
  let L : E₁ →ₗ[ℝ] (E₁ × E₂) := LinearMap.prod LinearMap.id ξs
  have hH : Hmin 𝔥 ξs = fun ζ => 𝔥 (L ζ) (L ζ) := rfl
  refine ⟨?_, fun k x => ?_, ?_⟩
  · rw [hH]; exact cont_diag_gen ((𝔥).compl₁₂ L L)
  · simp only [hH, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  · obtain ⟨l, hl, hlow⟩ := hpd.low
    refine ⟨l, hl, fun ζ => ?_⟩
    have := hlow (ζ, ξs ζ)
    have h2 : ‖ζ‖ ≤ ‖((ζ, ξs ζ) : E₁ × E₂)‖ := by simp [Prod.norm_def]
    have h3 : ‖ζ‖ ^ 2 ≤ ‖((ζ, ξs ζ) : E₁ × E₂)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    show l * ‖ζ‖ ^ 2 ≤ qf 𝔥 (ζ, ξs ζ)
    nlinarith

theorem PD_snd (hpd : PD (qf 𝔥)) : PD (fun η : E₂ => qf 𝔥 ((0 : E₁), η)) := by
  let L : E₂ →ₗ[ℝ] (E₁ × E₂) := LinearMap.inr ℝ E₁ E₂
  have hH : (fun η : E₂ => qf 𝔥 ((0 : E₁), η)) = fun η => 𝔥 (L η) (L η) := rfl
  refine ⟨?_, fun k x => ?_, ?_⟩
  · rw [hH]; exact cont_diag_gen ((𝔥).compl₁₂ L L)
  · show qf 𝔥 ((0 : E₁), k • x) = k ^ 2 * qf 𝔥 ((0 : E₁), x)
    have : ((0 : E₁), k • x) = k • ((0 : E₁), x) := by simp
    rw [this]; simp only [qf, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  · obtain ⟨l, hl, hlow⟩ := hpd.low
    refine ⟨l, hl, fun η => ?_⟩
    have := hlow (0, η)
    have h2 : ‖((0, η) : E₁ × E₂)‖ = ‖η‖ := by simp [Prod.norm_def]
    rw [h2] at this
    exact this

end Gauss
end UVLean
