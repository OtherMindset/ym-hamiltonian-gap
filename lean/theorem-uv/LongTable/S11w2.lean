/- Reply 26, job G1 (main): the marginal of `γ_H` on `E₁` is `γ_{H^E}`. No `sorry`. -/
import LongTable.S11w1

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [FiniteDimensional ℝ E₂] (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure] (μ₂ : Measure E₂) [μ₂.IsAddHaarMeasure]
variable (𝔥 : (E₁ × E₂) →ₗ[ℝ] (E₁ × E₂) →ₗ[ℝ] ℝ) (ξs : E₁ →ₗ[ℝ] E₂)

/-- numerator: `∫_X g(x₁) e^{-H/2} = Z₂ ∫ g e^{-H^E/2}` -/
theorem num_marginal (hs : ∀ x y, 𝔥 x y = 𝔥 y x) (hpd : PD (qf 𝔥))
    (hst : ∀ ζ η, 𝔥 (ζ, ξs ζ) (0, η) = 0) {g : E₁ → ℝ} (hg : Measurable g) (hgb : ∀ ζ, |g ζ| ≤ 1) :
    ∫ x, g x.1 * gw (qf 𝔥) x ∂(μ₁.prod μ₂) =
      Zg μ₂ (fun η : E₂ => qf 𝔥 ((0 : E₁), η)) * ∫ ζ, g ζ * gw (Hmin 𝔥 ξs) ζ ∂μ₁ := by
  have hw := gw_integrable (μ₁.prod μ₂) hpd
  have hint : Integrable (fun x : E₁ × E₂ => g x.1 * gw (qf 𝔥) x) (μ₁.prod μ₂) :=
    hw.bdd_mul (c := 1) (hg.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hgb x.1)
  rw [integral_prod _ hint]
  have h1 : ∀ ζ, ∫ ξ, g ζ * gw (qf 𝔥) (ζ, ξ) ∂μ₂ =
      Zg μ₂ (fun η : E₂ => qf 𝔥 ((0 : E₁), η)) * (g ζ * gw (Hmin 𝔥 ξs) ζ) := by
    intro ζ
    have e : ∀ ξ, g ζ * gw (qf 𝔥) (ζ, ξ) =
        (g ζ * gw (Hmin 𝔥 ξs) ζ) * gw (fun η : E₂ => qf 𝔥 ((0 : E₁), η)) (ξ - ξs ζ) := by
      intro ξ
      simp only [gw]
      rw [H_split 𝔥 ξs hs hst ζ ξ]
      have : -(1 / 2 * (Hmin 𝔥 ξs ζ + qf 𝔥 (0, ξ - ξs ζ))) =
          -(1 / 2 * Hmin 𝔥 ξs ζ) + -(1 / 2 * qf 𝔥 (0, ξ - ξs ζ)) := by ring
      rw [this, Real.exp_add]; ring
    simp_rw [e]
    rw [integral_const_mul]
    have := integral_sub_right_eq_self (μ := μ₂)
      (fun η => gw (fun η : E₂ => qf 𝔥 ((0 : E₁), η)) η) (ξs ζ)
    unfold Zg
    rw [this]; ring
  simp_rw [h1]
  rw [integral_const_mul]

theorem Z_marginal (hs : ∀ x y, 𝔥 x y = 𝔥 y x) (hpd : PD (qf 𝔥))
    (hst : ∀ ζ η, 𝔥 (ζ, ξs ζ) (0, η) = 0) :
    Zg (μ₁.prod μ₂) (qf 𝔥) =
      Zg μ₂ (fun η : E₂ => qf 𝔥 ((0 : E₁), η)) * Zg μ₁ (Hmin 𝔥 ξs) := by
  have := num_marginal μ₁ μ₂ 𝔥 ξs hs hpd hst (g := fun _ => 1) measurable_const (fun _ => by simp)
  simpa [Zg] using this

/-- **G1.** -/
theorem G1 (hs : ∀ x y, 𝔥 x y = 𝔥 y x) (hpd : PD (qf 𝔥))
    (hst : ∀ ζ η, 𝔥 (ζ, ξs ζ) (0, η) = 0) {f : E₁ → ℝ} (hf : Measurable f) (hfb : ∀ ζ, |f ζ| ≤ 1) :
    Eav (μ₁.prod μ₂) (qf 𝔥) (fun x => f x.1) = Eav μ₁ (Hmin 𝔥 ξs) f := by
  have hP2 := PD_snd 𝔥 hpd
  have hPm := PD_Hmin 𝔥 ξs hs hpd
  have hZ2 := Zg_pos μ₂ hP2
  have hZm := Zg_pos μ₁ hPm
  have hnum := num_marginal μ₁ μ₂ 𝔥 ξs hs hpd hst hf hfb
  have hZ := Z_marginal μ₁ μ₂ 𝔥 ξs hs hpd hst
  unfold Eav
  have e1 : ∀ x : E₁ × E₂, f x.1 * (gw (qf 𝔥) x / Zg (μ₁.prod μ₂) (qf 𝔥)) =
      (Zg (μ₁.prod μ₂) (qf 𝔥))⁻¹ * (f x.1 * gw (qf 𝔥) x) := fun x => by ring
  have e2 : ∀ ζ : E₁, f ζ * (gw (Hmin 𝔥 ξs) ζ / Zg μ₁ (Hmin 𝔥 ξs)) =
      (Zg μ₁ (Hmin 𝔥 ξs))⁻¹ * (f ζ * gw (Hmin 𝔥 ξs) ζ) := fun ζ => by ring
  simp_rw [e1, e2]
  rw [integral_const_mul, integral_const_mul, hnum, hZ]
  field_simp

end Gauss
end UVLean
