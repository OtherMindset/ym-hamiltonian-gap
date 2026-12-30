/- Reply 25, C4 (abstract, final form). No `sorry`.
`∫ e^{-Φ(y)} F(y) dy = e^{-Φ₀} · Z · E_γ[F∘B] · e^ε`, `|ε| ≤ δ(1+T) + 2·2^{d/2} e^{2Λ+1-T/8}`,
for `det B = 1` and `|Φ(Bζ) - Φ₀ - ½ s(ζ)| ≤ δ(1+s(ζ))`. -/
import LongTable.S11u4

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem integral_comp_det_one (B : E →ₗ[ℝ] E) (hB : LinearMap.det B = 1) (g : E → ℝ) :
    ∫ y, g y ∂μ = ∫ ζ, g (B ζ) ∂μ := by
  have hne : LinearMap.det B ≠ 0 := by rw [hB]; exact one_ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hne
  rw [hB] at hmap
  simp only [inv_one, abs_one, ENNReal.ofReal_one, one_smul] at hmap
  let e : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero B hne
  have hme : MeasurableEmbedding (B : E → E) :=
    (e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding)
  calc ∫ y, g y ∂μ = ∫ y, g y ∂(Measure.map (B : E → E) μ) := by rw [hmap]
    _ = ∫ ζ, g (B ζ) ∂μ := hme.integral_map _
  
theorem Eav_eq {a : E → ℝ} (ha : PD a) (f : E → ℝ) :
    Zg μ a * Eav μ a f = ∫ x, gw a x * f x ∂μ := by
  have hZ := Zg_pos μ ha
  unfold Eav
  have : ∀ x, f x * (gw a x / Zg μ a) = (Zg μ a)⁻¹ * (gw a x * f x) := fun x => by field_simp
  simp_rw [this]
  rw [integral_const_mul]
  field_simp


set_option maxHeartbeats 800000 in
/-- **C4, abstract form** -/
theorem C4_abs {s : E → ℝ} (hs : PD s) (B : E →ₗ[ℝ] E) (hB : LinearMap.det B = 1)
    {Φ F : E → ℝ} (hΦ : Measurable Φ) (hFm : Measurable F) {Φ0 δ Λ T : ℝ}
    (hΛ : 0 ≤ Λ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hT : 0 ≤ T)
    (hF : ∀ x, Real.exp (-Λ) ≤ F x ∧ F x ≤ Real.exp Λ)
    (hρ : ∀ ζ, |Φ (B ζ) - Φ0 - (1 / 2) * s ζ| ≤ δ * (1 + s ζ))
    (hη : (Real.sqrt 2) ^ finrank ℝ E * Real.exp (2 * Λ + 1 - T / 8) ≤ 1 / 2) :
    ∃ ε : ℝ, |ε| ≤ δ * (1 + T) + 2 * ((Real.sqrt 2) ^ finrank ℝ E * Real.exp (2 * Λ + 1 - T / 8)) ∧
      ∫ y, Real.exp (-Φ y) * F y ∂μ =
        Real.exp (-Φ0) * Zg μ s * Eav μ s (fun ζ => F (B ζ)) * Real.exp ε := by
  have hBc : Continuous B := LinearMap.continuous_of_finiteDimensional B
  have hFB : Measurable (fun ζ => F (B ζ)) := hFm.comp hBc.measurable
  set ρ : E → ℝ := fun ζ => Φ0 + (1 / 2) * s ζ - Φ (B ζ) with hρdef
  have hρm : Measurable ρ := by
    have := hs.cont.measurable
    exact (measurable_const.add (measurable_const.mul this)).sub (hΦ.comp hBc.measurable)
  have hρb : ∀ ζ, |ρ ζ| ≤ δ * (1 + s ζ) := fun ζ => by
    have := hρ ζ
    rw [abs_sub_comm] at this
    convert this using 2; simp only [hρdef]; ring
  have hFB' : ∀ x, Real.exp (-Λ) ≤ F (B x) ∧ F (B x) ≤ Real.exp Λ := fun x => hF (B x)
  have hP := gauss_perturb μ hs hFB hρm hΛ hδ0 hδ hT hFB' hρb hη
  set A := ∫ x, gw s x * F (B x) ∂μ with hA
  set I := ∫ x, gw s x * F (B x) * Real.exp (ρ x) ∂μ with hI
  obtain ⟨hApos, hIpos, hlog⟩ := hP
  refine ⟨Real.log (I / A), hlog, ?_⟩
  have hex : Real.exp (Real.log (I / A)) = I / A := Real.exp_log (div_pos hIpos hApos)
  have hAZ : Zg μ s * Eav μ s (fun ζ => F (B ζ)) = A := Eav_eq μ hs _
  rw [mul_assoc (Real.exp (-Φ0)), mul_assoc (Real.exp (-Φ0)), hAZ, hex]
  have hpt : ∀ ζ, Real.exp (-Φ (B ζ)) * F (B ζ) = Real.exp (-Φ0) * (gw s ζ * F (B ζ) * Real.exp (ρ ζ)) := by
    intro ζ
    simp only [gw, hρdef]
    rw [show Real.exp (-Φ0) * (Real.exp (-(1 / 2 * s ζ)) * F (B ζ) * Real.exp (Φ0 + 1 / 2 * s ζ - Φ (B ζ)))
      = (Real.exp (-Φ0) * Real.exp (-(1 / 2 * s ζ)) * Real.exp (Φ0 + 1 / 2 * s ζ - Φ (B ζ))) * F (B ζ) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [integral_comp_det_one μ B hB (fun y => Real.exp (-Φ y) * F y)]
  simp_rw [hpt]
  rw [integral_const_mul]
  field_simp
  rfl

end Gauss
end UVLean
