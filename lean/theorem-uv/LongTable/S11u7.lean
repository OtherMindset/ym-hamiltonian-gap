/- Reply 25, C4 (form used for the lattice): exponent `Φ(y) = Φ₀ + J(y) + ½ q(y)`, `J` linear, `q` the
quadratic form `Hb(ext y, ext y)`, `s = Σ_c a_c`. The hypotheses are exactly the outputs of `C3_full`
(`|q(Bζ) - s(ζ)| ≤ δ₀ s(ζ)`) and of the smallness of `J` (`J(Bζ)² ≤ κ s(ζ)`). No `sorry`. -/
import LongTable.S11u6

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem C4_quad {s q : E → ℝ} (hs : PD s) (hqc : Continuous q) (B : E →ₗ[ℝ] E) (hB : LinearMap.det B = 1)
    (J : E →ₗ[ℝ] ℝ) {F : E → ℝ} (hFm : Measurable F) {Φ0 δ0 κ Λ T : ℝ} (hκ : 0 ≤ κ)
    (hΛ : 0 ≤ Λ) (hδ0 : 0 ≤ δ0) (hδ : √κ / 2 + δ0 / 2 ≤ 1 / 8) (hT : 0 ≤ T)
    (hF : ∀ x, Real.exp (-Λ) ≤ F x ∧ F x ≤ Real.exp Λ)
    (hq : ∀ ζ, |q (B ζ) - s ζ| ≤ δ0 * s ζ) (hJ : ∀ ζ, (J (B ζ)) ^ 2 ≤ κ * s ζ)
    (hη : (Real.sqrt 2) ^ finrank ℝ E * Real.exp (2 * Λ + 1 - T / 8) ≤ 1 / 2) :
    ∃ ε : ℝ, |ε| ≤ (√κ / 2 + δ0 / 2) * (1 + T) +
        2 * ((Real.sqrt 2) ^ finrank ℝ E * Real.exp (2 * Λ + 1 - T / 8)) ∧
      ∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * q y)) * F y ∂μ =
        Real.exp (-Φ0) * Zg μ s * Eav μ s (fun ζ => F (B ζ)) * Real.exp ε := by
  have hΦc : Continuous (fun y => Φ0 + J y + (1 / 2) * q y) :=
    (continuous_const.add (LinearMap.continuous_of_finiteDimensional J)).add (continuous_const.mul hqc)
  refine C4_abs μ hs B hB hΦc.measurable hFm hΛ (by positivity) hδ hT hF ?_ hη
  intro ζ
  have hs0 := hs.nonneg ζ
  have hw0 : 0 ≤ √κ / 2 * (1 + s ζ) := by positivity
  have h1 : |J (B ζ)| ≤ √κ / 2 * (1 + s ζ) := by
    have : (J (B ζ)) ^ 2 ≤ (√κ / 2 * (1 + s ζ)) ^ 2 := by
      have e : (√κ / 2 * (1 + s ζ)) ^ 2 = κ * (1 + s ζ) ^ 2 / 4 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hκ]; ring
      rw [e]; nlinarith [hJ ζ, sq_nonneg (1 - s ζ), mul_nonneg hκ (sq_nonneg (1 - s ζ))]
    exact abs_le_of_sq_le_sq' this hw0 |> fun h => abs_le.2 h
  have h2 := hq ζ
  have e : Φ0 + J (B ζ) + (1 / 2) * q (B ζ) - Φ0 - (1 / 2) * s ζ = J (B ζ) + (1 / 2) * (q (B ζ) - s ζ) := by ring
  rw [e]
  calc |J (B ζ) + (1 / 2) * (q (B ζ) - s ζ)| ≤ |J (B ζ)| + |(1 / 2) * (q (B ζ) - s ζ)| := abs_add_le _ _
    _ ≤ √κ / 2 * (1 + s ζ) + (1 / 2) * (δ0 * s ζ) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    _ ≤ (√κ / 2 + δ0 / 2) * (1 + s ζ) := by nlinarith

end Gauss
end UVLean
