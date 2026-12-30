/- Reply 25, C4: V-dependence of `log Z`. No `sorry`.
If `(1-δ) a ≤ a' ≤ (1-δ)⁻¹ a` (positive definite quadratic forms on a `d`-dimensional space) then
`|log Z(a') - log Z(a)| ≤ (d/2) |log (1-δ)|`. -/
import LongTable.S11u3

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem Zg_mono {a b : E → ℝ} (ha : PD a) (hb : PD b) (h : ∀ x, a x ≤ b x) : Zg μ b ≤ Zg μ a := by
  unfold Zg
  refine integral_mono (gw_integrable μ hb) (gw_integrable μ ha) fun x => ?_
  simp only [gw]
  exact Real.exp_le_exp.2 (by nlinarith [h x])

theorem logZ_close {a a' : E → ℝ} (ha : PD a) (ha' : PD a') {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hle : ∀ x, (1 - δ) * a x ≤ a' x) (hge : ∀ x, a' x ≤ (1 - δ)⁻¹ * a x) :
    |Real.log (Zg μ a') - Real.log (Zg μ a)| ≤ (finrank ℝ E : ℝ) / 2 * |Real.log (1 - δ)| := by
  set d := finrank ℝ E with hd
  have h0 : 0 < 1 - δ := by linarith
  have hi : 0 < (1 - δ)⁻¹ := inv_pos.2 h0
  have hZ := Zg_pos μ ha
  have hZ' := Zg_pos μ ha'
  have up : Zg μ a' ≤ ((Real.sqrt (1 - δ)) ^ d)⁻¹ * Zg μ a := by
    rw [← Zg_smul μ ha h0]
    exact Zg_mono μ (ha.smul h0) ha' hle
  have lo : Real.sqrt (1 - δ) ^ d * Zg μ a ≤ Zg μ a' := by
    have := Zg_mono μ ha' (ha.smul hi) hge
    rw [Zg_smul μ ha hi, Real.sqrt_inv, inv_pow, inv_inv] at this
    exact this
  have hs : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.2 h0
  have hlog : Real.log (Real.sqrt (1 - δ) ^ d) = (d : ℝ) / 2 * Real.log (1 - δ) := by
    rw [Real.log_pow, Real.log_sqrt h0.le]; ring
  have hneg : Real.log (1 - δ) ≤ 0 := Real.log_nonpos h0.le (by linarith)
  rw [abs_of_nonpos hneg, abs_le]
  have h1 := Real.log_le_log (by positivity) up
  have h2 := Real.log_le_log (by positivity) lo
  rw [Real.log_mul (by positivity) hZ.ne', hlog] at h2
  rw [Real.log_mul (by positivity) hZ.ne', Real.log_inv, Real.log_pow, Real.log_sqrt h0.le] at h1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  constructor <;> nlinarith
end Gauss
end UVLean
