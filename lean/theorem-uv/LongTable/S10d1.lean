/- Reply 22, job A1(2), part 13: the statement `LieJac` and the properties of `j` for `SU(2)`. No `sorry`. -/
import LongTable.S10c3
import LongTable.S10a2

open MeasureTheory MeasureTheory.Measure

namespace UVLean
namespace Lat3

/-- A1(2): the Haar measure in exponential coordinates, with Jacobian `j`. -/
def LieJac {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] (Lg : LieData G) : Prop :=
  ∃ (cG : ℝ) (j : Lg.𝔤 → ℝ), 0 < cG ∧ Measurable j ∧
    (∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → 0 < j y ∧ |Real.log (j y)| ≤ ‖y‖ ^ 2) ∧
    (∀ (h : G) (y : Lg.𝔤), j (Lg.Ad h y) = j y) ∧ (∀ y : Lg.𝔤, j (-y) = j y) ∧
    ∀ f : G → ENNReal, Measurable f →
      (∀ h, f h ≠ 0 → Lg.dist1 h < 1 / 4 ∧ ‖Lg.Log h‖ ≤ 1 / 8) →
      ∫⁻ h, f h ∂(haarP G) =
        ENNReal.ofReal cG * ∫⁻ y in {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}, f (Lg.expo y) * ENNReal.ofReal (j y)

namespace LieSU2
open SU2k

theorem sinc_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 16) :
    1 - x ^ 2 / 4 ≤ Real.sinc x ∧ Real.sinc x ≤ 1 := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  · have hne : x ≠ 0 := h.ne'
    simp only [Real.sinc, hne, ↓reduceIte]
    constructor
    · have := Real.sin_gt_sub_cube h
      rw [le_div_iff₀ h]
      nlinarith [sq_nonneg x, mul_pos h h]
    · rw [div_le_one h]; exact Real.sin_le h0

theorem jS_pos {y : P} (hy : ‖y‖ ≤ 1 / 8) : 0 < jS y := by
  have := (sinc_bounds (x := ‖y‖ / 2) (by positivity) (by linarith)).1
  unfold jS
  have h2 : 0 < Real.sinc (‖y‖ / 2) := by nlinarith [sq_nonneg (‖y‖ / 2), norm_nonneg y]
  positivity

theorem abs_log_jS {y : P} (hy : ‖y‖ ≤ 1 / 8) : |Real.log (jS y)| ≤ ‖y‖ ^ 2 := by
  obtain ⟨hl, hu⟩ := sinc_bounds (x := ‖y‖ / 2) (by positivity) (by linarith)
  set s := Real.sinc (‖y‖ / 2) with hs
  have hr := norm_nonneg y
  have hs0 : 0.99 < s := by nlinarith
  have hl1 : Real.log (s ^ 2) = 2 * Real.log s := by
    rw [Real.log_pow]; norm_num
  have hlog1 : Real.log s ≤ 0 := Real.log_nonpos (by linarith) hu
  have hlog2 : 1 - 1 / s ≤ Real.log s := by
    have := Real.one_sub_inv_le_log_of_pos (x := s) (by linarith)
    rwa [one_div]
  have key : 1 / s - 1 ≤ ‖y‖ ^ 2 / 2 := by
    have e : 1 / s - 1 = (1 - s) / s := by field_simp
    rw [e, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg ‖y‖) (by linarith : 0 ≤ s - 0.99)]
  unfold jS
  rw [← hs, hl1, abs_of_nonpos (by linarith)]
  linarith

theorem jS_Ad (h : S3) (y : P) : jS (lieSU2.Ad h y) = jS y := by
  have e : ‖(lieSU2.Ad h y : P)‖ = ‖y‖ := (lieSU2.Ad h).norm_map y
  unfold jS
  exact congrArg (fun r : ℝ => Real.sinc (r / 2) ^ 2) e

theorem jS_neg (y : P) : jS (-y) = jS y := by
  unfold jS; rw [norm_neg]

end LieSU2

theorem lieJac_SU2 : LieJac lieSU2 := by
  obtain ⟨cG, hc, hH⟩ := LieSU2.haar_exp_SU2
  refine ⟨cG, LieSU2.jS, hc, LieSU2.measurable_jS, fun y hy => ⟨LieSU2.jS_pos hy, LieSU2.abs_log_jS hy⟩,
    LieSU2.jS_Ad, LieSU2.jS_neg, fun f hf hs => hH f hf hs⟩

end Lat3
end UVLean
