/- Reply 26, job G4 (part 1): translation of the Gaussian law, exponential moments. No `sorry`.
`a x = b x x` for a symmetric bilinear form `b`. -/
import LongTable.S11s4

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

/-- the quadratic form of `b` -/
def qf (y : E) : ℝ := b y y

theorem qf_sub (hs : ∀ x y, b x y = b y x) (y v : E) :
    qf b (y - v) = qf b y - 2 * b v y + qf b v := by
  unfold qf
  simp only [map_sub, LinearMap.sub_apply]
  rw [hs v y]; ring

theorem gw_shift (hs : ∀ x y, b x y = b y x) (y v : E) :
    gw (qf b) (y - v) = gw (qf b) y * Real.exp (b v y - (1 / 2) * b v v) := by
  unfold gw
  rw [← Real.exp_add, qf_sub b hs]
  congr 1; unfold qf; ring

/-- translation: `E[f(y+v)] = E[f(y) e^{b(v,y) - b(v,v)/2}]` -/
theorem Eav_shift (hs : ∀ x y, b x y = b y x) (f : E → ℝ) (v : E) :
    Eav μ (qf b) (fun y => f (y + v)) =
      Eav μ (qf b) (fun y => f y * Real.exp (b v y - (1 / 2) * b v v)) := by
  unfold Eav
  have h := integral_add_right_eq_self (μ := μ) (fun y => f y * (gw (qf b) (y - v) / Zg μ (qf b))) v
  have e1 : ∀ y, f (y + v) * (gw (qf b) (y + v - v) / Zg μ (qf b)) = f (y + v) * (gw (qf b) y / Zg μ (qf b)) := by
    intro y; simp
  have e2 : ∀ y, f y * (gw (qf b) (y - v) / Zg μ (qf b)) =
      f y * Real.exp (b v y - (1 / 2) * b v v) * (gw (qf b) y / Zg μ (qf b)) := by
    intro y; rw [gw_shift b hs]; ring
  simp only [e1] at h
  simp only [e2] at h
  exact h

end Gauss
end UVLean
