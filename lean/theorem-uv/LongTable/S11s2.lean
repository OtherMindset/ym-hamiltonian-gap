/- Reply 25 C4 / reply 26 job G (part 2): `Z(a) > 0`, scaling, and G3. No `sorry`. -/
import LongTable.S11s1

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- the Gaussian weight `e^{-a/2}` -/
noncomputable def gw (a : E → ℝ) (x : E) : ℝ := Real.exp (-((1 / 2) * a x))

/-- the normalising constant -/
noncomputable def Zg (a : E → ℝ) : ℝ := ∫ x, gw a x ∂μ

theorem PD.smul {a : E → ℝ} (h : PD a) {s : ℝ} (hs : 0 < s) : PD (fun x => s * a x) := by
  obtain ⟨l, hl, hlow⟩ := h.low
  exact ⟨continuous_const.mul h.cont, fun c x => by simp only [h.hom]; ring,
    ⟨s * l, by positivity, fun x => by have := hlow x; nlinarith⟩⟩

theorem gw_integrable {a : E → ℝ} (h : PD a) : Integrable (gw a) μ :=
  h.integrable μ (by norm_num : (0 : ℝ) < 1 / 2)

theorem Zg_pos {a : E → ℝ} (h : PD a) : 0 < Zg μ a := by
  unfold Zg
  rw [integral_pos_iff_support_of_nonneg (f := gw a) (fun x => (Real.exp_pos _).le) (gw_integrable μ h)]
  have : Function.support (gw a) = Set.univ := by
    ext x; simp [gw, Function.mem_support, (Real.exp_pos _).ne']
  rw [this]
  exact Measure.measure_univ_pos.2 (NeZero.ne μ)

/-- scaling: `Z(s·a) = (√s^d)⁻¹ Z(a)` -/
theorem Zg_smul {a : E → ℝ} (h : PD a) {s : ℝ} (hs : 0 < s) :
    Zg μ (fun x => s * a x) = ((Real.sqrt s) ^ finrank ℝ E)⁻¹ * Zg μ a := by
  unfold Zg
  have := Measure.integral_comp_smul μ (gw a) (Real.sqrt s)
  have e : ∀ x, gw a (Real.sqrt s • x) = gw (fun x => s * a x) x := fun x => by
    simp only [gw, h.hom, Real.sq_sqrt hs.le]
  simp only [e] at this
  rw [this, abs_of_pos (by positivity), smul_eq_mul]

/-- `∫ e^{-a/4} = 2^{d/2} Z(a)` -/
theorem Zg_quarter {a : E → ℝ} (h : PD a) :
    ∫ x, Real.exp (-((1 / 4) * a x)) ∂μ = (Real.sqrt 2) ^ finrank ℝ E * Zg μ a := by
  have h2 := Zg_smul μ h (s := 1 / 2) (by norm_num)
  have e : ∀ x, gw (fun x => 1 / 2 * a x) x = Real.exp (-((1 / 4) * a x)) := fun x => by
    simp only [gw]; ring_nf
  have : Zg μ (fun x => 1 / 2 * a x) = ∫ x, Real.exp (-((1 / 4) * a x)) ∂μ := by
    unfold Zg; simp only [e]
  rw [← this, h2]
  have hp : (0 : ℝ) < Real.sqrt (1 / 2) := by positivity
  have : Real.sqrt (1 / 2) = (Real.sqrt 2)⁻¹ := by rw [one_div, Real.sqrt_inv]
  rw [this, inv_pow, inv_inv]

end Gauss
end UVLean
