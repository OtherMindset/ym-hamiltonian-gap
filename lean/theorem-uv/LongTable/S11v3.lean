/- Reply 26, job G4 (part 3): `E_γ[e^{tℓ}] = e^{t²σ²/2}`, integrable for every `t`. No `sorry`. -/
import LongTable.S11v2

open MeasureTheory Module Real ProbabilityTheory

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

theorem gam_integrable_iff {a : E → ℝ} (h : PD a) (g : E → ℝ) :
    Integrable g (gam μ a) ↔ Integrable (fun x => g x * (gw a x / Zg μ a)) μ := by
  unfold gam
  have hm : Measurable (fun x => ENNReal.ofReal (gw a x / Zg μ a)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have : Measurable (gw a) := (Real.measurable_exp.comp (measurable_const.mul h.cont.measurable).neg)
    exact this.div_const _
  rw [integrable_withDensity_iff_integrable_smul' hm (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have : ∀ x, (ENNReal.ofReal (gw a x / Zg μ a)).toReal • g x = g x * (gw a x / Zg μ a) := by
    intro x
    have : 0 ≤ gw a x / Zg μ a := div_nonneg (Real.exp_pos _).le (Zg_pos μ h).le
    simp only [smul_eq_mul, ENNReal.toReal_ofReal this]; ring
  simp_rw [this]

theorem Eav_exp (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (v : E) (t : ℝ) :
    Eav μ (qf b) (fun y => Real.exp (t * b v y)) = Real.exp (t ^ 2 * b v v / 2) := by
  have h := Eav_shift μ b hs (fun _ => (1 : ℝ)) (t • v)
  have h1 : Eav μ (qf b) (fun _ => (1 : ℝ)) = 1 := by
    unfold Eav; simp only [one_mul]; exact (normalised μ hpd).2
  simp only [h1, map_smul, LinearMap.smul_apply, smul_eq_mul, one_mul] at h
  have e : ∀ y, Real.exp (t * b v y - 1 / 2 * (t * (t * b v v))) =
      Real.exp (t * b v y) * Real.exp (-(t ^ 2 * b v v / 2)) := by
    intro y; rw [← Real.exp_add]; congr 1; ring
  simp_rw [e] at h
  unfold Eav at h
  have h2 : ∫ x, Real.exp (t * b v x) * Real.exp (-(t ^ 2 * b v v / 2)) * (gw (qf b) x / Zg μ (qf b)) ∂μ =
      Real.exp (-(t ^ 2 * b v v / 2)) * ∫ x, Real.exp (t * b v x) * (gw (qf b) x / Zg μ (qf b)) ∂μ := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [h2] at h
  unfold Eav
  have : Real.exp (t ^ 2 * b v v / 2) * Real.exp (-(t ^ 2 * b v v / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hne := Real.exp_pos (-(t ^ 2 * b v v / 2))
  field_simp at h ⊢
  nlinarith [h, this]

theorem exp_integrable (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (v : E) (t : ℝ) :
    Integrable (fun y => Real.exp (t * b v y)) (gam μ (qf b)) := by
  rw [gam_integrable_iff μ hpd]
  by_contra hn
  have := Eav_exp μ b hs hpd v t
  unfold Eav at this
  rw [integral_undef hn] at this
  exact (Real.exp_pos _).ne' this.symm

end Gauss
end UVLean
