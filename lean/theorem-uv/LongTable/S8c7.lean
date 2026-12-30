/- Reply 21, job C (part 7): `C1 (d)`: the shift estimate.  No `sorry`. -/
import LongTable.S8c6

open MeasureTheory Finset ENNReal

namespace UVLean
namespace Gauss
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem qf_sub {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) (u y : E) :
    qf H (u - y) = qf H u - 2 * inner ℝ y (H u) + qf H y := by
  unfold qf
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  have h1 : inner ℝ u (H y) = inner ℝ y (H u) := by
    rw [← hS u y, real_inner_comm]
  rw [h1]
  ring

/-- the exponent `G(u) = ⟨y, H u⟩ - ½ |y|_H²` of the density of the shifted measure -/
noncomputable def GG (H : E →ₗ[ℝ] E) (y u : E) : ℝ := inner ℝ y (H u) - 1 / 2 * qf H y

theorem dens_sub {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) (u y : E) :
    dens H (u - y) = dens H u * ENNReal.ofReal (Real.exp (GG H y u)) := by
  unfold dens GG
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, qf_sub hS]
  congr 2
  ring

theorem shift_lintegral {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) (y : E) (F : E → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (x + y) ∂(gam H) = ∫⁻ u, F u * ENNReal.ofReal (Real.exp (GG H y u)) ∂(gam H) := by
  have hG : Measurable fun u : E => ENNReal.ofReal (Real.exp (GG H y u)) := by
    unfold GG qf
    fun_prop
  unfold gam
  rw [lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  have hFy : Measurable fun x : E => F (x + y) := hF.comp (measurable_id.add_const y)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_dens H) hFy,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_dens H)
      (show Measurable fun a => F a * ENNReal.ofReal (Real.exp (GG H y a)) from hF.mul hG)]
  simp only [Pi.mul_apply, Function.comp]
  have : ∀ x : E, dens H x * F (x + y) = (fun u => dens H (u - y) * F u) (x + y) := by
    intro x; simp
  simp_rw [this]
  rw [lintegral_add_right_eq_self (fun u => dens H (u - y) * F u) y]
  refine lintegral_congr (fun u => ?_)
  rw [dens_sub hS]
  ring

theorem map_shift {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) (y : E) :
    (gam H).map (fun x => x + y) =
      (gam H).withDensity (fun u => ENNReal.ofReal (Real.exp (GG H y u))) := by
  have hG : Measurable fun u : E => ENNReal.ofReal (Real.exp (GG H y u)) := by
    unfold GG qf
    fun_prop
  refine Measure.ext_of_lintegral _ (fun F hF => ?_)
  have hsh : Measurable fun x : E => x + y := measurable_id.add_const y
  rw [lintegral_map hF hsh, shift_lintegral hS y F hF,
    lintegral_withDensity_eq_lintegral_mul _ hG hF]
  refine lintegral_congr (fun u => ?_)
  simp [mul_comm]

theorem shift_integral {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) (y : E) (g : E → ℝ) (hg : Measurable g) :
    ∫ x, g (x + y) ∂(gam H) = ∫ u, Real.exp (GG H y u) * g u ∂(gam H) := by
  have hG : Measurable fun u : E => ENNReal.ofReal (Real.exp (GG H y u)) := by
    unfold GG qf
    fun_prop
  have hsh : Measurable fun x : E => x + y := measurable_id.add_const y
  rw [← integral_map hsh.aemeasurable hg.aestronglyMeasurable, map_shift hS,
    integral_withDensity_eq_integral_toReal_smul hG (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

end

end Gauss
end UVLean
