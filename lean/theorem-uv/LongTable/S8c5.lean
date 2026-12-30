/- Reply 21, job C (part 5): `C1 (c)`: the exponential moment of `|Lx + m|²`.  No `sorry`. -/
import LongTable.S8c4

open MeasureTheory Finset ENNReal

namespace UVLean
namespace Gauss
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem hs_identity (ε : ℝ) (hε : 0 ≤ ε) (y : F) :
    ENNReal.ofReal (Real.exp (2 * ε * ‖y‖ ^ 2)) =
      ∫⁻ g : F, ENNReal.ofReal (Real.exp (inner ℝ ((2 * Real.sqrt ε) • y) g))
        ∂(gam (LinearMap.id : F →ₗ[ℝ] F)) := by
  have hid : PD (LinearMap.id : F →ₗ[ℝ] F) := by
    have := pd_smul_id (F := F) 1 one_pos
    simpa using this
  rw [mgf_lintegral hid (fun x => x) (fun x => rfl)]
  congr 2
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq]
  have : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε
  nlinarith [this]

theorem exp_normsq_core {H : E →ₗ[ℝ] E} (hH : PD H) (Hi : E →ₗ[ℝ] E) (hHi : ∀ x, H (Hi x) = x)
    (L : E →ₗ[ℝ] F) {κ : ℝ} (hκ : 0 ≤ κ)
    (hLκ : ∀ v : F, inner ℝ (LinearMap.adjoint L v) (Hi (LinearMap.adjoint L v)) ≤ κ * ‖v‖ ^ 2)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 8 * κ * ε ≤ 1) :
    ∫⁻ x : E, ENNReal.ofReal (Real.exp (2 * ε * ‖L x‖ ^ 2)) ∂(gam H) ≤
      ENNReal.ofReal (Real.sqrt 2 ^ Module.finrank ℝ F) := by
  have := gam_isProb hH
  have hid : PD (LinearMap.id : F →ₗ[ℝ] F) := by
    have := pd_smul_id (F := F) 1 one_pos
    simpa using this
  have := gam_isProb hid
  have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hmeas : Measurable fun p : E × F =>
      ENNReal.ofReal (Real.exp (inner ℝ ((2 * Real.sqrt ε) • L p.1) p.2)) := by
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    have : Continuous fun p : E × F => L p.1 := hLc.comp continuous_fst
    fun_prop
  calc ∫⁻ x : E, ENNReal.ofReal (Real.exp (2 * ε * ‖L x‖ ^ 2)) ∂(gam H)
      = ∫⁻ x : E, ∫⁻ g : F, ENNReal.ofReal (Real.exp (inner ℝ ((2 * Real.sqrt ε) • L x) g))
          ∂(gam (LinearMap.id : F →ₗ[ℝ] F)) ∂(gam H) :=
        lintegral_congr (fun x => hs_identity ε hε0 (L x))
    _ = ∫⁻ g : F, ∫⁻ x : E, ENNReal.ofReal (Real.exp (inner ℝ ((2 * Real.sqrt ε) • L x) g))
          ∂(gam H) ∂(gam (LinearMap.id : F →ₗ[ℝ] F)) :=
        lintegral_lintegral_swap (hmeas.aemeasurable)
    _ ≤ ∫⁻ g : F, ENNReal.ofReal (Real.exp ((2 * ε * κ) * ‖g‖ ^ 2))
          ∂(gam (LinearMap.id : F →ₗ[ℝ] F)) := by
        refine lintegral_mono (fun g => ?_)
        have h1 : ∀ x : E, inner ℝ ((2 * Real.sqrt ε) • L x) g =
            inner ℝ ((2 * Real.sqrt ε) • LinearMap.adjoint L g) x := by
          intro x
          rw [real_inner_smul_left, real_inner_smul_left, LinearMap.adjoint_inner_left, real_inner_comm]
        simp_rw [h1]
        rw [mgf_lintegral hH Hi hHi]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have := hLκ g
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        have e : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0
        set t := inner ℝ (LinearMap.adjoint L g) (Hi (LinearMap.adjoint L g)) with ht
        have e' : 1 / 2 * (2 * Real.sqrt ε * (2 * Real.sqrt ε * t)) = 2 * ε * t := by
          rw [show 1 / 2 * (2 * Real.sqrt ε * (2 * Real.sqrt ε * t)) = 2 * (Real.sqrt ε * Real.sqrt ε) * t by ring, e]
        rw [e']
        calc 2 * ε * t ≤ 2 * ε * (κ * ‖g‖ ^ 2) := by gcongr
          _ = 2 * ε * κ * ‖g‖ ^ 2 := by ring
    _ = ENNReal.ofReal ((Real.sqrt (1 - 2 * (2 * ε * κ)) ^ Module.finrank ℝ F)⁻¹) :=
        lintegral_exp_normsq (2 * ε * κ) (by positivity) (by nlinarith)
    _ ≤ ENNReal.ofReal (Real.sqrt 2 ^ Module.finrank ℝ F) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hc : (1 : ℝ) / 2 ≤ 1 - 2 * (2 * ε * κ) := by nlinarith
        have h2 : 1 ≤ Real.sqrt (1 - 2 * (2 * ε * κ)) * Real.sqrt 2 := by
          rw [← Real.sqrt_mul (by linarith)]
          exact Real.one_le_sqrt.2 (by linarith)
        have h3 : 0 < Real.sqrt (1 - 2 * (2 * ε * κ)) := Real.sqrt_pos.2 (by linarith)
        rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow]
        exact one_le_pow₀ (by nlinarith [h2])

end

end Gauss
end UVLean
