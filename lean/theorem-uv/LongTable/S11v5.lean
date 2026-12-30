/- Reply 26, job G4: second-order shift. `|E[f(y+v)] - E[f]| ≤ 2 b(v,v)` if `|f| ≤ 1` and `E[f(y) b(v,y)] = 0`.
No `sorry`. -/
import LongTable.S11v4

open MeasureTheory Module Real ProbabilityTheory

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

theorem qf_nonneg_of_PD (hpd : PD (qf b)) (y : E) : 0 ≤ qf b y := hpd.nonneg y

/-- the second moment of `M - 1 - ℓ` -/
theorem second_moment (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (v : E) :
    ∫ y, (Real.exp (b v y - b v v / 2) - 1 - b v y) ^ 2 ∂(gam μ (qf b)) =
      Real.exp (b v v) - 1 - b v v := by
  haveI := gam_prob μ hpd
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun y => b v y) (gam μ (qf b))) := by
    rw [int_set μ b hs hpd v]; trivial
  have h1 : (1 : ℝ) ∈ interior (integrableExpSet (fun y => b v y) (gam μ (qf b))) := by
    rw [int_set μ b hs hpd v]; trivial
  have iL := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0 1
  have iK := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0 2
  have iB := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h1 0
  have iC := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h1 1
  have iA : Integrable (fun y => Real.exp (2 * b v y)) (gam μ (qf b)) := exp_integrable μ b hs hpd v 2
  simp only [zero_mul, Real.exp_zero, mul_one, pow_one, one_mul, pow_zero] at iL iK iB iC
  set c := b v v with hc
  have e : ∀ y, (Real.exp (b v y - c / 2) - 1 - b v y) ^ 2 =
      Real.exp (-c) * Real.exp (2 * b v y) + 1 + (b v y) ^ 2 - 2 * Real.exp (-(c / 2)) * Real.exp (b v y) -
      2 * Real.exp (-(c / 2)) * (b v y * Real.exp (b v y)) + 2 * b v y := by
    intro y
    have e1 : Real.exp (b v y - c / 2) = Real.exp (-(c / 2)) * Real.exp (b v y) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-c) * Real.exp (2 * b v y) = (Real.exp (-(c / 2)) * Real.exp (b v y)) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e1, e2]; ring
  have i2 := exp_integrable μ b hs hpd v 1
  simp only [one_mul] at i2
  have mA : ∫ y, Real.exp (2 * b v y) ∂(gam μ (qf b)) = Real.exp (2 ^ 2 * c / 2) := by
    rw [gam_integral μ hpd]; exact Eav_exp μ b hs hpd v 2
  have mB : ∫ y, Real.exp (b v y) ∂(gam μ (qf b)) = Real.exp (1 ^ 2 * c / 2) := by
    rw [gam_integral μ hpd]; simpa using Eav_exp μ b hs hpd v 1
  have mK := mom2 μ b hs hpd v
  have mL := mom1 μ b hs hpd v
  have mC := mom_exp μ b hs hpd v
  simp_rw [e]
  rw [integral_add, integral_sub, integral_sub, integral_add, integral_add]
  simp only [integral_const_mul, integral_const]
  rw [mA, mB, mC, mK, mL]
  · simp only [probReal_univ, smul_eq_mul, one_mul]
    have e3 : Real.exp (-c) * Real.exp (2 ^ 2 * c / 2) = Real.exp c := by
      rw [← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (-(c / 2)) * Real.exp (1 ^ 2 * c / 2) = 1 := by
      rw [← Real.exp_add]; simp
    have e5 : Real.exp (-(c / 2)) * Real.exp (c / 2) = 1 := by
      rw [← Real.exp_add]; simp
    rw [e3]
    have : 2 * Real.exp (-(c / 2)) * Real.exp (1 ^ 2 * c / 2) = 2 := by rw [mul_assoc, e4]; ring
    rw [this]
    have : 2 * Real.exp (-(c / 2)) * (c * Real.exp (c / 2)) = 2 * c := by
      calc _ = 2 * c * (Real.exp (-(c / 2)) * Real.exp (c / 2)) := by ring
        _ = _ := by rw [e5]; ring
    rw [this]; ring
  · exact iA.const_mul _
  · exact integrable_const _
  · exact (iA.const_mul _).add (integrable_const _)
  · exact iK
  · exact ((iA.const_mul _).add (integrable_const _)).add iK
  · exact iB.const_mul _
  · exact (((iA.const_mul _).add (integrable_const _)).add iK).sub (iB.const_mul _)
  · exact iC.const_mul _
  · exact ((((iA.const_mul _).add (integrable_const _)).add iK).sub (iB.const_mul _)).sub (iC.const_mul _)
  · exact iL.const_mul _

theorem second_int (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (v : E) :
    Integrable (fun y => (Real.exp (b v y - b v v / 2) - 1 - b v y) ^ 2) (gam μ (qf b)) := by
  haveI := gam_prob μ hpd
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun y => b v y) (gam μ (qf b))) := by
    rw [int_set μ b hs hpd v]; trivial
  have h1 : (1 : ℝ) ∈ interior (integrableExpSet (fun y => b v y) (gam μ (qf b))) := by
    rw [int_set μ b hs hpd v]; trivial
  have iL := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0 1
  have iK := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0 2
  have iB := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h1 0
  have iC := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h1 1
  have iA : Integrable (fun y => Real.exp (2 * b v y)) (gam μ (qf b)) := exp_integrable μ b hs hpd v 2
  simp only [zero_mul, Real.exp_zero, mul_one, pow_one, one_mul, pow_zero] at iL iK iB iC
  set c := b v v with hc
  have e : ∀ y, (Real.exp (b v y - c / 2) - 1 - b v y) ^ 2 =
      Real.exp (-c) * Real.exp (2 * b v y) + 1 + (b v y) ^ 2 - 2 * Real.exp (-(c / 2)) * Real.exp (b v y) -
      2 * Real.exp (-(c / 2)) * (b v y * Real.exp (b v y)) + 2 * b v y := by
    intro y
    have e1 : Real.exp (b v y - c / 2) = Real.exp (-(c / 2)) * Real.exp (b v y) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-c) * Real.exp (2 * b v y) = (Real.exp (-(c / 2)) * Real.exp (b v y)) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e1, e2]; ring
  simp_rw [e]
  exact (((((iA.const_mul _).add (integrable_const _)).add iK).sub (iB.const_mul _)).sub (iC.const_mul _)).add
    (iL.const_mul _)

end Gauss
end UVLean
