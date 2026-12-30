/- Reply 26, job G4 (part 4): first and second moments from the moment generating function. No `sorry`. -/
import LongTable.S11v3

open MeasureTheory Module Real ProbabilityTheory

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

theorem d1_exp (c : ℝ) : deriv (fun t : ℝ => Real.exp (t ^ 2 * c / 2)) = fun t => c * t * Real.exp (t ^ 2 * c / 2) := by
  funext t
  have : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 * c / 2)) (Real.exp (t ^ 2 * c / 2) * (2 * t * c / 2)) t := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * c / 2) (2 * t * c / 2) t := by
      have := ((hasDerivAt_pow 2 t).mul_const c).div_const 2
      simpa using this
    exact h1.exp
  rw [this.deriv]; ring

theorem d2_exp (c : ℝ) : deriv (deriv (fun t : ℝ => Real.exp (t ^ 2 * c / 2))) 0 = c := by
  rw [d1_exp]
  have : HasDerivAt (fun t : ℝ => c * t * Real.exp (t ^ 2 * c / 2))
      (c * 1 * Real.exp (0 ^ 2 * c / 2) + c * 0 * (Real.exp (0 ^ 2 * c / 2) * (2 * 0 * c / 2))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * c / 2) (2 * 0 * c / 2) 0 := by
      have := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c).div_const 2
      simpa using this
    have h2 := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => c * t) (c * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul c
    exact h3.mul h2
  rw [this.deriv]; simp

theorem mgf_val (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (v : E) (t : ℝ) :
    mgf (fun y => b v y) (gam μ (qf b)) t = Real.exp (t ^ 2 * b v v / 2) := by
  unfold mgf
  rw [gam_integral μ hpd]
  exact Eav_exp μ b hs hpd v t

theorem int_set (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (v : E) :
    interior (integrableExpSet (fun y => b v y) (gam μ (qf b))) = Set.univ := by
  have : integrableExpSet (fun y => b v y) (gam μ (qf b)) = Set.univ := by
    ext t; simp only [integrableExpSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact exp_integrable μ b hs hpd v t
  rw [this, interior_univ]

theorem mom1 (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (v : E) :
    ∫ y, b v y ∂(gam μ (qf b)) = 0 := by
  haveI := gam_prob μ hpd
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun y => b v y) (gam μ (qf b))) := by
    rw [int_set μ b hs hpd v]; trivial
  have := deriv_mgf_zero h0
  have e : mgf (fun y => b v y) (gam μ (qf b)) = fun t => Real.exp (t ^ 2 * b v v / 2) :=
    funext (mgf_val μ b hs hpd v)
  rw [e, d1_exp] at this
  simpa using this.symm

theorem mom2 (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (v : E) :
    ∫ y, (b v y) ^ 2 ∂(gam μ (qf b)) = b v v := by
  haveI := gam_prob μ hpd
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun y => b v y) (gam μ (qf b))) := by
    rw [int_set μ b hs hpd v]; trivial
  have := iteratedDeriv_mgf_zero h0 2
  have e : mgf (fun y => b v y) (gam μ (qf b)) = fun t => Real.exp (t ^ 2 * b v v / 2) :=
    funext (mgf_val μ b hs hpd v)
  rw [e, iteratedDeriv_succ, iteratedDeriv_one, d2_exp] at this
  simpa [Pi.pow_apply] using this.symm

theorem mom_exp (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) (v : E) :
    ∫ y, b v y * Real.exp (b v y) ∂(gam μ (qf b)) = b v v * Real.exp (b v v / 2) := by
  haveI := gam_prob μ hpd
  have h1 : (1 : ℝ) ∈ interior (integrableExpSet (fun y => b v y) (gam μ (qf b))) := by
    rw [int_set μ b hs hpd v]; trivial
  have := deriv_mgf h1
  have e : mgf (fun y => b v y) (gam μ (qf b)) = fun t => Real.exp (t ^ 2 * b v v / 2) :=
    funext (mgf_val μ b hs hpd v)
  rw [e, d1_exp] at this
  simp only [one_mul] at this
  have h3 : (b v v) * Real.exp (b v v / 2) = ∫ y, b v y * Real.exp (b v y) ∂(gam μ (qf b)) := by
    have := this
    simp only [mul_one, one_pow, one_mul] at this
    exact this
  exact h3.symm

end Gauss
end UVLean
