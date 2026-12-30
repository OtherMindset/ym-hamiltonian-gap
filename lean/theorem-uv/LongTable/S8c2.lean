/- Reply 21, job C (part 2): `C1 (a)`: the Gaussian integral on a finite-dimensional inner product space,
   and the exponential moments.  No `sorry`. -/
import LongTable.S8c1

open MeasureTheory Finset ENNReal

namespace UVLean
namespace Gauss
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `H` symmetric and positive definite -/
structure PD (H : E →ₗ[ℝ] E) : Prop where
  symm : H.IsSymmetric
  pos : ∀ x, x ≠ 0 → 0 < inner ℝ x (H x)

/-- the quadratic form `|x|_H² = ⟨x, H x⟩` -/
noncomputable def qf (H : E →ₗ[ℝ] E) (x : E) : ℝ := inner ℝ x (H x)

/-- the unnormalised density `exp(-½ ⟨x, H x⟩)` -/
noncomputable def dens (H : E →ₗ[ℝ] E) (x : E) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(1 / 2) * qf H x))

/-- the total mass of the unnormalised density -/
noncomputable def Zl (H : E →ₗ[ℝ] E) : ℝ≥0∞ := ∫⁻ x, dens H x

/-- the probability measure `γ_H ∝ exp(-½⟨x,Hx⟩) dx` -/
noncomputable def gam (H : E →ₗ[ℝ] E) : Measure E := (Zl H)⁻¹ • (volume.withDensity (dens H))

/-- an eigenbasis -/
theorem exists_eigen {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (μ : Fin (Module.finrank ℝ E) → ℝ),
      ∀ i, H (b i) = μ i • b i :=
  ⟨hS.eigenvectorBasis rfl, hS.eigenvalues rfl, fun i => by
    have := hS.apply_eigenvectorBasis rfl i
    simpa using this⟩

theorem eigen_pos {H : E →ₗ[ℝ] E} (hH : PD H) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (μ : ι → ℝ) (hb : ∀ i, H (b i) = μ i • b i) (i : ι) : 0 < μ i := by
  have h := hH.pos (b i) (b.orthonormal.ne_zero i)
  rw [hb i, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h
  simpa using h

theorem qf_eq {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (μ : ι → ℝ) (hb : ∀ i, H (b i) = μ i • b i) (x : E) :
    qf H x = ∑ i, μ i * (inner ℝ (b i) x) ^ 2 := by
  unfold qf
  rw [← b.sum_inner_mul_inner x (H x)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 : inner ℝ (b i) (H x) = μ i * inner ℝ (b i) x := by
    rw [← hS (b i) x, hb i, real_inner_smul_left]
  rw [h1, real_inner_comm (b i) x]
  ring

theorem inner_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (l x : E) :
    inner ℝ l x = ∑ i, inner ℝ (b i) l * inner ℝ (b i) x := by
  rw [← b.sum_inner_mul_inner l x]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [real_inner_comm (b i) l]

theorem inner_inv_eq_sum {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (μ : ι → ℝ) (hb : ∀ i, H (b i) = μ i • b i) (hμ : ∀ i, 0 < μ i)
    (Hi : E → E) (hHi : ∀ x, H (Hi x) = x) (l : E) :
    inner ℝ l (Hi l) = ∑ i, (inner ℝ (b i) l) ^ 2 / μ i := by
  rw [← b.sum_inner_mul_inner l (Hi l)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 : μ i * inner ℝ (b i) (Hi l) = inner ℝ (b i) l := by
    have := hS (b i) (Hi l)
    rw [hb i, real_inner_smul_left, hHi] at this
    exact this
  have h2 : inner ℝ (b i) (Hi l) = inner ℝ (b i) l / μ i := by
    field_simp [(hμ i).ne']; linarith
  rw [h2, real_inner_comm (b i) l]
  ring

/-- the exponential moments of the unnormalised Gaussian: with `Z₀ > 0` independent of `l`,
`∫ exp(-½⟨x,Hx⟩ + ⟨l,x⟩) dx = Z₀ exp(½⟨l, H⁻¹ l⟩)`. -/
theorem lintegral_core {H : E →ₗ[ℝ] E} (hH : PD H) (Hi : E → E) (hHi : ∀ x, H (Hi x) = x) :
    ∃ Z0 : ℝ, 0 < Z0 ∧ ∀ l : E,
      ∫⁻ x : E, ENNReal.ofReal (Real.exp (-(1 / 2) * qf H x + inner ℝ l x)) =
        ENNReal.ofReal (Z0 * Real.exp (1 / 2 * inner ℝ l (Hi l))) := by
  obtain ⟨b, μ, hb⟩ := exists_eigen hH.symm
  have hμ := eigen_pos hH b μ hb
  refine ⟨∏ i, Real.sqrt (2 * Real.pi / μ i), Finset.prod_pos (fun i _ => Real.sqrt_pos.2 (by
    have := hμ i; positivity)), fun l => ?_⟩
  have hmp : MeasurePreserving (fun x : E => (b.repr x).ofLp) volume volume :=
    (PiLp.volume_preserving_ofLp (Fin (Module.finrank ℝ E))).comp b.repr.measurePreserving
  set F : (Fin (Module.finrank ℝ E) → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.exp (∑ i, (-(μ i / 2) * y i ^ 2 + inner ℝ (b i) l * y i))) with hFdef
  have hF : ∀ x : E, ENNReal.ofReal (Real.exp (-(1 / 2) * qf H x + inner ℝ l x)) = F ((b.repr x).ofLp) := by
    intro x
    simp only [hFdef, OrthonormalBasis.repr_apply_apply]
    congr 2
    rw [qf_eq hH.symm b μ hb x, inner_eq_sum b l x, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  simp_rw [hF]
  rw [hmp.lintegral_comp (by simp only [hFdef]; fun_prop)]
  rw [lintegral_pi_exp_quad μ (fun i => inner ℝ (b i) l) hμ]
  congr 1
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, inner_inv_eq_sum hH.symm b μ hb hμ Hi hHi l,
    Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl (fun i _ => ?_)
  field_simp

end

end Gauss
end UVLean
