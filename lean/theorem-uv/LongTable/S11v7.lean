/- Reply 26, job G5: colour average. If `Σ_{q∈T} φ_q = 0` and `a`, `f` are invariant under each `φ_q`
(measure preserving linear maps) then `E_γ[f(y) b(v,y)] = 0`. No `sorry`. -/
import LongTable.S11v6

open MeasureTheory Module Real ProbabilityTheory

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

theorem Eav_comp {a : E → ℝ} {φ : E → E} (hφ : MeasurePreserving φ μ μ)
    (hme : MeasurableEmbedding φ) (hinv : ∀ y, a (φ y) = a y) (g : E → ℝ) :
    Eav μ a (fun y => g (φ y)) = Eav μ a g := by
  unfold Eav
  have h1 : ∀ y, g (φ y) * (gw a y / Zg μ a) = (fun x => g x * (gw a x / Zg μ a)) (φ y) := by
    intro y; simp only [gw, hinv]
  simp_rw [h1]
  exact hφ.integral_comp hme (fun x => g x * (gw a x / Zg μ a))

theorem G5 (hs : ∀ x y, b x y = b y x) (hpd : PD (qf b)) {ι : Type*} (T : Finset ι) (hT : T.Nonempty)
    (φ : ι → E →ₗ[ℝ] E) (hmp : ∀ q ∈ T, MeasurePreserving (φ q) μ μ)
    (hme : ∀ q ∈ T, MeasurableEmbedding (φ q))
    (hinv : ∀ q ∈ T, ∀ y, qf b (φ q y) = qf b y) (hsum : ∀ y, ∑ q ∈ T, φ q y = 0)
    {f : E → ℝ} (hfm : Measurable f) (hfb : ∀ y, |f y| ≤ 1) (hf : ∀ q ∈ T, ∀ y, f (φ q y) = f y) (v : E) :
    Eav μ (qf b) (fun y => f y * b v y) = 0 := by
  haveI := gam_prob μ hpd
  have hLm : Measurable (fun y => b v y) := (LinearMap.continuous_of_finiteDimensional (b v)).measurable
  have h0m : (0 : ℝ) ∈ interior (integrableExpSet (fun y => b v y) (gam μ (qf b))) := by
    rw [int_set μ b hs hpd v]; trivial
  have iL := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0m 1
  simp only [zero_mul, Real.exp_zero, mul_one, pow_one] at iL
  have iFL : Integrable (fun y => f y * b v y) (gam μ (qf b)) :=
    iL.bdd_mul (c := 1) hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hfb y)
  -- each term equals the unrotated one
  have hq : ∀ q ∈ T, Eav μ (qf b) (fun y => f y * b v (φ q y)) = Eav μ (qf b) (fun y => f y * b v y) := by
    intro q hq
    have := Eav_comp μ (a := qf b) (hmp q hq) (hme q hq) (hinv q hq) (fun y => f y * b v y)
    simpa [hf q hq] using this
  -- sum over `T`
  have iq : ∀ q ∈ T, Integrable (fun y => f y * b v (φ q y)) (gam μ (qf b)) := by
    intro q hq
    have h := (gam_integrable_iff μ hpd (fun y => f y * b v y)).1 iFL
    have h2 : Integrable (fun y => (f y * b v y) * (gw (qf b) y / Zg μ (qf b))) μ := h
    have h3 := (hmp q hq).integrable_comp_emb (hme q hq) |>.2 h2
    rw [gam_integrable_iff μ hpd]
    refine h3.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.comp, hf q hq, gw, hinv q hq]
  have hs0 : ∑ q ∈ T, Eav μ (qf b) (fun y => f y * b v (φ q y)) = 0 := by
    have : ∀ q ∈ T, Eav μ (qf b) (fun y => f y * b v (φ q y)) = ∫ y, f y * b v (φ q y) ∂(gam μ (qf b)) :=
      fun q _ => (gam_integral μ hpd _).symm
    rw [Finset.sum_congr rfl this, ← integral_finsetSum _ iq]
    have : ∀ y, ∑ q ∈ T, f y * b v (φ q y) = 0 := by
      intro y; rw [← Finset.mul_sum, ← map_sum, hsum y]; simp
    simp [this]
  rw [Finset.sum_congr rfl hq, Finset.sum_const, nsmul_eq_mul] at hs0
  have : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  exact (mul_eq_zero.1 hs0).resolve_left this

end Gauss
end UVLean
