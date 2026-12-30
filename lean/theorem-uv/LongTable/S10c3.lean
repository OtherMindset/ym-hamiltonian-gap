/- Reply 22, job A1(2), part 12: `∫ f dh = c_G ∫_{|y|≤1/8} f(expo y) j(y) dy` for `SU(2)`. No `sorry`. -/
import LongTable.S10c2

open MeasureTheory MeasureTheory.Measure

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

local notation "ℍ" => Quaternion ℝ

theorem norm_imP (w : ℍ) : ‖imP w‖ = ‖imq w‖ := rfl

theorem measurable_Kf : Measurable Kf := by
  unfold Kf
  have hs : Measurable Real.sqrt := Real.continuous_sqrt.measurable
  exact (Real.measurable_sin.comp (hs.div_const 2)).div hs

theorem measurable_expoS : Measurable expoS := expoS_cont.measurable

/-- the `y`-factor -/
noncomputable def Bf (f : S3 → ENNReal) (y : P) : ENNReal :=
  if 0 < ‖y‖ ∧ ‖y‖ ≤ 1 / 8 then ENNReal.ofReal (Kf (‖y‖ ^ 2) ^ 2) * f (expoS y) else 0

theorem measurable_Bf (f : S3 → ENNReal) (hf : Measurable f) : Measurable (Bf f) := by
  unfold Bf
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  · exact (ENNReal.measurable_ofReal.comp ((measurable_Kf.comp (measurable_norm.pow_const 2)).pow_const 2)).mul
      (hf.comp measurable_expoS)

theorem dom_pointwise (f : S3 → ENNReal) (w : ℍ) :
    Dom.indicator (fun w : ℍ => ENNReal.ofReal (w.re ^ 3 * Kf (tq w) ^ 2 / 2) * f (expoS (imP w))) w =
      Af w.re * Bf f (imP w) := by
  have hn : ‖imP w‖ ^ 2 = tq w := norm_imq_sq w
  by_cases hw : w ∈ Dom
  · rw [Set.indicator_of_mem hw]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (dom_iff w).1 hw
    unfold Af Bf
    rw [if_pos ⟨h1, h2⟩, if_pos ⟨h3, h4⟩, hn, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  · rw [Set.indicator_of_notMem hw]
    by_cases h1 : 1 < w.re ∧ w.re < 2
    · have : ¬ (0 < ‖imP w‖ ∧ ‖imP w‖ ≤ 1 / 8) := fun h => hw ((dom_iff w).2 ⟨h1, h⟩)
      unfold Bf; rw [if_neg this]; simp
    · unfold Af; rw [if_neg h1]; simp

theorem null_zero_P : volume ({0} : Set P) = 0 := measure_singleton 0

theorem Bf_lint (f : S3 → ENNReal) (hf : Measurable f) :
    ∫⁻ y, Bf f y = ENNReal.ofReal (1 / 4) *
      ∫⁻ y in {y : P | ‖y‖ ≤ 1 / 8}, f (expoS y) * ENNReal.ofReal (jS y) := by
  have e : Bf f = {y : P | 0 < ‖y‖ ∧ ‖y‖ ≤ 1 / 8}.indicator
      (fun y => ENNReal.ofReal (1 / 4) * (f (expoS y) * ENNReal.ofReal (jS y))) := by
    funext y
    unfold Bf
    by_cases h : 0 < ‖y‖ ∧ ‖y‖ ≤ 1 / 8
    · rw [if_pos h, Set.indicator_of_mem (show y ∈ {y : P | 0 < ‖y‖ ∧ ‖y‖ ≤ 1 / 8} from h), Kf_sq_norm h.1,
        show jS y / 4 = 1 / 4 * jS y by ring, ENNReal.ofReal_mul (by norm_num)]
      ring
    · rw [if_neg h, Set.indicator_of_notMem (show y ∉ {y : P | 0 < ‖y‖ ∧ ‖y‖ ≤ 1 / 8} from h)]
  have hm : MeasurableSet {y : P | 0 < ‖y‖ ∧ ‖y‖ ≤ 1 / 8} :=
    (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  rw [e, lintegral_indicator hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hae : {y : P | 0 < ‖y‖ ∧ ‖y‖ ≤ 1 / 8} =ᵐ[volume] {y : P | ‖y‖ ≤ 1 / 8} := by
    have h0 : ∀ᵐ y : P ∂volume, y ≠ 0 := by
      have : ({0} : Set P)ᶜ ∈ ae (volume : Measure P) := compl_mem_ae_iff.2 null_zero_P
      filter_upwards [this] with y hy using hy
    filter_upwards [h0] with y hy
    apply propext
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨norm_pos_iff.2 hy, h⟩
  exact setLIntegral_congr hae

theorem haar_exp_SU2 : ∃ cG : ℝ, 0 < cG ∧ ∀ f : S3 → ENNReal, Measurable f →
    (∀ h, f h ≠ 0 → lieSU2.dist1 h < 1 / 4 ∧ ‖lieSU2.Log h‖ ≤ 1 / 8) →
    ∫⁻ h, f h ∂(haarP S3) =
      ENNReal.ofReal cG * ∫⁻ y in {y : P | ‖y‖ ≤ 1 / 8}, f (expoS y) * ENNReal.ofReal (jS y) := by
  obtain ⟨c, hc0, hct, hmap⟩ := map_split
  have hα0 := Af_lint_pos
  have hαt := Af_lint_fin.ne
  set κ : ENNReal := (volume shell)⁻¹ * (c * ((∫⁻ a, Af a) * ENNReal.ofReal (1 / 4))) with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ]
    refine mul_ne_zero (ENNReal.inv_ne_zero.2 shell_fin.ne) (mul_ne_zero hc0 (mul_ne_zero hα0.ne' ?_))
    simp
  have hκt : κ ≠ ⊤ := by
    rw [hκ]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 shell_pos.ne') (ENNReal.mul_ne_top hct
      (ENNReal.mul_ne_top hαt ENNReal.ofReal_ne_top))
  refine ⟨κ.toReal, ENNReal.toReal_pos hκ0 hκt, fun f hf hs => ?_⟩
  rw [ENNReal.ofReal_toReal hκt]
  have hB := measurable_Bf f hf
  have hH : Measurable (fun p : ℝ × P => Af p.1 * Bf f p.2) :=
    (measurable_Af.comp measurable_fst).mul (hB.comp measurable_snd)
  have hind : ∀ w : ℍ, Dom.indicator (fun w : ℍ =>
      ENNReal.ofReal (w.re ^ 3 * Kf (tq w) ^ 2 / 2) * f (expoS (imP w))) w =
      (fun p : ℝ × P => Af p.1 * Bf f p.2) (splitE w) := fun w => dom_pointwise f w
  calc ∫⁻ h, f h ∂(haarP S3)
      = (volume shell)⁻¹ * ∫⁻ q in shell, f (nrm q) := lintegral_haar f hf
    _ = (volume shell)⁻¹ * ∫⁻ w in Dom, ENNReal.ofReal (w.re ^ 3 * Kf (tq w) ^ 2 / 2) * f (expoS (imP w)) := by
        rw [shell_cov f hf hs]
    _ = (volume shell)⁻¹ * ∫⁻ w, (fun p : ℝ × P => Af p.1 * Bf f p.2) (splitE w) := by
        rw [← lintegral_indicator measurableSet_Dom]
        congr 1
        exact lintegral_congr hind
    _ = (volume shell)⁻¹ * ∫⁻ p, Af p.1 * Bf f p.2 ∂(Measure.map splitE volume) := by
        rw [lintegral_map hH splitE.continuous.measurable]
    _ = (volume shell)⁻¹ * (c * ∫⁻ p, Af p.1 * Bf f p.2 ∂((volume : Measure ℝ).prod (volume : Measure P))) := by
        rw [hmap, lintegral_smul_measure, smul_eq_mul]
    _ = (volume shell)⁻¹ * (c * ((∫⁻ a, Af a) * ∫⁻ y, Bf f y)) := by
        rw [lintegral_prod _ hH.aemeasurable]
        congr 3
        simp_rw [lintegral_const_mul _ hB]
        rw [lintegral_mul_const _ measurable_Af]
    _ = κ * ∫⁻ y in {y : P | ‖y‖ ≤ 1 / 8}, f (expoS y) * ENNReal.ofReal (jS y) := by
        rw [Bf_lint f hf, hκ]; ring

end LieSU2
end Lat3
end UVLean
