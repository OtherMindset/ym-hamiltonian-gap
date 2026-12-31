/- Reply 33, job K3: the real comparison `l₁ ≤ e^η l₂`, `l₂ ≤ e^η l₁`. No `sorry`. -/
import LongTable.S13g3

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

theorem lint_ofReal_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {p f : X → ℝ}
    (hp : Integrable p μ) (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ p y) (R : Set X) :
    ∫⁻ y in R, ENNReal.ofReal (f y) ∂μ = ENNReal.ofReal (∫ y in R, f y ∂μ) := by
  have hfi : Integrable f μ :=
    hp.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_of_nonneg (h0 y)]; exact h1 y))
  rw [ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (Filter.Eventually.of_forall h0)]

theorem real_compare {cG : ℝ} (hcG : 0 < cG) {j : Lg.𝔤 → ℝ} (hj : Measurable j)
    (hCV : CVhyp Lg Ex cG j)
    (hjb : ∀ z : Lg.𝔤, ‖z‖ ≤ 1 / 8 → 0 < j z ∧ |Real.log (j z)| ≤ ‖z‖ ^ 2)
    {a : (Ex → Lg.𝔤) → ℝ} (ha : Measurable a) {Z : ℝ} (hZ : 0 < Z)
    (hpint : Integrable (fun y => Gauss.gw a y / Z) volume)
    {A : ℝ} (hA : 0 ≤ A)
    (haA : ∀ p q, |a p - a q| ≤ A * ‖p - q‖ * ‖p + q‖)
    (E : LieEst Lg) (E3 : LieEst3 Lg) {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G}
    (H : Hyp Lg g σ Y x v α) {u : (Ex → G) → ℝ} (hum : Measurable u) (hu0 : ∀ k, 0 ≤ u k)
    (hu1 : ∀ k, u k ≤ 1) :
    let η := etaK Lg E A σ g Y (Fintype.card Ex)
    (∫ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, u (htil Lg g x α (cEl Lg g x v α) y) * (Gauss.gw a y / Z)) ≤
        Real.exp η * ∫ y in Reg2 Lg g Y x v α (cEl Lg g x v α),
          u (fun e => Lg.expo (g • (v e + y e))) * (Gauss.gw a y / Z) ∧
    (∫ y in Reg2 Lg g Y x v α (cEl Lg g x v α),
          u (fun e => Lg.expo (g • (v e + y e))) * (Gauss.gw a y / Z)) ≤
        Real.exp η * ∫ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, u (htil Lg g x α (cEl Lg g x v α) y) * (Gauss.gw a y / Z) := by
  intro η
  have hp0 : ∀ y, 0 ≤ Gauss.gw a y / Z := fun y => by unfold Gauss.gw; positivity
  have hpm : Measurable (fun y => Gauss.gw a y / Z) := by
    unfold Gauss.gw
    exact (Real.measurable_exp.comp ((ha.const_mul (1 / 2)).neg)).div_const _
  have mE : Measurable (fun y : Ex → Lg.𝔤 => (fun e => Lg.expo (g • (v e + y e)) : Ex → G)) :=
    measurable_pi_iff.2 (fun e => Lg.expo_cont.measurable.comp
      ((measurable_const_smul g).comp ((measurable_pi_apply e).const_add _)))
  have m1 : Measurable (fun y : Ex → Lg.𝔤 => u (htil Lg g x α (cEl Lg g x v α) y) * (Gauss.gw a y / Z)) :=
    (hum.comp (meas_htil g x α _)).mul hpm
  have m2 : Measurable (fun y : Ex → Lg.𝔤 => u (fun e => Lg.expo (g • (v e + y e))) * (Gauss.gw a y / Z)) :=
    (hum.comp mE).mul hpm
  have b1 : ∀ y : Ex → Lg.𝔤, u (htil Lg g x α (cEl Lg g x v α) y) * (Gauss.gw a y / Z) ≤ Gauss.gw a y / Z :=
    fun y => mul_le_of_le_one_left (hp0 y) (hu1 _)
  have b2 : ∀ y : Ex → Lg.𝔤, u (fun e => Lg.expo (g • (v e + y e))) * (Gauss.gw a y / Z) ≤ Gauss.gw a y / Z :=
    fun y => mul_le_of_le_one_left (hp0 y) (hu1 _)
  have n1 : ∀ y : Ex → Lg.𝔤, 0 ≤ u (htil Lg g x α (cEl Lg g x v α) y) * (Gauss.gw a y / Z) :=
    fun y => mul_nonneg (hu0 _) (hp0 y)
  have n2 : ∀ y : Ex → Lg.𝔤, 0 ≤ u (fun e => Lg.expo (g • (v e + y e))) * (Gauss.gw a y / Z) :=
    fun y => mul_nonneg (hu0 _) (hp0 y)
  have lc := L_compare hj hCV hjb ha hZ hA haA E E3 H
    (F := fun k => ENNReal.ofReal (u k)) (ENNReal.measurable_ofReal.comp hum)
  simp only at lc
  have c1 : ∀ y : Ex → Lg.𝔤, ENNReal.ofReal (u (htil Lg g x α (cEl Lg g x v α) y)) *
      ENNReal.ofReal (Gauss.gw a y / Z) =
      ENNReal.ofReal (u (htil Lg g x α (cEl Lg g x v α) y) * (Gauss.gw a y / Z)) :=
    fun y => (ENNReal.ofReal_mul (hu0 _)).symm
  have c2 : ∀ y : Ex → Lg.𝔤, ENNReal.ofReal (u (fun e => Lg.expo (g • (v e + y e)))) *
      ENNReal.ofReal (Gauss.gw a y / Z) =
      ENNReal.ofReal (u (fun e => Lg.expo (g • (v e + y e))) * (Gauss.gw a y / Z)) :=
    fun y => (ENNReal.ofReal_mul (hu0 _)).symm
  simp_rw [c1, c2] at lc
  rw [lint_ofReal_integral hpint m1 n1 b1, lint_ofReal_integral hpint m2 n2 b2] at lc
  set κ := ENNReal.ofReal cG ^ Fintype.card Ex * ENNReal.ofReal (g ^ finrank ℝ (Ex → Lg.𝔤)) with hκ
  have hκ0 : κ ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.2 hcG).ne') ?_
    exact (ENNReal.ofReal_pos.2 (pow_pos H.g_pos _)).ne'
  have hκt : κ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have i1 : 0 ≤ ∫ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, u (htil Lg g x α (cEl Lg g x v α) y) * (Gauss.gw a y / Z) :=
    setIntegral_nonneg (measurableSet_le measurable_norm measurable_const) (fun y _ => n1 y)
  have i2 : 0 ≤ ∫ y in Reg2 Lg g Y x v α (cEl Lg g x v α),
      u (fun e => Lg.expo (g • (v e + y e))) * (Gauss.gw a y / Z) :=
    setIntegral_nonneg (meas_Reg2 g Y x v α _) (fun y _ => n2 y)
  obtain ⟨d1, d2⟩ := lc
  have cancel : ∀ q1 q2 e : ENNReal, κ * q1 ≤ e * (κ * q2) → q1 ≤ e * q2 := by
    intro q1 q2 e h
    rw [mul_left_comm] at h
    have hi : κ⁻¹ * κ = 1 := ENNReal.inv_mul_cancel hκ0 hκt
    calc q1 = κ⁻¹ * (κ * q1) := by rw [← mul_assoc, hi, one_mul]
      _ ≤ κ⁻¹ * (κ * (e * q2)) := by gcongr
      _ = e * q2 := by rw [← mul_assoc, hi, one_mul]
  have e1 := cancel _ _ _ d1
  have e2 := cancel _ _ _ d2
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at e1 e2
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le i2)).1 e1,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le i1)).1 e2⟩

end K3
end Lat3
end UVLean
