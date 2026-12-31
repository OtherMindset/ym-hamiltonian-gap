/- Reply 33, job K3: lemma P, the product form of `LieJac`. No `sorry`. -/
import LongTable.S13e4

open MeasureTheory MeasureTheory.Measure

namespace UVLean
namespace Lat3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] (Lg : LieData G)

theorem ball_finite : (volume : Measure Lg.𝔤) {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8} < ⊤ := by
  have : {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8} = Metric.closedBall (0 : Lg.𝔤) (1 / 8) := by
    ext y; simp
  rw [this]
  exact measure_closedBall_lt_top

theorem nu_finite {cG : ℝ} {j : Lg.𝔤 → ℝ} (hj : Measurable j)
    (hjb : ∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → 0 < j y ∧ |Real.log (j y)| ≤ ‖y‖ ^ 2) :
    IsFiniteMeasure (ENNReal.ofReal cG • ((volume.restrict {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}).withDensity
        (fun y => ENNReal.ofReal (j y)))) := by
  have mB : MeasurableSet {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8} := measurableSet_le measurable_norm measurable_const
  have mρ : Measurable (fun y => ENNReal.ofReal (j y)) := ENNReal.measurable_ofReal.comp hj
  have hfin : ∫⁻ y in {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}, ENNReal.ofReal (j y) ≠ ⊤ := by
    have hle : ∫⁻ y in {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}, ENNReal.ofReal (j y) ≤
        ∫⁻ y in {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}, ENNReal.ofReal (Real.exp (1 / 64)) := by
      refine setLIntegral_mono measurable_const (fun y hy => ?_)
      apply ENNReal.ofReal_le_ofReal
      obtain ⟨hp, hl⟩ := hjb y hy
      have hy2 : ‖y‖ ^ 2 ≤ 1 / 64 := by nlinarith [norm_nonneg y, show ‖y‖ ≤ 1 / 8 from hy]
      calc j y = Real.exp (Real.log (j y)) := (Real.exp_log hp).symm
        _ ≤ Real.exp (1 / 64) := Real.exp_le_exp.2 ((le_abs_self _).trans (hl.trans hy2))
    rw [setLIntegral_const] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ball_finite Lg).ne) hle
  haveI : IsFiniteMeasure ((volume.restrict {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}).withDensity
        (fun y => ENNReal.ofReal (j y))) := isFiniteMeasure_withDensity hfin
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- **P.** the product form of `LieJac`, with the same constants `cG`, `j`. -/
theorem P_product (E : Type) [Fintype E] (hJ : LieJac Lg) :
    ∃ (cG : ℝ) (j : Lg.𝔤 → ℝ), 0 < cG ∧ Measurable j ∧
    (∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → 0 < j y ∧ |Real.log (j y)| ≤ ‖y‖ ^ 2) ∧
    (∀ (h : G) (y : Lg.𝔤), j (Lg.Ad h y) = j y) ∧ (∀ y : Lg.𝔤, j (-y) = j y) ∧
    ∀ f : (E → G) → ENNReal, Measurable f →
      (∀ k, f k ≠ 0 → ∀ e, Lg.dist1 (k e) < 1 / 4 ∧ ‖Lg.Log (k e)‖ ≤ 1 / 8) →
      ∫⁻ k, f k ∂(Measure.pi (fun _ : E => haarP G)) =
        ENNReal.ofReal cG ^ Fintype.card E *
          ∫⁻ z in Set.univ.pi (fun _ : E => {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}),
            f (fun e => Lg.expo (z e)) * ∏ e, ENNReal.ofReal (j (z e)) := by
  obtain ⟨cG, j, hc, hj, hjb, hjA, hjn, hf⟩ := hJ
  refine ⟨cG, j, hc, hj, hjb, hjA, hjn, ?_⟩
  intro f hfm hsupp
  set Ch : Set G := {h | Lg.dist1 h < 1 / 4 ∧ ‖Lg.Log h‖ ≤ 1 / 8} with hCh
  set B : Set Lg.𝔤 := {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8} with hB
  have mCh : MeasurableSet Ch :=
    (measurableSet_lt Lg.dist1_cont.measurable measurable_const).inter
      (measurableSet_le Lg.Log_meas.norm measurable_const)
  have mB : MeasurableSet B := measurableSet_le measurable_norm measurable_const
  have mρ : Measurable (fun y => ENNReal.ofReal (j y)) := ENNReal.measurable_ofReal.comp hj
  have hM := haar_restrict_chart Lg hc hj hf
  set ν : Measure Lg.𝔤 := ENNReal.ofReal cG • ((volume.restrict B).withDensity
        (fun y => ENNReal.ofReal (j y))) with hν
  haveI : IsFiniteMeasure ν := nu_finite Lg hj hjb
  set F : (E → Lg.𝔤) → (E → G) := fun z e => Lg.expo (z e) with hF
  have mF : Measurable F := measurable_pi_iff.2 (fun e => Lg.expo_cont.measurable.comp (measurable_pi_apply e))
  have hsub : Function.support f ⊆ Set.univ.pi (fun _ : E => Ch) := by
    intro k hk e _
    exact hsupp k hk e
  have mpiCh : MeasurableSet (Set.univ.pi (fun _ : E => Ch)) := MeasurableSet.univ_pi (fun _ => mCh)
  -- step a, b
  have ha : ∫⁻ k, f k ∂(Measure.pi (fun _ : E => haarP G)) =
      ∫⁻ k in Set.univ.pi (fun _ : E => Ch), f k ∂(Measure.pi (fun _ : E => haarP G)) :=
    (setLIntegral_eq_of_support_subset hsub).symm
  have hb : (Measure.pi (fun _ : E => haarP G)).restrict (Set.univ.pi (fun _ : E => Ch)) =
      (Measure.map F (Measure.pi (fun _ : E => ν))).restrict (Set.univ.pi (fun _ : E => Ch)) := by
    rw [restrict_pi_pi, hM, ← restrict_pi_pi, Measure.pi_map_pi (fun _ => Lg.expo_cont.measurable.aemeasurable)]
  rw [ha]
  rw [hb]
  rw [setLIntegral_eq_of_support_subset hsub, lintegral_map hfm mF]
  have hd : Measure.pi (fun _ : E => ν) = ENNReal.ofReal cG ^ Fintype.card E •
      (Measure.pi (fun _ : E => volume.restrict B)).withDensity (fun z => ∏ e, ENNReal.ofReal (j (z e))) :=
    pi_smul_withDensity E (volume.restrict B) (fun y => ENNReal.ofReal (j y)) mρ (ENNReal.ofReal cG)
  have mprod : Measurable (fun z : E → Lg.𝔤 => ∏ e, ENNReal.ofReal (j (z e))) :=
    Finset.measurable_prod _ (fun e _ => mρ.comp (measurable_pi_apply e))
  have hw := lintegral_withDensity_eq_lintegral_mul (Measure.pi (fun _ : E => volume.restrict B)) mprod (hfm.comp mF)
  simp only [Function.comp] at hw
  rw [hd, lintegral_smul_measure, smul_eq_mul, hw,
    ← restrict_pi_pi (fun _ : E => (volume : Measure Lg.𝔤)) (fun _ => B)]
  congr 1
  have hv : (volume : Measure (E → Lg.𝔤)) = Measure.pi (fun _ : E => (volume : Measure Lg.𝔤)) := volume_pi
  rw [hv]
  refine lintegral_congr (fun z => ?_)
  simp only [Pi.mul_apply, Function.comp, mul_comm]
  rfl

end Lat3
end UVLean
