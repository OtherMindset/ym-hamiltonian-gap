/- Reply 33, job K3: the change of variables from Lebesgue measure to Haar measure (`CV`). No `sorry`. -/
import LongTable.S13e5
import LongTable.S13e7
import LongTable.S10a1

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] (Lg : LieData G)

/-- the chart in the group variable -/
def Chart : Set G := {h | Lg.dist1 h < 1 / 4 ∧ ‖Lg.Log h‖ ≤ 1 / 8}

/-- the Haar-side density: `Φ(g⁻¹ Log h − w) / ∏ j(Log h_e)` on the chart -/
noncomputable def haarDens {Ex : Type} [Fintype Ex] (j : Lg.𝔤 → ℝ) (g : ℝ) (w : Ex → Lg.𝔤)
    (Φ : (Ex → Lg.𝔤) → ENNReal) : (Ex → G) → ENNReal :=
  (Set.univ.pi fun _ : Ex => Chart Lg).indicator
    (fun h => Φ (fun e => g⁻¹ • Lg.Log (h e) - w e) * (∏ e, ENNReal.ofReal (j (Lg.Log (h e))))⁻¹)

theorem chart_meas : MeasurableSet (Chart Lg) :=
  (measurableSet_lt Lg.dist1_cont.measurable measurable_const).inter
    (measurableSet_le Lg.Log_meas.norm measurable_const)

theorem haarDens_meas {Ex : Type} [Fintype Ex] {j : Lg.𝔤 → ℝ} (hj : Measurable j) (g : ℝ)
    (w : Ex → Lg.𝔤) {Φ : (Ex → Lg.𝔤) → ENNReal} (hΦ : Measurable Φ) :
    Measurable (haarDens Lg j g w Φ) := by
  unfold haarDens
  refine Measurable.indicator ?_ (MeasurableSet.univ_pi (fun _ => chart_meas Lg))
  have hY : Measurable (fun h : Ex → G => (fun e => g⁻¹ • Lg.Log (h e) - w e : Ex → Lg.𝔤)) :=
    measurable_pi_iff.2 (fun e =>
      ((measurable_const_smul g⁻¹).comp (Lg.Log_meas.comp (measurable_pi_apply e))).sub_const _)
  refine (hΦ.comp hY).mul ?_
  refine (Finset.measurable_prod _ (fun e _ => ?_)).inv
  exact ENNReal.measurable_ofReal.comp (hj.comp (Lg.Log_meas.comp (measurable_pi_apply e)))

/-- **CV.** `κ ∫Φ = ∫ haarDens dλ`, with `κ = cG^n g^N`. -/
theorem CV (E3 : LieEst3 Lg) (Ex : Type) [Fintype Ex] (hJ : LieJac Lg) :
    ∃ (cG : ℝ) (j : Lg.𝔤 → ℝ), 0 < cG ∧ Measurable j ∧
    (∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → 0 < j y ∧ |Real.log (j y)| ≤ ‖y‖ ^ 2) ∧
    ∀ (g : ℝ), 0 < g → ∀ (w : Ex → Lg.𝔤) (Φ : (Ex → Lg.𝔤) → ENNReal), Measurable Φ →
      (∀ y, Φ y ≠ 0 → ∀ e, ‖g • (w e + y e)‖ ≤ 1 / 8) →
      ENNReal.ofReal cG ^ Fintype.card Ex * ENNReal.ofReal (g ^ finrank ℝ (Ex → Lg.𝔤)) *
        ∫⁻ y, Φ y = ∫⁻ h, haarDens Lg j g w Φ h ∂(Measure.pi (fun _ : Ex => haarP G)) := by
  obtain ⟨cG, j, hc, hj, hjb, -, -, hP⟩ := P_product Lg Ex hJ
  refine ⟨cG, j, hc, hj, hjb, ?_⟩
  intro g hg w Φ hΦ hsupp
  have hdm := haarDens_meas Lg hj g w hΦ
  have hsub : ∀ k, haarDens Lg j g w Φ k ≠ 0 → ∀ e, Lg.dist1 (k e) < 1 / 4 ∧ ‖Lg.Log (k e)‖ ≤ 1 / 8 := by
    intro k hk e
    by_contra hc'
    apply hk
    unfold haarDens
    refine Set.indicator_of_notMem (fun hm => hc' ?_) _
    exact hm e (Set.mem_univ e)
  rw [hP _ hdm hsub]
  -- evaluate on the box
  have hB : ∀ z : Ex → Lg.𝔤, z ∈ Set.univ.pi (fun _ : Ex => {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}) →
      haarDens Lg j g w Φ (fun e => Lg.expo (z e)) * ∏ e, ENNReal.ofReal (j (z e)) =
        Φ (fun e => g⁻¹ • z e - w e) := by
    intro z hz
    have hz' : ∀ e, ‖z e‖ ≤ 1 / 8 := fun e => hz e (Set.mem_univ e)
    have hin : (fun e => Lg.expo (z e)) ∈ Set.univ.pi (fun _ : Ex => Chart Lg) :=
      fun e _ => ⟨E3.dist_expo_lt _ (hz' e), by rw [E3.Log_expo _ (hz' e)]; exact hz' e⟩
    unfold haarDens
    rw [Set.indicator_of_mem hin]
    have hlog : ∀ e, Lg.Log (Lg.expo (z e)) = z e := fun e => E3.Log_expo _ (hz' e)
    simp_rw [hlog]
    have h0 : ∏ e, ENNReal.ofReal (j (z e)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun e _ => (ENNReal.ofReal_pos.2 (hjb _ (hz' e)).1).ne')
    have htop : ∏ e, ENNReal.ofReal (j (z e)) ≠ ⊤ :=
      (ENNReal.prod_lt_top (fun e _ => ENNReal.ofReal_lt_top)).ne
    rw [mul_assoc, ENNReal.inv_mul_cancel h0 htop, mul_one]
  have mpiB : MeasurableSet (Set.univ.pi (fun _ : Ex => {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8})) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_le measurable_norm measurable_const)
  have hΨm : Measurable (fun z : Ex → Lg.𝔤 => Φ (fun e => g⁻¹ • z e - w e)) :=
    hΦ.comp (measurable_pi_iff.2 (fun e => ((measurable_const_smul g⁻¹).comp (measurable_pi_apply e)).sub_const _))
  rw [setLIntegral_congr_fun mpiB hB]
  have hsupp2 : Function.support (fun z : Ex → Lg.𝔤 => Φ (fun e => g⁻¹ • z e - w e)) ⊆
      Set.univ.pi (fun _ : Ex => {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}) := by
    intro z hz e _
    have := hsupp _ hz e
    have e1 : g • (w e + (g⁻¹ • z e - w e)) = z e := by
      rw [add_sub_cancel, smul_inv_smul₀ hg.ne']
    rw [e1] at this
    exact this
  rw [setLIntegral_eq_of_support_subset hsupp2]
  have := lintegral_scale_shift (volume : Measure (Ex → Lg.𝔤)) g hg w Φ hΦ
  rw [mul_assoc, this]
  rfl

end Lat3
end UVLean
