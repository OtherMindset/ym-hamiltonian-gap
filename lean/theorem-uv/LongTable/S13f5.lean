/- Reply 33, job K3: `PF2`. No `sorry`. -/
import LongTable.S13f4

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

/-- the region `S₂` in the Gaussian variable -/
def Reg2 (Lg : LieData G) (g Y : ℝ) (x v : Ex → Lg.𝔤) (α c : Ex → G) : Set (Ex → Lg.𝔤) :=
  {y | (∀ e, ‖g • (v e + y e)‖ ≤ 1 / 8) ∧
    (fun e => Lg.expo (g • (v e + y e))) ∈ Sset Lg g Y x α c}

theorem meas_Reg2 (g Y : ℝ) (x v : Ex → Lg.𝔤) (α c : Ex → G) : MeasurableSet (Reg2 Lg g Y x v α c) := by
  have mE : Measurable (fun y : Ex → Lg.𝔤 => (fun e => Lg.expo (g • (v e + y e)) : Ex → G)) :=
    measurable_pi_iff.2 (fun e => Lg.expo_cont.measurable.comp
      ((measurable_const_smul g).comp ((measurable_pi_apply e).const_add _)))
  have e : Reg2 Lg g Y x v α c = (⋂ e : Ex, {y : Ex → Lg.𝔤 | ‖g • (v e + y e)‖ ≤ 1 / 8}) ∩
      (fun y : Ex → Lg.𝔤 => (fun e => Lg.expo (g • (v e + y e)) : Ex → G)) ⁻¹' (Sset Lg g Y x α c) := by
    ext y; simp [Reg2]
  rw [e]
  refine MeasurableSet.inter ?_ (mE (meas_Sset g Y x α c))
  refine MeasurableSet.iInter (fun e => ?_)
  exact measurableSet_le (measurable_norm.comp ((measurable_const_smul g).comp
    ((measurable_pi_apply e).const_add _))) measurable_const

/-- **PF2.** `κ ∫_{S₂} F(expo g(y+v)) P(y) dy = ∫_S F(k) P(y² k) / Dj(k) dλ(k)` -/
theorem PF2 {cG : ℝ} {j : Lg.𝔤 → ℝ} (hj : Measurable j) (hCV : CVhyp Lg Ex cG j)
    (E : LieEst Lg) (E3 : LieEst3 Lg) {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G}
    (H : Hyp Lg g σ Y x v α) {P : (Ex → Lg.𝔤) → ENNReal} (hP : Measurable P)
    {F : (Ex → G) → ENNReal} (hF : Measurable F) :
    ENNReal.ofReal cG ^ Fintype.card Ex * ENNReal.ofReal (g ^ finrank ℝ (Ex → Lg.𝔤)) *
      ∫⁻ y in Reg2 Lg g Y x v α (cEl Lg g x v α),
        F (fun e => Lg.expo (g • (v e + y e))) * P y =
    ∫⁻ k in Sset Lg g Y x α (cEl Lg g x v α),
      F k * (P (Y2 Lg g v k) * (Dj Lg j k)⁻¹) ∂(Measure.pi (fun _ : Ex => haarP G)) := by
  set c := cEl Lg g x v α with hc
  have mReg := meas_Reg2 (Lg := Lg) g Y x v α c
  have mE : Measurable (fun y : Ex → Lg.𝔤 => (fun e => Lg.expo (g • (v e + y e)) : Ex → G)) :=
    measurable_pi_iff.2 (fun e => Lg.expo_cont.measurable.comp
      ((measurable_const_smul g).comp ((measurable_pi_apply e).const_add _)))
  set Φ : (Ex → Lg.𝔤) → ENNReal :=
    (Reg2 Lg g Y x v α c).indicator (fun y => F (fun e => Lg.expo (g • (v e + y e))) * P y) with hΦ
  have mΦ : Measurable Φ := ((hF.comp mE).mul hP).indicator mReg
  have hsupp : ∀ y, Φ y ≠ 0 → ∀ e, ‖g • (v e + y e)‖ ≤ 1 / 8 := by
    intro y hy e
    have hy' : y ∈ Reg2 Lg g Y x v α c := by
      by_contra hn
      exact hy (Set.indicator_of_notMem hn _)
    exact hy'.1 e
  have h1 := hCV g H.g_pos v Φ mΦ hsupp
  have e1 : ∫⁻ y in Reg2 Lg g Y x v α c, F (fun e => Lg.expo (g • (v e + y e))) * P y = ∫⁻ y, Φ y := by
    rw [hΦ, lintegral_indicator mReg]
  rw [e1, h1]
  have mdens := haarDens_meas Lg hj g v mΦ
  rw [← lintegral_indicator (meas_Sset g Y x α c)]
  refine lintegral_congr (fun k => ?_)
  unfold haarDens
  by_cases hk : k ∈ Sset Lg g Y x α c
  · rw [Set.indicator_of_mem hk]
    have hin : k ∈ Set.univ.pi (fun _ : Ex => Chart Lg) := fun e _ => S_chart E E3 H hk e
    rw [Set.indicator_of_mem hin]
    have hY : (fun e => g⁻¹ • Lg.Log (k e) - v e) = Y2 Lg g v k := rfl
    simp only [hY]
    have hE : (fun e => Lg.expo (g • (v e + Y2 Lg g v k e))) = k := by
      funext e
      have e1 : g • (v e + Y2 Lg g v k e) = Lg.Log (k e) := by
        unfold Y2; rw [add_sub_cancel, smul_inv_smul₀ H.g_pos.ne']
      rw [e1, Lg.expo_Log _ (hin e (Set.mem_univ e)).1]
    have hmem : Y2 Lg g v k ∈ Reg2 Lg g Y x v α c := by
      refine ⟨fun e => ?_, by rw [hE]; exact hk⟩
      have e1 : g • (v e + Y2 Lg g v k e) = Lg.Log (k e) := by
        unfold Y2; rw [add_sub_cancel, smul_inv_smul₀ H.g_pos.ne']
      rw [e1]; exact (hin e (Set.mem_univ e)).2
    rw [hΦ, Set.indicator_of_mem hmem, hE]
    unfold Dj
    ring
  · rw [Set.indicator_of_notMem hk]
    by_cases hin : k ∈ Set.univ.pi (fun _ : Ex => Chart Lg)
    · rw [Set.indicator_of_mem hin]
      have hY : (fun e => g⁻¹ • Lg.Log (k e) - v e) = Y2 Lg g v k := rfl
      simp only [hY]
      have hE : (fun e => Lg.expo (g • (v e + Y2 Lg g v k e))) = k := by
        funext e
        have e1 : g • (v e + Y2 Lg g v k e) = Lg.Log (k e) := by
          unfold Y2; rw [add_sub_cancel, smul_inv_smul₀ H.g_pos.ne']
        rw [e1, Lg.expo_Log _ (hin e (Set.mem_univ e)).1]
      have hmem : Y2 Lg g v k ∉ Reg2 Lg g Y x v α c := by
        intro hh; apply hk; have := hh.2; rw [hE] at this; exact this
      rw [hΦ, Set.indicator_of_notMem hmem]
      simp
    · rw [Set.indicator_of_notMem hin]

end K3
end Lat3
end UVLean
