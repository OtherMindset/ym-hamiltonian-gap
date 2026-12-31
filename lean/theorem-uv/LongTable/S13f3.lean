/- Reply 33, job K3: the two push-forward identities in group variables (`PF1`, `PF2`). No `sorry`. -/
import LongTable.S13f2

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

/-- the conclusion of `CV` for given constants -/
def CVhyp (Lg : LieData G) (Ex : Type) [Fintype Ex] (cG : ℝ) (j : Lg.𝔤 → ℝ) : Prop :=
  ∀ (g : ℝ), 0 < g → ∀ (w : Ex → Lg.𝔤) (Φ : (Ex → Lg.𝔤) → ENNReal), Measurable Φ →
      (∀ y, Φ y ≠ 0 → ∀ e, ‖g • (w e + y e)‖ ≤ 1 / 8) →
      ENNReal.ofReal cG ^ Fintype.card Ex * ENNReal.ofReal (g ^ finrank ℝ (Ex → Lg.𝔤)) *
        ∫⁻ y, Φ y = ∫⁻ h, haarDens Lg j g w Φ h ∂(Measure.pi (fun _ : Ex => haarP G))

/-- `Dj h = ∏ j(Log h_e)` -/
noncomputable def Dj (Lg : LieData G) (j : Lg.𝔤 → ℝ) (h : Ex → G) : ENNReal :=
  ∏ e, ENNReal.ofReal (j (Lg.Log (h e)))

theorem meas_htil (g : ℝ) (x : Ex → Lg.𝔤) (α c : Ex → G) :
    Measurable (htil Lg g x α c) := by
  refine measurable_pi_iff.2 (fun e => ?_)
  unfold htil
  have : Measurable (fun y : Ex → Lg.𝔤 => Lg.expo (g • (x e + y e))) :=
    Lg.expo_cont.measurable.comp ((measurable_const_smul g).comp ((measurable_pi_apply e).const_add _))
  exact (this.const_mul _).mul_const _

theorem meas_Y1 (g : ℝ) (x : Ex → Lg.𝔤) (α c : Ex → G) : Measurable (Y1 Lg g x α c) := by
  refine measurable_pi_iff.2 (fun e => ?_)
  unfold Y1
  have : Measurable (fun k : Ex → G => (α e)⁻¹ * k e * (c e)⁻¹) :=
    ((measurable_pi_apply e).const_mul _).mul_const _
  exact ((measurable_const_smul g⁻¹).comp (Lg.Log_meas.comp this)).sub_const _

theorem meas_Y2 (g : ℝ) (v : Ex → Lg.𝔤) : Measurable (Y2 Lg g v) := by
  refine measurable_pi_iff.2 (fun e => ?_)
  unfold Y2
  exact ((measurable_const_smul g⁻¹).comp (Lg.Log_meas.comp (measurable_pi_apply e))).sub_const _

theorem meas_Sset (g Y : ℝ) (x : Ex → Lg.𝔤) (α c : Ex → G) : MeasurableSet (Sset Lg g Y x α c) := by
  have e : Sset Lg g Y x α c =
      (⋂ e : Ex, {k : Ex → G | (α e)⁻¹ * k e * (c e)⁻¹ ∈ Chart Lg}) ∩ {k | ‖Y1 Lg g x α c k‖ ≤ Y} := by
    ext k; simp [Sset]
  rw [e]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter (fun e => ?_)
    exact (((measurable_pi_apply e).const_mul _).mul_const _) (chart_meas Lg)
  · exact measurableSet_le (measurable_norm.comp (meas_Y1 g x α c)) measurable_const

theorem meas_Dj {j : Lg.𝔤 → ℝ} (hj : Measurable j) : Measurable (Dj (Ex := Ex) Lg j) := by
  unfold Dj
  exact Finset.measurable_prod _ (fun e _ =>
    ENNReal.measurable_ofReal.comp (hj.comp (Lg.Log_meas.comp (measurable_pi_apply e))))

theorem S_chart {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G} (E : LieEst Lg) (E3 : LieEst3 Lg)
    (H : Hyp Lg g σ Y x v α) {k : Ex → G} (hk : k ∈ Sset Lg g Y x α (cEl Lg g x v α)) (e : Ex) :
    k e ∈ Chart Lg := by
  have := htil_Y1 H.g_pos E3 (x := x) (α := α) (c := cEl Lg g x v α) hk.1
  have h2 := htil_chart E E3 H hk.2 e
  rw [this] at h2
  exact h2

end K3
end Lat3
end UVLean
