/- Reply 33, job K3: `PF1`, `PF2`. No `sorry`. -/
import LongTable.S13f3

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

/-- **PF1.** `κ ∫_{‖y‖≤Y} F(h̃ y) P(y) dy = ∫_S F(k) P(y¹ k) / Dj(α⁻¹ k c⁻¹) dλ(k)` -/
theorem PF1 {cG : ℝ} {j : Lg.𝔤 → ℝ} (hj : Measurable j) (hCV : CVhyp Lg Ex cG j)
    (E : LieEst Lg) (E3 : LieEst3 Lg) {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G}
    (H : Hyp Lg g σ Y x v α) {P : (Ex → Lg.𝔤) → ENNReal} (hP : Measurable P)
    {F : (Ex → G) → ENNReal} (hF : Measurable F) :
    ENNReal.ofReal cG ^ Fintype.card Ex * ENNReal.ofReal (g ^ finrank ℝ (Ex → Lg.𝔤)) *
      ∫⁻ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, F (htil Lg g x α (cEl Lg g x v α) y) * P y =
    ∫⁻ k in Sset Lg g Y x α (cEl Lg g x v α),
      F k * (P (Y1 Lg g x α (cEl Lg g x v α) k) *
        (Dj Lg j (fun e => (α e)⁻¹ * k e * (cEl Lg g x v α e)⁻¹))⁻¹) ∂(Measure.pi (fun _ : Ex => haarP G)) := by
  set c := cEl Lg g x v α with hc
  have mReg : MeasurableSet {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y} := measurableSet_le measurable_norm measurable_const
  set Φ : (Ex → Lg.𝔤) → ENNReal :=
    ({y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}).indicator (fun y => F (htil Lg g x α c y) * P y) with hΦ
  have mΦ : Measurable Φ :=
    ((hF.comp (meas_htil g x α c)).mul hP).indicator mReg
  have hsupp : ∀ y, Φ y ≠ 0 → ∀ e, ‖g • (x e + y e)‖ ≤ 1 / 8 := by
    intro y hy e
    have hy' : y ∈ {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y} := by
      by_contra hn
      exact hy (Set.indicator_of_notMem hn _)
    obtain ⟨h1, -⟩ := dist_htil E E3 H hy' e
    obtain ⟨h2, -⟩ := H.small_σ
    linarith
  have h1 := hCV g H.g_pos x Φ mΦ hsupp
  have e1 : ∫⁻ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, F (htil Lg g x α c y) * P y = ∫⁻ y, Φ y := by
    rw [hΦ, lintegral_indicator mReg]
  rw [e1, h1]
  have mdens := haarDens_meas Lg hj g x mΦ
  rw [lintegral_pi_translate Ex (fun e => (α e)⁻¹) (fun e => (c e)⁻¹) _ mdens]
  rw [← lintegral_indicator (meas_Sset g Y x α c)]
  refine lintegral_congr (fun k => ?_)
  unfold haarDens
  by_cases hk : k ∈ Sset Lg g Y x α c
  · rw [Set.indicator_of_mem hk]
    have hin : (fun e => (α e)⁻¹ * k e * (c e)⁻¹) ∈ Set.univ.pi (fun _ : Ex => Chart Lg) :=
      fun e _ => hk.1 e
    rw [Set.indicator_of_mem hin]
    have hY : (fun e => g⁻¹ • Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹) - x e) = Y1 Lg g x α c k := rfl
    simp only [hY]
    have hnorm : Y1 Lg g x α c k ∈ {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y} := hk.2
    rw [hΦ, Set.indicator_of_mem hnorm, htil_Y1 H.g_pos E3 hk.1]
    unfold Dj
    ring
  · rw [Set.indicator_of_notMem hk]
    by_cases hin : (fun e => (α e)⁻¹ * k e * (c e)⁻¹) ∈ Set.univ.pi (fun _ : Ex => Chart Lg)
    · rw [Set.indicator_of_mem hin]
      have hY : (fun e => g⁻¹ • Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹) - x e) = Y1 Lg g x α c k := rfl
      simp only [hY]
      have hnorm : Y1 Lg g x α c k ∉ {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y} := by
        intro hh; exact hk ⟨fun e => hin e (Set.mem_univ e), hh⟩
      rw [hΦ, Set.indicator_of_notMem hnorm]
      simp
    · rw [Set.indicator_of_notMem hin]

end K3
end Lat3
end UVLean
