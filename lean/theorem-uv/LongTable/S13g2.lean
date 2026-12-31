/- Reply 33, job K3: `κ L₁ ≤ e^η κ L₂` and `κ L₂ ≤ e^η κ L₁`. No `sorry`. -/
import LongTable.S13g1

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

theorem L_compare {cG : ℝ} {j : Lg.𝔤 → ℝ} (hj : Measurable j) (hCV : CVhyp Lg Ex cG j)
    (hjb : ∀ z : Lg.𝔤, ‖z‖ ≤ 1 / 8 → 0 < j z ∧ |Real.log (j z)| ≤ ‖z‖ ^ 2)
    {a : (Ex → Lg.𝔤) → ℝ} (ha : Measurable a) {Z : ℝ} (hZ : 0 < Z) {A : ℝ} (hA : 0 ≤ A)
    (haA : ∀ p q, |a p - a q| ≤ A * ‖p - q‖ * ‖p + q‖)
    (E : LieEst Lg) (E3 : LieEst3 Lg) {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G}
    (H : Hyp Lg g σ Y x v α) {F : (Ex → G) → ENNReal} (hF : Measurable F) :
    let κ := ENNReal.ofReal cG ^ Fintype.card Ex * ENNReal.ofReal (g ^ finrank ℝ (Ex → Lg.𝔤))
    let P : (Ex → Lg.𝔤) → ENNReal := fun y => ENNReal.ofReal (Gauss.gw a y / Z)
    let η := etaK Lg E A σ g Y (Fintype.card Ex)
    κ * ∫⁻ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, F (htil Lg g x α (cEl Lg g x v α) y) * P y ≤
        ENNReal.ofReal (Real.exp η) *
          (κ * ∫⁻ y in Reg2 Lg g Y x v α (cEl Lg g x v α),
            F (fun e => Lg.expo (g • (v e + y e))) * P y) ∧
    κ * ∫⁻ y in Reg2 Lg g Y x v α (cEl Lg g x v α),
            F (fun e => Lg.expo (g • (v e + y e))) * P y ≤
        ENNReal.ofReal (Real.exp η) *
          (κ * ∫⁻ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, F (htil Lg g x α (cEl Lg g x v α) y) * P y) := by
  intro κ P η
  have hPm : Measurable P := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold Gauss.gw
    exact ((Real.measurable_exp.comp ((ha.const_mul (1 / 2)).neg)).div_const _)
  have mS := meas_Sset (Lg := Lg) g Y x α (cEl Lg g x v α)
  have p1 := PF1 hj hCV E E3 H hPm hF
  have p2 := PF2 hj hCV E E3 H hPm hF
  refine ⟨?_, ?_⟩
  · rw [p1, p2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' mS (fun k hk => ?_)
    have c := density_cmp hZ hA haA hjb E E3 H hk
    rw [G1_eq hjb hZ E E3 H hk, G2_eq hjb hZ E E3 H hk]
    calc F k * ENNReal.ofReal (rG1 Lg j a Z g x α (cEl Lg g x v α) k)
        ≤ F k * (ENNReal.ofReal (Real.exp η) * ENNReal.ofReal (rG2 Lg j a Z g v k)) := by
          gcongr
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal c.1
      _ = _ := by ring
  · rw [p1, p2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' mS (fun k hk => ?_)
    have c := density_cmp hZ hA haA hjb E E3 H hk
    rw [G1_eq hjb hZ E E3 H hk, G2_eq hjb hZ E E3 H hk]
    calc F k * ENNReal.ofReal (rG2 Lg j a Z g v k)
        ≤ F k * (ENNReal.ofReal (Real.exp η) * ENNReal.ofReal (rG1 Lg j a Z g x α (cEl Lg g x v α) k)) := by
          gcongr
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal c.2
      _ = _ := by ring

end K3
end Lat3
end UVLean
