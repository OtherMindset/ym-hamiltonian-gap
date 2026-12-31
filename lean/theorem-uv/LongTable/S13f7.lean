/- Reply 33, job K3: Step 3, comparison of the two densities on `S`. No `sorry`. -/
import LongTable.S13f6

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

/-- the common exponent `η` -/
noncomputable def etaK (Lg : LieData G) (E : LieEst Lg) (A σ g Y : ℝ) (n : ℕ) : ℝ :=
  (1 / 2) * A * (Kd Lg E * (σ ^ 2 / g)) * (2 * Y + Kd Lg E * (σ ^ 2 / g)) +
    n * (σ ^ 2 * (1 + 25 * kap0 Lg ^ 2))

/-- the real density on the `y¹` side -/
noncomputable def rG1 (Lg : LieData G) (j : Lg.𝔤 → ℝ) (a : (Ex → Lg.𝔤) → ℝ) (Z : ℝ) (g : ℝ)
    (x : Ex → Lg.𝔤) (α c : Ex → G) (k : Ex → G) : ℝ :=
  Gauss.gw a (Y1 Lg g x α c k) / Z / ∏ e, j (Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹))

/-- the real density on the `y²` side -/
noncomputable def rG2 (Lg : LieData G) (j : Lg.𝔤 → ℝ) (a : (Ex → Lg.𝔤) → ℝ) (Z : ℝ) (g : ℝ)
    (v : Ex → Lg.𝔤) (k : Ex → G) : ℝ :=
  Gauss.gw a (Y2 Lg g v k) / Z / ∏ e, j (Lg.Log (k e))

theorem ratio_core {j : Lg.𝔤 → ℝ} {a : (Ex → Lg.𝔤) → ℝ} {Z : ℝ} (hZ : 0 < Z)
    {y1 y2 : Ex → Lg.𝔤} {u w : Ex → Lg.𝔤} {η : ℝ}
    (hj : ∀ z : Lg.𝔤, ‖z‖ ≤ 1 / 8 → 0 < j z ∧ |Real.log (j z)| ≤ ‖z‖ ^ 2)
    (hu : ∀ e, ‖u e‖ ≤ 1 / 8) (hw : ∀ e, ‖w e‖ ≤ 1 / 8)
    (hη : (1 / 2) * |a y1 - a y2| + ∑ e, (‖u e‖ ^ 2 + ‖w e‖ ^ 2) ≤ η) :
    Gauss.gw a y1 / Z / ∏ e, j (u e) ≤ Real.exp η * (Gauss.gw a y2 / Z / ∏ e, j (w e)) := by
  have hjpos : ∀ e, 0 < j (u e) := fun e => (hj _ (hu e)).1
  have hjposw : ∀ e, 0 < j (w e) := fun e => (hj _ (hw e)).1
  have hpu : ∏ e, j (u e) = Real.exp (∑ e, Real.log (j (u e))) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl (fun e _ => (Real.exp_log (hjpos e)).symm)
  have hpw : ∏ e, j (w e) = Real.exp (∑ e, Real.log (j (w e))) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl (fun e _ => (Real.exp_log (hjposw e)).symm)
  rw [hpu, hpw]
  unfold Gauss.gw
  have s1 : |∑ e, Real.log (j (u e))| ≤ ∑ e, ‖u e‖ ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun e _ => (hj _ (hu e)).2))
  have s2 : |∑ e, Real.log (j (w e))| ≤ ∑ e, ‖w e‖ ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun e _ => (hj _ (hw e)).2))
  have s3 : ∑ e, (‖u e‖ ^ 2 + ‖w e‖ ^ 2) = ∑ e, ‖u e‖ ^ 2 + ∑ e, ‖w e‖ ^ 2 := Finset.sum_add_distrib
  have hA := neg_abs_le (a y1 - a y2)
  have hA2 := le_abs_self (a y1 - a y2)
  rw [abs_le] at s1 s2
  set Su := ∑ e, Real.log (j (u e))
  set Sw := ∑ e, Real.log (j (w e))
  have lhs : Real.exp (-((1 / 2) * a y1)) / Z / Real.exp Su = Real.exp (-((1 / 2) * a y1) - Su) / Z := by
    rw [Real.exp_sub]; field_simp
  have rhs : Real.exp η * (Real.exp (-((1 / 2) * a y2)) / Z / Real.exp Sw) =
      Real.exp (η + (-((1 / 2) * a y2) - Sw)) / Z := by
    rw [Real.exp_add, Real.exp_sub]; field_simp
  rw [lhs, rhs]
  apply div_le_div_of_nonneg_right _ hZ.le
  apply Real.exp_le_exp.2
  nlinarith [s1.1, s1.2, s2.1, s2.2, s3, hη, hA, hA2]

end K3
end Lat3
end UVLean
