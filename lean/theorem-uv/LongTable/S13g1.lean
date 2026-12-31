/- Reply 33, job K3: the two Gaussian integrals compared through `S`. No `sorry`. -/
import LongTable.S13f8

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

theorem log_sizes {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G} (E : LieEst Lg) (E3 : LieEst3 Lg)
    (H : Hyp Lg g σ Y x v α) {k : Ex → G} (hk : k ∈ Sset Lg g Y x α (cEl Lg g x v α)) (e : Ex) :
    ‖Lg.Log ((α e)⁻¹ * k e * ((cEl Lg g x v α) e)⁻¹)‖ ≤ 1 / 8 ∧ ‖Lg.Log (k e)‖ ≤ 1 / 8 := by
  have hg := H.g_pos
  constructor
  · have e1 : Lg.Log ((α e)⁻¹ * k e * ((cEl Lg g x v α) e)⁻¹) =
        g • (x e + Y1 Lg g x α (cEl Lg g x v α) k e) := by
      unfold Y1; rw [add_sub_cancel, smul_inv_smul₀ hg.ne']
    rw [e1]
    exact (dist_htil E E3 H hk.2 e).1.trans (by linarith [H.small_σ.1, H.σ_nonneg])
  · have h1 := dist_k E E3 H hk e
    have h2 : Lg.dist1 (k e) < 1 / 4 := by linarith [H.small_σ.1]
    exact ((Blk.Log_le_dist Lg _ h2).trans (mul_le_mul_of_nonneg_left h1 (kap0_nonneg Lg))).trans
      H.small_σ.2

theorem G1_eq {j : Lg.𝔤 → ℝ} (hjb : ∀ z : Lg.𝔤, ‖z‖ ≤ 1 / 8 → 0 < j z ∧ |Real.log (j z)| ≤ ‖z‖ ^ 2)
    {a : (Ex → Lg.𝔤) → ℝ} {Z : ℝ} (hZ : 0 < Z)
    (E : LieEst Lg) (E3 : LieEst3 Lg) {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G}
    (H : Hyp Lg g σ Y x v α) {k : Ex → G} (hk : k ∈ Sset Lg g Y x α (cEl Lg g x v α)) :
    ENNReal.ofReal (Gauss.gw a (Y1 Lg g x α (cEl Lg g x v α) k) / Z) *
      (Dj Lg j (fun e => (α e)⁻¹ * k e * ((cEl Lg g x v α) e)⁻¹))⁻¹ =
    ENNReal.ofReal (rG1 Lg j a Z g x α (cEl Lg g x v α) k) := by
  have hpos : ∀ e, 0 < j (Lg.Log ((α e)⁻¹ * k e * ((cEl Lg g x v α) e)⁻¹)) :=
    fun e => (hjb _ (log_sizes E E3 H hk e).1).1
  have hP : 0 < ∏ e, j (Lg.Log ((α e)⁻¹ * k e * ((cEl Lg g x v α) e)⁻¹)) :=
    Finset.prod_pos (fun e _ => hpos e)
  unfold Dj rG1
  rw [← ENNReal.ofReal_prod_of_nonneg (fun e _ => (hpos e).le), ← ENNReal.ofReal_inv_of_pos hP,
    ← ENNReal.ofReal_mul (by unfold Gauss.gw; positivity)]
  simp only [div_eq_mul_inv]

theorem G2_eq {j : Lg.𝔤 → ℝ} (hjb : ∀ z : Lg.𝔤, ‖z‖ ≤ 1 / 8 → 0 < j z ∧ |Real.log (j z)| ≤ ‖z‖ ^ 2)
    {a : (Ex → Lg.𝔤) → ℝ} {Z : ℝ} (hZ : 0 < Z)
    (E : LieEst Lg) (E3 : LieEst3 Lg) {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G}
    (H : Hyp Lg g σ Y x v α) {k : Ex → G} (hk : k ∈ Sset Lg g Y x α (cEl Lg g x v α)) :
    ENNReal.ofReal (Gauss.gw a (Y2 Lg g v k) / Z) * (Dj Lg j k)⁻¹ =
    ENNReal.ofReal (rG2 Lg j a Z g v k) := by
  have hpos : ∀ e, 0 < j (Lg.Log (k e)) := fun e => (hjb _ (log_sizes E E3 H hk e).2).1
  have hP : 0 < ∏ e, j (Lg.Log (k e)) := Finset.prod_pos (fun e _ => hpos e)
  unfold Dj rG2
  rw [← ENNReal.ofReal_prod_of_nonneg (fun e _ => (hpos e).le), ← ENNReal.ofReal_inv_of_pos hP,
    ← ENNReal.ofReal_mul (by unfold Gauss.gw; positivity)]
  simp only [div_eq_mul_inv]

end K3
end Lat3
end UVLean
