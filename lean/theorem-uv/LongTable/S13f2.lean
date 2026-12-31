/- Reply 33, job K3: chart facts for `h̃` and the set `S`. No `sorry`. -/
import LongTable.S13f1

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

theorem dist_c {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G} (E : LieEst Lg) (E3 : LieEst3 Lg)
    (H : Hyp Lg g σ Y x v α) (e : Ex) : Lg.dist1 (cEl Lg g x v α e) ≤ 3 * σ := by
  unfold cEl
  have hg := H.g_pos.le
  have db : Lg.dist1 (Lg.expo (g • x e)) ≤ σ := by
    refine (E3.dist_expo_le _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hg]; exact H.xe e
  have dbh : Lg.dist1 (Lg.expo (g • v e)) ≤ σ := by
    refine (E3.dist_expo_le _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hg]; exact H.ve e
  have h1 := E.dist_mul ((Lg.expo (g • x e))⁻¹ * (α e)⁻¹) (Lg.expo (g • v e))
  have h2 := E.dist_mul (Lg.expo (g • x e))⁻¹ (α e)⁻¹
  rw [Lg.dist1_inv] at h2
  rw [Lg.dist1_inv] at h2
  linarith [H.hα e]

theorem dist_htil {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G} (E : LieEst Lg) (E3 : LieEst3 Lg)
    (H : Hyp Lg g σ Y x v α) {y : Ex → Lg.𝔤} (hy : ‖y‖ ≤ Y) (e : Ex) :
    ‖g • (x e + y e)‖ ≤ σ ∧ Lg.dist1 (htil Lg g x α (cEl Lg g x v α) y e) ≤ 5 * σ := by
  have hg := H.g_pos.le
  have hye : ‖y e‖ ≤ Y := (norm_le_pi_norm y e).trans hy
  have hz : ‖g • (x e + y e)‖ ≤ σ := by
    rw [norm_smul, Real.norm_of_nonneg hg]
    calc g * ‖x e + y e‖ ≤ g * (‖x e‖ + ‖y e‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hg
      _ ≤ g * (‖x‖ + Y) := by
          apply mul_le_mul_of_nonneg_left _ hg
          have := norm_le_pi_norm x e
          linarith
      _ ≤ σ := H.hx
  refine ⟨hz, ?_⟩
  unfold htil
  have d1 := E.dist_mul (α e * Lg.expo (g • (x e + y e))) (cEl Lg g x v α e)
  have d2 := E.dist_mul (α e) (Lg.expo (g • (x e + y e)))
  have d3 := E3.dist_expo_le (g • (x e + y e))
  linarith [dist_c E E3 H e, H.hα e]

theorem htil_chart {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G} (E : LieEst Lg) (E3 : LieEst3 Lg)
    (H : Hyp Lg g σ Y x v α) {y : Ex → Lg.𝔤} (hy : ‖y‖ ≤ Y) (e : Ex) :
    htil Lg g x α (cEl Lg g x v α) y e ∈ Chart Lg := by
  obtain ⟨-, hd⟩ := dist_htil E E3 H hy e
  obtain ⟨h1, h2⟩ := H.small_σ
  have hlt : Lg.dist1 (htil Lg g x α (cEl Lg g x v α) y e) < 1 / 4 := by linarith
  refine ⟨hlt, ?_⟩
  refine (Blk.Log_le_dist Lg _ hlt).trans ?_
  have := kap0_nonneg Lg
  calc Real.pi * Lg.ρ / 2 * Lg.dist1 _ ≤ kap0 Lg * (5 * σ) :=
        mul_le_mul_of_nonneg_left hd this
    _ ≤ 1 / 8 := h2

/-- for `h = α⁻¹ k c⁻¹` in the chart, `h̃(y¹(k)) = k` -/
theorem htil_Y1 {g : ℝ} (hg : 0 < g) (E3 : LieEst3 Lg) {x : Ex → Lg.𝔤} {α c k : Ex → G}
    (hk : ∀ e, (α e)⁻¹ * k e * (c e)⁻¹ ∈ Chart Lg) :
    htil Lg g x α c (Y1 Lg g x α c k) = k := by
  funext e
  unfold htil Y1
  have e1 : g • (x e + (g⁻¹ • Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹) - x e)) =
      Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹) := by
    rw [add_sub_cancel, smul_inv_smul₀ hg.ne']
  rw [e1, Lg.expo_Log _ (hk e).1]
  group

end K3
end Lat3
end UVLean
