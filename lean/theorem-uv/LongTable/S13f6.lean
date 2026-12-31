/- Reply 33, job K3: Step 2 for the whole configuration: `‖y¹(k) − y²(k)‖ ≤ Kd σ²/g` on `S`. No `sorry`. -/
import LongTable.S13f5

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

/-- `K_d = 25 (20 + 2κ₀) C` -/
noncomputable def Kd (Lg : LieData G) (E : LieEst Lg) : ℝ := 25 * ((20 + 2 * kap0 Lg) * E.C)

theorem Kd_nonneg (E : LieEst Lg) : 0 ≤ Kd Lg E := by
  have := kap0_nonneg Lg; have := E.C_ge; unfold Kd; positivity

theorem dist_k {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G} (E : LieEst Lg) (E3 : LieEst3 Lg)
    (H : Hyp Lg g σ Y x v α) {k : Ex → G} (hk : k ∈ Sset Lg g Y x α (cEl Lg g x v α)) (e : Ex) :
    Lg.dist1 (k e) ≤ 5 * σ := by
  have h1 := htil_Y1 H.g_pos E3 (x := x) (α := α) (c := cEl Lg g x v α) hk.1
  have := (dist_htil E E3 H hk.2 e).2
  rw [h1] at this
  exact this

theorem Y1_sub_Y2 {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G} (E : LieEst Lg) (E3 : LieEst3 Lg)
    (H : Hyp Lg g σ Y x v α) {k : Ex → G} (hk : k ∈ Sset Lg g Y x α (cEl Lg g x v α)) :
    ‖Y1 Lg g x α (cEl Lg g x v α) k - Y2 Lg g v k‖ ≤ Kd Lg E * (σ ^ 2 / g) := by
  have hg := H.g_pos
  refine (pi_norm_le_iff_of_nonneg (by have := Kd_nonneg E; positivity)).2 (fun e => ?_)
  have hs := H.small_σ.1
  have hs0 := H.σ_nonneg
  have s2 := Blk.step2_link E E3 (α e) (k e) (x e) (v e) g (5 * σ) (by linarith) hs hg.le
    (dist_k E E3 H hk e) (by linarith [H.hα e]) (by linarith [H.xe e]) (by linarith [H.ve e])
  have word : (α e)⁻¹ * k e * (Lg.expo (g • v e))⁻¹ * α e * Lg.expo (g • x e) =
      (α e)⁻¹ * k e * (cEl Lg g x v α e)⁻¹ := by
    unfold cEl; group
  rw [word] at s2
  have key : Y1 Lg g x α (cEl Lg g x v α) k e - Y2 Lg g v k e =
      g⁻¹ • (Lg.Log ((α e)⁻¹ * k e * (cEl Lg g x v α e)⁻¹) - g • x e - Lg.Log (k e) + g • v e) := by
    unfold Y1 Y2
    rw [smul_add, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hg.ne', one_smul, smul_smul,
      inv_mul_cancel₀ hg.ne', one_smul]
    abel
  show ‖(Y1 Lg g x α (cEl Lg g x v α) k - Y2 Lg g v k) e‖ ≤ _
  rw [Pi.sub_apply, key, norm_smul, norm_inv, Real.norm_of_nonneg hg.le]
  have hCe := E.C_ge
  calc g⁻¹ * ‖Lg.Log ((α e)⁻¹ * k e * (cEl Lg g x v α e)⁻¹) - g • x e - Lg.Log (k e) + g • v e‖
      ≤ g⁻¹ * ((20 + 2 * (Real.pi * Lg.ρ / 2)) * E.C * (5 * σ) ^ 2) :=
        mul_le_mul_of_nonneg_left s2 (inv_nonneg.2 hg.le)
    _ = Kd Lg E * (σ ^ 2 / g) := by
        unfold Kd kap0; field_simp; ring

end K3
end Lat3
end UVLean
