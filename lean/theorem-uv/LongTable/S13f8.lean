/- Reply 33, job K3: Step 3 on `S`: the two real densities are within `e^η`. No `sorry`. -/
import LongTable.S13f7

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

theorem density_cmp {j : Lg.𝔤 → ℝ} {a : (Ex → Lg.𝔤) → ℝ} {Z : ℝ} (hZ : 0 < Z) {A : ℝ} (hA : 0 ≤ A)
    (haA : ∀ p q, |a p - a q| ≤ A * ‖p - q‖ * ‖p + q‖)
    (hjb : ∀ z : Lg.𝔤, ‖z‖ ≤ 1 / 8 → 0 < j z ∧ |Real.log (j z)| ≤ ‖z‖ ^ 2)
    (E : LieEst Lg) (E3 : LieEst3 Lg) {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G}
    (H : Hyp Lg g σ Y x v α) {k : Ex → G} (hk : k ∈ Sset Lg g Y x α (cEl Lg g x v α)) :
    rG1 Lg j a Z g x α (cEl Lg g x v α) k ≤
        Real.exp (etaK Lg E A σ g Y (Fintype.card Ex)) * rG2 Lg j a Z g v k ∧
      rG2 Lg j a Z g v k ≤
        Real.exp (etaK Lg E A σ g Y (Fintype.card Ex)) * rG1 Lg j a Z g x α (cEl Lg g x v α) k := by
  set c := cEl Lg g x v α with hc
  set δ := Kd Lg E * (σ ^ 2 / g) with hδ
  have hg := H.g_pos
  have hδ0 : 0 ≤ δ := by
    have := Kd_nonneg E
    have := H.σ_nonneg
    positivity
  have hd := Y1_sub_Y2 E E3 H hk
  have hY1 : ‖Y1 Lg g x α c k‖ ≤ Y := hk.2
  have hY2 : ‖Y2 Lg g v k‖ ≤ Y + δ := by
    have : ‖Y2 Lg g v k‖ ≤ ‖Y1 Lg g x α c k‖ + ‖Y1 Lg g x α c k - Y2 Lg g v k‖ := by
      calc ‖Y2 Lg g v k‖ = ‖Y1 Lg g x α c k - (Y1 Lg g x α c k - Y2 Lg g v k)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hsum : ‖Y1 Lg g x α c k + Y2 Lg g v k‖ ≤ 2 * Y + δ := by
    calc _ ≤ ‖Y1 Lg g x α c k‖ + ‖Y2 Lg g v k‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have ha := haA (Y1 Lg g x α c k) (Y2 Lg g v k)
  have ha2 : |a (Y1 Lg g x α c k) - a (Y2 Lg g v k)| ≤ A * δ * (2 * Y + δ) :=
    ha.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd hA) hsum (norm_nonneg _) (by positivity))
  -- the Log sizes
  have hu : ∀ e, ‖Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹)‖ ≤ σ := by
    intro e
    have e1 : Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹) = g • (x e + Y1 Lg g x α c k e) := by
      unfold Y1; rw [add_sub_cancel, smul_inv_smul₀ hg.ne']
    rw [e1]; exact (dist_htil E E3 H hk.2 e).1
  have hw : ∀ e, ‖Lg.Log (k e)‖ ≤ kap0 Lg * (5 * σ) := by
    intro e
    have h1 := dist_k E E3 H hk e
    have h2 : Lg.dist1 (k e) < 1 / 4 := by linarith [H.small_σ.1]
    exact (Blk.Log_le_dist Lg _ h2).trans (mul_le_mul_of_nonneg_left h1 (kap0_nonneg Lg))
  have hσ8 : σ ≤ 1 / 8 := by linarith [H.small_σ.1, H.σ_nonneg]
  have hu8 : ∀ e, ‖Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹)‖ ≤ 1 / 8 := fun e => (hu e).trans hσ8
  have hw8 : ∀ e, ‖Lg.Log (k e)‖ ≤ 1 / 8 := fun e => (hw e).trans H.small_σ.2
  have hsq : ∑ e : Ex, (‖Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹)‖ ^ 2 + ‖Lg.Log (k e)‖ ^ 2) ≤
      Fintype.card Ex * (σ ^ 2 * (1 + 25 * kap0 Lg ^ 2)) := by
    have per : ∀ e : Ex, ‖Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹)‖ ^ 2 + ‖Lg.Log (k e)‖ ^ 2 ≤
        σ ^ 2 * (1 + 25 * kap0 Lg ^ 2) := by
      intro e
      have h1 : ‖Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹)‖ ^ 2 ≤ σ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hu e) 2
      have h2 : ‖Lg.Log (k e)‖ ^ 2 ≤ (kap0 Lg * (5 * σ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hw e) 2
      nlinarith [h1, h2]
    calc _ ≤ ∑ e : Ex, σ ^ 2 * (1 + 25 * kap0 Lg ^ 2) := Finset.sum_le_sum (fun e _ => per e)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hη1 : (1 / 2) * |a (Y1 Lg g x α c k) - a (Y2 Lg g v k)| +
      ∑ e : Ex, (‖Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹)‖ ^ 2 + ‖Lg.Log (k e)‖ ^ 2) ≤
      etaK Lg E A σ g Y (Fintype.card Ex) := by
    unfold etaK; nlinarith [ha2, hsq]
  have hη2 : (1 / 2) * |a (Y2 Lg g v k) - a (Y1 Lg g x α c k)| +
      ∑ e : Ex, (‖Lg.Log (k e)‖ ^ 2 + ‖Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹)‖ ^ 2) ≤
      etaK Lg E A σ g Y (Fintype.card Ex) := by
    rw [abs_sub_comm]
    simp_rw [add_comm (‖Lg.Log (k _)‖ ^ 2)]
    exact hη1
  exact ⟨ratio_core hZ hjb hu8 hw8 hη1, ratio_core hZ hjb hw8 hu8 hη2⟩

end K3
end Lat3
end UVLean
