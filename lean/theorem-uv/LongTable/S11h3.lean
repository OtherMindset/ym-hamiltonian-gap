/- Reply 24, job B1 step 1 (part 3): `(2κ)⁻¹ ≤ m_P ≤ 2κ` from `A6_pos` at `V = 1`, `s = 0`.
No `sorry`. -/
import LongTable.S11h2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem scalar_form_bounds (E : LieEst Lg) (κ : ℝ) (R W : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (hm : KernelOK κ R m) (hW1 : 1 ≤ W) (hW : 24 * κ ^ 2 * R * Cov.cR R ≤ W)
    (hn : ∀ i, W + R + 1 ≤ n' i) (e : Lg.𝔤) (he : ‖e‖ = 1) (F : Site n' × Fin 3 → ℝ) :
    (2 * κ)⁻¹ * Decay.dotP Finset.univ F F ≤
        Decay.dotP Finset.univ F (Decay.mulP Finset.univ (mP R m) F) ∧
      Decay.dotP Finset.univ F (Decay.mulP Finset.univ (mP R m) F) ≤
        (2 * κ) * Decay.dotP Finset.univ F F := by
  have hκ := hm.one_le
  have hκ0 : 0 < κ := by linarith
  have h := Ext.A6_pos Lg R m (1 : Conf n' G) E κ W hm hW1 hW hn 0 le_rfl
    (by simp only [mul_zero]; exact inv_nonneg.mpr (by have := Cov.cR_pos R; positivity))
    (fun z I => by rw [hol_one, Lg.dist1_one]) (fun z I => F (z, I) • e)
  rw [sq_scalar Lg e he, qb_scalar Lg R m e he] at h
  have hd : 0 ≤ Decay.dotP Finset.univ F F := Decay.dotP_self_nonneg _ _
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hd) h.1
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · refine h.2.trans (mul_le_mul_of_nonneg_right ?_ hd)
    have : 1 / (4 * κ) ≤ κ := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith

end Blk
end Lat3
end UVLean
