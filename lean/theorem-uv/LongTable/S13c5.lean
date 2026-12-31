/- Reply 32, job K1c (part 2): the linearised curvature of the field `v = g⁻¹ Log b̂` at `V = 1`:
`g ‖L⁰_u(v;1)‖ ≤ κ₀ dist1 hol(b̂,u) + C (4 κ₀ s₁)²` for every plaquette `u`, and `L⁰_u(v;1) = 0` if the four
links of `u` carry `b̂ = 1`.  No `sorry`. -/
import LongTable.S13c4
import LongTable.S10a4
import LongTable.S10j1
import LongTable.S10f2

open scoped Classical
open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

/-- `‖Fhol h‖ ≤ (π ρ / 2) dist1 h` -/
theorem Fhol_norm_le (h : G) : ‖Fhol Lg h‖ ≤ Real.pi * Lg.ρ / 2 * Lg.dist1 h := by
  unfold Fhol
  by_cases hh : Lg.dist1 h < 1 / 4
  · rw [if_pos hh]; exact Log_le_dist Lg h hh
  · rw [if_neg hh, norm_zero]
    have := Lg.dist1_nonneg h
    have := Lg.ρ_pos
    positivity

/-- the field `v = g⁻¹ Log b̂` -/
noncomputable def vfld (g : ℝ) (bh : Conf n' G) : Link n' → Lg.𝔤 := fun l => g⁻¹ • Lg.Log (bh l)

theorem vfld_one (g : ℝ) (bh : Conf n' G) (l : Link n') (h : bh l = 1) : vfld Lg g bh l = 0 := by
  simp [vfld, h, Lg.Log_one]

/-- **linearised curvature of `b̂` at `V = 1`** -/
theorem L0_plaq (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (g : ℝ) (hg : 0 < g) (bh : Conf n' G)
    (s1 : ℝ) (hb : ∀ l, Lg.dist1 (bh l) ≤ s1) (hs1 : Real.pi * Lg.ρ / 2 * s1 ≤ 1 / 400)
    [∀ i, NeZero (n' i)] (z' : Site n') (I : Fin 3) :
    g * ‖Ext.L0 Lg (1 : Conf n' G) (vfld Lg g bh) z' I‖ ≤
      Real.pi * Lg.ρ / 2 * Lg.dist1 (hol bh z' I) + E.C * (4 * (Real.pi * Lg.ρ / 2 * s1)) ^ 2 := by
  set κ0 := Real.pi * Lg.ρ / 2 with hκ0
  have hκ1 : 1 ≤ κ0 := by
    rw [hκ0]; nlinarith [Real.pi_gt_three]
  have hs0 : 0 ≤ s1 := (Lg.dist1_nonneg _).trans (hb (z', 0))
  have hs1' : s1 ≤ 1 / 400 := by nlinarith
  set M := κ0 * s1 with hM
  have hM0 : 0 ≤ M := by positivity
  have hlt : ∀ l, Lg.dist1 (bh l) < 1 / 4 := fun l => by have := hb l; linarith
  have hx : ∀ l, g * ‖vfld Lg g bh l‖ ≤ M := by
    intro l
    unfold vfld
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg), ← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul]
    have := Log_le_dist Lg (bh l) (hlt l)
    have h2 : Real.pi * Lg.ρ / 2 * Lg.dist1 (bh l) ≤ M := by
      rw [hM]; exact mul_le_mul_of_nonneg_left (hb l) (by positivity)
    linarith
  have hexp : ∀ l, Lg.expo (g • vfld Lg g bh l) = bh l := by
    intro l
    unfold vfld
    rw [smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
    exact Lg.expo_Log _ (hlt l)
  set μ := (planeDirs I).1
  set ν := (planeDirs I).2
  have lc := lin_curv Lg E E3 hρ g hg (vfld Lg g bh (z', μ)) (vfld Lg g bh (shift μ z', ν))
    (vfld Lg g bh (shift ν z', μ)) (vfld Lg g bh (z', ν)) 1 1 1 1
    (by simp [Lg.dist1_one])
    (by
      simp only [mul_one, inv_one, Lg.Log_one, norm_zero, add_zero]
      have := hx (z', μ)
      have := hx (shift μ z', ν)
      have := hx (shift ν z', μ)
      have := hx (z', ν)
      nlinarith)
  simp only [mul_one, inv_one, Lg.Log_one, norm_zero, add_zero, map_one] at lc
  have h1x : ((1 : Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)) (vfld Lg g bh (shift μ z', ν)) = vfld Lg g bh (shift μ z', ν) := rfl
  have h1y : ((1 : Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)) (vfld Lg g bh (shift ν z', μ)) = vfld Lg g bh (shift ν z', μ) := rfl
  rw [h1x, h1y, hexp, hexp, hexp, hexp] at lc
  have hhol : bh (z', μ) * bh (shift μ z', ν) * (bh (shift ν z', μ))⁻¹ * (bh (z', ν))⁻¹ = hol bh z' I := rfl
  rw [hhol] at lc
  have hL : Ext.L0 Lg (1 : Conf n' G) (vfld Lg g bh) z' I =
      vfld Lg g bh (z', μ) + vfld Lg g bh (shift μ z', ν) - vfld Lg g bh (shift ν z', μ) -
        vfld Lg g bh (z', ν) := by
    unfold Ext.L0
    simp only [Pi.one_apply, map_one]
    rfl
  rw [hL]
  have hsum : g * (‖vfld Lg g bh (z', μ)‖ + ‖vfld Lg g bh (shift μ z', ν)‖ +
      ‖vfld Lg g bh (shift ν z', μ)‖ + ‖vfld Lg g bh (z', ν)‖) ≤ 4 * M := by
    have := hx (z', μ)
    have := hx (shift μ z', ν)
    have := hx (shift ν z', μ)
    have := hx (z', ν)
    nlinarith
  have hsum0 : 0 ≤ g * (‖vfld Lg g bh (z', μ)‖ + ‖vfld Lg g bh (shift μ z', ν)‖ +
      ‖vfld Lg g bh (shift ν z', μ)‖ + ‖vfld Lg g bh (z', ν)‖) := by positivity
  have hsq : (g * (‖vfld Lg g bh (z', μ)‖ + ‖vfld Lg g bh (shift μ z', ν)‖ +
      ‖vfld Lg g bh (shift ν z', μ)‖ + ‖vfld Lg g bh (z', ν)‖)) ^ 2 ≤ (4 * M) ^ 2 :=
    pow_le_pow_left₀ hsum0 hsum 2
  have hC := E.C_ge
  have h3 := norm_sub_norm_le (g • (vfld Lg g bh (z', μ) + vfld Lg g bh (shift μ z', ν) -
      vfld Lg g bh (shift ν z', μ) - vfld Lg g bh (z', ν))) (Fhol Lg (hol bh z' I))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hg] at h3
  have h4 := Fhol_norm_le Lg (hol bh z' I)
  have h5 : ‖g • (vfld Lg g bh (z', μ) + vfld Lg g bh (shift μ z', ν) - vfld Lg g bh (shift ν z', μ) -
      vfld Lg g bh (z', ν)) - Fhol Lg (hol bh z' I)‖ ≤ E.C * (4 * M) ^ 2 := by
    rw [norm_sub_rev]
    exact lc.trans (mul_le_mul_of_nonneg_left hsq (by linarith))
  rw [← hκ0] at h4
  linarith [h3, h4, h5]

end Blk
end Lat3
end UVLean
