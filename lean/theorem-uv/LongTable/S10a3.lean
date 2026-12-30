/- Reply 22, job A2: exact holonomy identity and the linearised curvature estimate. No `sorry`. -/
import LongTable.S10a2

open MeasureTheory

namespace UVLean
namespace Lat3

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- The exact identity for the plaquette product with `U_l = e_l · v_l`. -/
theorem hol_factor (e1 e2 e3 e4 v1 v2 v3 v4 : G) :
    (e1 * v1) * (e2 * v2) * (e3 * v3)⁻¹ * (e4 * v4)⁻¹ =
      e1 * (v1 * e2 * v1⁻¹) * (v1 * v2 * v3⁻¹ * v4⁻¹) * (v4 * e3⁻¹ * v4⁻¹) * e4⁻¹ := by
  group

variable (Lg : LieData G)

theorem dist1_expo_Ad (E3 : LieEst3 Lg) (v : G) (x : Lg.𝔤) :
    Lg.dist1 (Lg.expo (Lg.Ad v x)) ≤ ‖x‖ := by
  have := E3.dist_expo_le (Lg.Ad v x)
  simpa using this

/-- `dist1 h ≤ ‖Log h‖` when `ρ ≥ 1` and `dist1 h < 1/4`. -/
theorem dist1_le_Log (hρ : 1 ≤ Lg.ρ) (h : G) (hh : Lg.dist1 h < 1 / 4) :
    Lg.dist1 h ≤ ‖Lg.Log h‖ := by
  rw [Lg.norm_Log h hh]
  have h0 := norm_nonneg (Lg.Log h)
  have hs := Real.sin_le (x := ‖Lg.Log h‖ / (2 * Lg.ρ)) (by positivity)
  have : ‖Lg.Log h‖ / (2 * Lg.ρ) * 2 ≤ ‖Lg.Log h‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- A2: `‖Fhol(hol U) − (g•(x₁ + Ad(v₁)x₂ − Ad(v₄)x₃ − x₄) + ψ)‖ ≤ C s²`,
where `ψ = Log hol(v)` and `s = g Σ‖x_i‖ + ‖ψ‖ ≤ 1/100`. -/
theorem lin_curv (Es : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (g : ℝ) (hg : 0 < g)
    (x1 x2 x3 x4 : Lg.𝔤) (v1 v2 v3 v4 : G)
    (hv : Lg.dist1 (v1 * v2 * v3⁻¹ * v4⁻¹) < 1 / 4)
    (hS : g * (‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖) + ‖Lg.Log (v1 * v2 * v3⁻¹ * v4⁻¹)‖ ≤ 1 / 100) :
    ‖Fhol Lg ((Lg.expo (g • x1) * v1) * (Lg.expo (g • x2) * v2) * (Lg.expo (g • x3) * v3)⁻¹ *
        (Lg.expo (g • x4) * v4)⁻¹)
      - (g • (x1 + Lg.Ad v1 x2 - Lg.Ad v4 x3 - x4) + Lg.Log (v1 * v2 * v3⁻¹ * v4⁻¹))‖ ≤
      Es.C * (g * (‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖) + ‖Lg.Log (v1 * v2 * v3⁻¹ * v4⁻¹)‖) ^ 2 := by
  set hv0 := v1 * v2 * v3⁻¹ * v4⁻¹ with hv0d
  set ψ := Lg.Log hv0 with hψ
  set s := g * (‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖) + ‖ψ‖ with hs
  have n1 := norm_nonneg x1
  have n2 := norm_nonneg x2
  have n3 := norm_nonneg x3
  have n4 := norm_nonneg x4
  have nψ := norm_nonneg ψ
  have gn : ∀ x : Lg.𝔤, ‖x‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ → ‖g • x‖ ≤ 1 / 8 := by
    intro x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hg]
    have : g * ‖x‖ ≤ g * (‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖) := mul_le_mul_of_nonneg_left hx hg.le
    linarith
  have gS : ∀ x : Lg.𝔤, ‖x‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ → g * ‖x‖ ≤ s := by
    intro x hx
    have : g * ‖x‖ ≤ g * (‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖) := mul_le_mul_of_nonneg_left hx hg.le
    linarith
  have hx1 : ‖x1‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ := by linarith
  have hx2 : ‖x2‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ := by linarith
  have hx3 : ‖x3‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ := by linarith
  have hx4 : ‖x4‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ := by linarith
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have s1 : s ≤ 1 / 100 := hS
  -- the six factors
  set e1 := Lg.expo (g • x1) with he1
  set e2' := Lg.expo (Lg.Ad v1 (g • x2)) with he2
  set e3' := Lg.expo (Lg.Ad v4 (g • x3)) with he3
  set e4 := Lg.expo (g • x4) with he4
  set HU := (Lg.expo (g • x1) * v1) * (Lg.expo (g • x2) * v2) * (Lg.expo (g • x3) * v3)⁻¹ *
        (Lg.expo (g • x4) * v4)⁻¹ with hHU
  have key : HU = e1 * e2' * hv0 * e3'⁻¹ * e4⁻¹ := by
    have := hol_factor e1 (Lg.expo (g • x2)) (Lg.expo (g • x3)) e4 v1 v2 v3 v4
    rw [hHU, this, he2, he3, Lg.expo_Ad, Lg.expo_Ad]
    simp [hv0d, mul_assoc]
  -- distances (sharp: `dist1 e_i ≤ g‖x_i‖`)
  have d1 : Lg.dist1 e1 ≤ g * ‖x1‖ := by
    have := E3.dist_expo_le (g • x1)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hg] at this
  have d2 : Lg.dist1 e2' ≤ g * ‖x2‖ := by
    have := E3.dist_expo_le (Lg.Ad v1 (g • x2))
    rwa [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hg] at this
  have d3 : Lg.dist1 e3'⁻¹ ≤ g * ‖x3‖ := by
    rw [Lg.dist1_inv]
    have := E3.dist_expo_le (Lg.Ad v4 (g • x3))
    rwa [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hg] at this
  have d4 : Lg.dist1 e4⁻¹ ≤ g * ‖x4‖ := by
    rw [Lg.dist1_inv]
    have := E3.dist_expo_le (g • x4)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hg] at this
  have d0 : Lg.dist1 hv0 ≤ ‖ψ‖ := dist1_le_Log Lg hρ hv0 hv
  have dU : Lg.dist1 HU ≤ s := by
    rw [key]
    have a1 := Es.dist_mul (e1 * e2' * hv0 * e3'⁻¹) e4⁻¹
    have a2 := Es.dist_mul (e1 * e2' * hv0) e3'⁻¹
    have a3 := Es.dist_mul (e1 * e2') hv0
    have a4 := Es.dist_mul e1 e2'
    rw [hs]; nlinarith
  have s14 : ∀ t : ℝ, t ≤ s → t < 1 / 4 := fun t ht => by linarith
  have dUi : Lg.dist1 HU⁻¹ ≤ s := by rw [Lg.dist1_inv]; exact dU
  have fU : Fhol Lg HU = Lg.Log HU := by
    classical
    unfold Fhol
    rw [if_pos (s14 _ dU)]
  have l1 : Lg.Log e1 = g • x1 := E3.Log_expo _ (gn x1 hx1)
  have l2 : Lg.Log e2' = Lg.Ad v1 (g • x2) := by
    apply E3.Log_expo
    rw [LinearIsometryEquiv.norm_map]; exact gn x2 hx2
  have l3 : Lg.Log e3'⁻¹ = - Lg.Ad v4 (g • x3) := by
    have h3 : Lg.dist1 e3' < 1 / 4 := by
      have := Lg.dist1_inv e3'
      exact s14 _ (by rw [← this]; exact d3.trans (gS x3 hx3))
    rw [Lg.Log_inv e3' h3]
    congr 1
    apply E3.Log_expo
    rw [LinearIsometryEquiv.norm_map]; exact gn x3 hx3
  have l4 : Lg.Log e4⁻¹ = - (g • x4) := by
    have h4 : Lg.dist1 e4 < 1 / 4 := by
      have := Lg.dist1_inv e4
      exact s14 _ (by rw [← this]; exact d4.trans (gS x4 hx4))
    rw [Lg.Log_inv e4 h4]
    congr 1
    exact E3.Log_expo _ (gn x4 hx4)
  have l6 : Lg.Log HU⁻¹ = - Fhol Lg HU := by
    rw [Lg.Log_inv HU (s14 _ dU), fU]
  have prod1 : e1 * e2' * hv0 * e3'⁻¹ * e4⁻¹ * HU⁻¹ = 1 := by
    rw [← key]; simp
  have six := Es.log_sum6 e1 e2' hv0 e3'⁻¹ e4⁻¹ HU⁻¹ s s0 s1
    (d1.trans (gS x1 hx1)) (d2.trans (gS x2 hx2)) (d0.trans (by rw [hs]; nlinarith [mul_nonneg hg.le (add_nonneg (add_nonneg (add_nonneg n1 n2) n3) n4)]))
    (d3.trans (gS x3 hx3)) (d4.trans (gS x4 hx4)) dUi prod1
  rw [l1, l2, l3, l4, l6] at six
  have hkey : Fhol Lg HU - (g • (x1 + Lg.Ad v1 x2 - Lg.Ad v4 x3 - x4) + ψ) =
      -(g • x1 + Lg.Ad v1 (g • x2) + ψ + - Lg.Ad v4 (g • x3) + - (g • x4) + - Fhol Lg HU) := by
    simp only [map_smul, smul_add, smul_sub]
    abel
  rw [hkey, norm_neg]
  exact six

end Lat3
end UVLean
