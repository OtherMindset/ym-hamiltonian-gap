/- C5, step 2 (curvature part): if `|x_e| ≤ M` and `|L_u(x)| ≤ p/2` for all plaquettes, then `U(x,V) ∈ 𝒟(p g)`.
Uses `Fch_lin` (from `lin_curv`). No `sorry`. -/
import LongTable.S10h2
import LongTable.S10a3

open MeasureTheory

namespace UVLean
namespace Lat3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

/-- the holonomy of `U(x,v)` around a plaquette stays in the ball `s` (the part of `lin_curv` that is hidden in its proof) -/
theorem lin_dist (Es : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (g : ℝ) (hg : 0 < g)
    (x1 x2 x3 x4 : Lg.𝔤) (v1 v2 v3 v4 : G)
    (hv : Lg.dist1 (v1 * v2 * v3⁻¹ * v4⁻¹) < 1 / 4) :
    Lg.dist1 ((Lg.expo (g • x1) * v1) * (Lg.expo (g • x2) * v2) * (Lg.expo (g • x3) * v3)⁻¹ *
        (Lg.expo (g • x4) * v4)⁻¹) ≤
      g * (‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖) + ‖Lg.Log (v1 * v2 * v3⁻¹ * v4⁻¹)‖ := by
  set hv0 := v1 * v2 * v3⁻¹ * v4⁻¹ with hv0d
  set ψ := Lg.Log hv0 with hψ
  set e1 := Lg.expo (g • x1) with he1
  set e2' := Lg.expo (Lg.Ad v1 (g • x2)) with he2
  set e3' := Lg.expo (Lg.Ad v4 (g • x3)) with he3
  set e4 := Lg.expo (g • x4) with he4
  have key : (Lg.expo (g • x1) * v1) * (Lg.expo (g • x2) * v2) * (Lg.expo (g • x3) * v3)⁻¹ *
        (Lg.expo (g • x4) * v4)⁻¹ = e1 * e2' * hv0 * e3'⁻¹ * e4⁻¹ := by
    have := hol_factor e1 (Lg.expo (g • x2)) (Lg.expo (g • x3)) e4 v1 v2 v3 v4
    rw [this, he2, he3, Lg.expo_Ad, Lg.expo_Ad]
    simp [hv0d, mul_assoc]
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
  rw [key]
  have a1 := Es.dist_mul (e1 * e2' * hv0 * e3'⁻¹) e4⁻¹
  have a2 := Es.dist_mul (e1 * e2' * hv0) e3'⁻¹
  have a3 := Es.dist_mul (e1 * e2') hv0
  have a4 := Es.dist_mul e1 e2'
  nlinarith

variable [T2Space G] [SecondCountableTopology G]

/-- **Step 2, curvature part.** `|x_e| ≤ M`, `|L_u(x;V)| ≤ p/2` for all `u` and the smallness conditions give `U(x,V) ∈ 𝒟(p g)`. -/
theorem Uxv_Dgood (Es : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (g : ℝ) (hg : 0 < g)
    (v : Conf n G) (x : Link n → Lg.𝔤) (M P p : ℝ) (hM : 0 ≤ M) (hP0 : 0 ≤ P)
    (hvd : ∀ z I, Lg.dist1 (hol v z I) < 1 / 4) (hphi : ∀ z I, ‖Ext.phiC Lg g v z I‖ ≤ P)
    (hx : ∀ l, ‖x l‖ ≤ M) (hL : ∀ z I, ‖Ext.Lc Lg g v x z I‖ ≤ p / 2)
    (hS : g * (4 * M + P) ≤ 1 / 100) (hcurv : Es.C * g * (4 * M + P) ^ 2 ≤ p / 2) :
    Ext.Uxv Lg g v x ∈ Dgood Lg n p g := by
  intro z I
  set μ := (planeDirs I).1
  set ν := (planeDirs I).2
  have hLog : Lg.Log (hol v z I) = g • Ext.phiC Lg g v z I := by
    unfold Ext.phiC Fhol
    rw [if_pos (hvd z I), smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  have hhol : hol v z I = v (z, μ) * v (shift μ z, ν) * (v (shift ν z, μ))⁻¹ * (v (z, ν))⁻¹ := rfl
  have hn : ‖Lg.Log (hol v z I)‖ ≤ g * P := by
    rw [hLog, norm_smul, Real.norm_eq_abs, abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left (hphi z I) hg.le
  have hd := lin_dist Lg Es E3 hρ g hg (x (z, μ)) (x (shift μ z, ν)) (x (shift ν z, μ)) (x (z, ν))
    (v (z, μ)) (v (shift μ z, ν)) (v (shift ν z, μ)) (v (z, ν)) (by rw [← hhol]; exact hvd z I)
  rw [← hhol] at hd
  have hsum : g * (‖x (z, μ)‖ + ‖x (shift μ z, ν)‖ + ‖x (shift ν z, μ)‖ + ‖x (z, ν)‖) ≤ g * (4 * M) :=
    mul_le_mul_of_nonneg_left (by linarith [hx (z, μ), hx (shift μ z, ν), hx (shift ν z, μ), hx (z, ν)]) hg.le
  have hdist : Lg.dist1 (hol (Ext.Uxv Lg g v x) z I) < 1 / 4 := by
    have h1 : hol (Ext.Uxv Lg g v x) z I = (Lg.expo (g • x (z, μ)) * v (z, μ)) *
      (Lg.expo (g • x (shift μ z, ν)) * v (shift μ z, ν)) *
      (Lg.expo (g • x (shift ν z, μ)) * v (shift ν z, μ))⁻¹ *
      (Lg.expo (g • x (z, ν)) * v (z, ν))⁻¹ := rfl
    rw [h1]
    have hh : g * (4 * M) + g * P ≤ 1 / 100 := by nlinarith
    linarith
  refine ⟨hdist, ?_⟩
  have hF := Ext.Fch_lin Lg Es E3 hρ g hg v x z I M P hM hP0 ⟨hx _, hx _, hx _, hx _⟩ (hvd z I) (hphi z I) hS
  have hLz := hL z I
  have : ‖g⁻¹ • Fch Lg (Ext.Uxv Lg g v x) z I‖ ≤ p / 2 + p / 2 := by
    calc ‖g⁻¹ • Fch Lg (Ext.Uxv Lg g v x) z I‖
        = ‖(g⁻¹ • Fch Lg (Ext.Uxv Lg g v x) z I - Ext.Lc Lg g v x z I) + Ext.Lc Lg g v x z I‖ := by
          congr 1; abel
      _ ≤ ‖g⁻¹ • Fch Lg (Ext.Uxv Lg g v x) z I - Ext.Lc Lg g v x z I‖ + ‖Ext.Lc Lg g v x z I‖ := norm_add_le _ _
      _ ≤ p / 2 + p / 2 := add_le_add (hF.trans hcurv) hLz
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg)] at this
  have h2 : ‖Fch Lg (Ext.Uxv Lg g v x) z I‖ ≤ g * (p / 2 + p / 2) := by
    have := mul_le_mul_of_nonneg_left this hg.le
    rwa [← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul] at this
  linarith

end Lat3
end UVLean
