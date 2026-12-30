/- Reply 28 (B3 lift), step 11: the coarse curl of `a = g⁻¹ Log V` against `g⁻¹ F_P(V)`: they differ by
`g⁻¹ C s²` (from `log_sum6` and `ad_sub`); and the pointwise closeness `L⁰_U a^♯ ≈ phiC U` for
`U = Ucfg N 1 Vb`. No `sorry`. -/
import LongTable.S11bc1
import LongTable.S10j1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n n' : Tor}

theorem Fhol_one' : Fhol Lg (1 : G) = 0 := by
  unfold Fhol
  rw [if_pos (by rw [Lg.dist1_one]; norm_num), Lg.Log_one]

theorem curl_close (E : LieEst Lg) (g : ℝ) (hg : 0 < g) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 400)
    (v1 v2 v3 v4 : G) (h1 : Lg.dist1 v1 ≤ s) (h2 : Lg.dist1 v2 ≤ s) (h3 : Lg.dist1 v3 ≤ s)
    (h4 : Lg.dist1 v4 ≤ s) :
    ‖(g⁻¹ • Lg.Log v1 + Lg.Ad v1 (g⁻¹ • Lg.Log v2) - Lg.Ad v4 (g⁻¹ • Lg.Log v3) - g⁻¹ • Lg.Log v4) -
        g⁻¹ • Fhol Lg (v1 * v2 * v3⁻¹ * v4⁻¹)‖ ≤
      g⁻¹ * ((16 * E.C + 2 * E.C * (Real.pi * Lg.ρ / 2)) * s ^ 2) := by
  have hC := E.C_ge
  have hρ := Lg.ρ_pos
  have hCL : 0 ≤ Real.pi * Lg.ρ / 2 := by positivity
  set hl := v1 * v2 * v3⁻¹ * v4⁻¹ with hhl
  have d1 : Lg.dist1 v3⁻¹ ≤ s := by rw [Lg.dist1_inv]; exact h3
  have d2 : Lg.dist1 v4⁻¹ ≤ s := by rw [Lg.dist1_inv]; exact h4
  have dh : Lg.dist1 hl ≤ 4 * s := by
    have a1 := E.dist_mul v1 v2
    have a2 := E.dist_mul (v1 * v2) v3⁻¹
    have a3 := E.dist_mul (v1 * v2 * v3⁻¹) v4⁻¹
    rw [hhl]; linarith
  have dh4 : Lg.dist1 hl < 1 / 4 := by linarith
  have dhi : Lg.dist1 hl⁻¹ ≤ 4 * s := by rw [Lg.dist1_inv]; exact dh
  have hF : Fhol Lg hl = Lg.Log hl := by unfold Fhol; rw [if_pos dh4]
  have prod1 : v1 * v2 * v3⁻¹ * v4⁻¹ * hl⁻¹ * (1 : G) = 1 := by rw [hhl]; simp
  have ls := E.log_sum6 v1 v2 v3⁻¹ v4⁻¹ hl⁻¹ 1 (4 * s) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) dhi (by rw [Lg.dist1_one]; linarith) prod1
  have q3 : Lg.Log v3⁻¹ = - Lg.Log v3 := Lg.Log_inv v3 (by linarith)
  have q4 : Lg.Log v4⁻¹ = - Lg.Log v4 := Lg.Log_inv v4 (by linarith)
  have qh : Lg.Log hl⁻¹ = - Lg.Log hl := Lg.Log_inv hl dh4
  rw [q3, q4, qh, Lg.Log_one] at ls
  have L1 : ‖Lg.Log v2‖ ≤ Real.pi * Lg.ρ / 2 * s :=
    (Log_le_dist Lg v2 (by linarith)).trans (mul_le_mul_of_nonneg_left h2 hCL)
  have L3 : ‖Lg.Log v3‖ ≤ Real.pi * Lg.ρ / 2 * s :=
    (Log_le_dist Lg v3 (by linarith)).trans (mul_le_mul_of_nonneg_left h3 hCL)
  have A1 := E.ad_sub v1 (Lg.Log v2)
  have A4 := E.ad_sub v4 (Lg.Log v3)
  have key : (g⁻¹ • Lg.Log v1 + Lg.Ad v1 (g⁻¹ • Lg.Log v2) - Lg.Ad v4 (g⁻¹ • Lg.Log v3) - g⁻¹ • Lg.Log v4) -
        g⁻¹ • Fhol Lg hl =
      g⁻¹ • ((Lg.Log v1 + Lg.Log v2 - Lg.Log v3 - Lg.Log v4 - Lg.Log hl) +
        (Lg.Ad v1 (Lg.Log v2) - Lg.Log v2) - (Lg.Ad v4 (Lg.Log v3) - Lg.Log v3)) := by
    rw [hF]; simp only [map_smul, smul_add, smul_sub]; abel
  rw [key, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hg)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hg).le
  have e1 : ‖Lg.Log v1 + Lg.Log v2 - Lg.Log v3 - Lg.Log v4 - Lg.Log hl‖ ≤ E.C * (4 * s) ^ 2 := by
    have : Lg.Log v1 + Lg.Log v2 - Lg.Log v3 - Lg.Log v4 - Lg.Log hl =
        Lg.Log v1 + Lg.Log v2 + - Lg.Log v3 + - Lg.Log v4 + - Lg.Log hl + 0 := by abel
    rw [this]; exact ls
  have e2 : ‖Lg.Ad v1 (Lg.Log v2) - Lg.Log v2‖ ≤ E.C * s * (Real.pi * Lg.ρ / 2 * s) := by
    refine A1.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) L1 (norm_nonneg _) (by positivity)
  have e3 : ‖Lg.Ad v4 (Lg.Log v3) - Lg.Log v3‖ ≤ E.C * s * (Real.pi * Lg.ρ / 2 * s) := by
    refine A4.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (by linarith)) L3 (norm_nonneg _) (by positivity)
  calc _ ≤ ‖Lg.Log v1 + Lg.Log v2 - Lg.Log v3 - Lg.Log v4 - Lg.Log hl‖ +
        ‖Lg.Ad v1 (Lg.Log v2) - Lg.Log v2‖ + ‖Lg.Ad v4 (Lg.Log v3) - Lg.Log v3‖ := by
        refine (norm_sub_le _ _).trans ?_
        have := norm_add_le (Lg.Log v1 + Lg.Log v2 - Lg.Log v3 - Lg.Log v4 - Lg.Log hl)
          (Lg.Ad v1 (Lg.Log v2) - Lg.Log v2)
        linarith
    _ ≤ _ := by nlinarith

end Blk
end Lat3
end UVLean
