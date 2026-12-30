/- Reply 29, B3 stage 1: pointwise closeness `L⁰_U a^♯ ≈ φ` for `U = Ucfg N 1 Vb`, `a = g⁻¹ Log Vb` on a set `Bs`
of coarse links. No `sorry`. -/
import LongTable.S11bc2
import LongTable.S11bd2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n n' : Tor}

/-- the coarse field `a = g⁻¹ Log Vb` on `Bs`, `0` elsewhere -/
noncomputable def aBox (g : ℝ) (Vb : Conf n G) (Bs : Finset (Link n)) : Link n → Lg.𝔤 :=
  fun b => if b ∈ Bs then g⁻¹ • Lg.Log (Vb b) else 0

theorem eps_far (E : LieEst Lg) (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (g : ℝ) (hg : 0 < g) (Vb : Conf n G) (Bs : Finset (Link n)) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 400)
    (hBs : ∀ b ∈ Bs, Lg.dist1 (Vb b) ≤ s) (z : Site n') (I : Fin 3)
    (hfar : rm N z (planeDirs I).1 + 1 = N ∧ rm N z (planeDirs I).2 + 1 = N →
      (csS N z, (planeDirs I).1) ∈ Bs ∧ (shift (planeDirs I).1 (csS N z), (planeDirs I).2) ∈ Bs ∧
      (shift (planeDirs I).2 (csS N z), (planeDirs I).1) ∈ Bs ∧ (csS N z, (planeDirs I).2) ∈ Bs) :
    ‖Ext.L0 Lg (Ucfg N (1 : Link n' → G) Vb) (asharpL Lg N (aBox Lg g Vb Bs)) z I -
        Ext.phiC Lg g (Ucfg N (1 : Link n' → G) Vb) z I‖ ≤
      g⁻¹ * ((16 * E.C + 2 * E.C * (Real.pi * Lg.ρ / 2)) * s ^ 2) := by
  rw [L0_Ucfg_asharpL Lg N hN h hn]
  unfold Ext.phiC
  rw [hol_Ucfg_one N hN h hn]
  by_cases hc : rm N z (planeDirs I).1 + 1 = N ∧ rm N z (planeDirs I).2 + 1 = N
  · rw [if_pos hc, if_pos hc]
    obtain ⟨b1, b2, b3, b4⟩ := hfar hc
    have := curl_close Lg E g hg s hs0 hs (Vb (csS N z, (planeDirs I).1))
      (Vb (shift (planeDirs I).1 (csS N z), (planeDirs I).2))
      (Vb (shift (planeDirs I).2 (csS N z), (planeDirs I).1)) (Vb (csS N z, (planeDirs I).2))
      (hBs _ b1) (hBs _ b2) (hBs _ b3) (hBs _ b4)
    have e : Ext.L0 Lg Vb (aBox Lg g Vb Bs) (csS N z) I =
        g⁻¹ • Lg.Log (Vb (csS N z, (planeDirs I).1)) +
        Lg.Ad (Vb (csS N z, (planeDirs I).1)) (g⁻¹ • Lg.Log (Vb (shift (planeDirs I).1 (csS N z), (planeDirs I).2))) -
        Lg.Ad (Vb (csS N z, (planeDirs I).2)) (g⁻¹ • Lg.Log (Vb (shift (planeDirs I).2 (csS N z), (planeDirs I).1))) -
        g⁻¹ • Lg.Log (Vb (csS N z, (planeDirs I).2)) := by
      unfold Ext.L0 aBox
      simp only [if_pos b1, if_pos b2, if_pos b3, if_pos b4]
    rw [e]
    simpa [hol] using this
  · rw [if_neg hc, if_neg hc, Fhol_one']
    simp only [smul_zero, norm_zero, sub_zero]
    have : 0 ≤ g⁻¹ * ((16 * E.C + 2 * E.C * (Real.pi * Lg.ρ / 2)) * s ^ 2) := by
      have := E.C_ge
      have := Lg.ρ_pos
      positivity
    exact this


theorem curl_plain (E : LieEst Lg) (g : ℝ) (hg : 0 < g) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 400)
    (v1 v2 v3 v4 : G) (h1 : Lg.dist1 v1 ≤ s) (h2 : Lg.dist1 v2 ≤ s) (h3 : Lg.dist1 v3 ≤ s)
    (h4 : Lg.dist1 v4 ≤ s) :
    ‖(g⁻¹ • Lg.Log v1 + g⁻¹ • Lg.Log v2 - g⁻¹ • Lg.Log v3 - g⁻¹ • Lg.Log v4)‖ ≤
      g⁻¹ * ‖Fhol Lg (v1 * v2 * v3⁻¹ * v4⁻¹)‖ +
      g⁻¹ * ((16 * E.C + 2 * E.C * (Real.pi * Lg.ρ / 2) + 2 * E.C * (Real.pi * Lg.ρ / 2)) * s ^ 2) := by
  have hC := E.C_ge
  have hρ := Lg.ρ_pos
  have hCL : 0 ≤ Real.pi * Lg.ρ / 2 := by positivity
  have cc := curl_close Lg E g hg s hs0 hs v1 v2 v3 v4 h1 h2 h3 h4
  have L2 : ‖Lg.Log v2‖ ≤ Real.pi * Lg.ρ / 2 * s :=
    (Log_le_dist Lg v2 (by linarith)).trans (mul_le_mul_of_nonneg_left h2 hCL)
  have L3 : ‖Lg.Log v3‖ ≤ Real.pi * Lg.ρ / 2 * s :=
    (Log_le_dist Lg v3 (by linarith)).trans (mul_le_mul_of_nonneg_left h3 hCL)
  have A1 := E.ad_sub v1 (Lg.Log v2)
  have A4 := E.ad_sub v4 (Lg.Log v3)
  have e2 : ‖Lg.Ad v1 (g⁻¹ • Lg.Log v2) - g⁻¹ • Lg.Log v2‖ ≤ g⁻¹ * (E.C * s * (Real.pi * Lg.ρ / 2 * s)) := by
    have : Lg.Ad v1 (g⁻¹ • Lg.Log v2) - g⁻¹ • Lg.Log v2 = g⁻¹ • (Lg.Ad v1 (Lg.Log v2) - Lg.Log v2) := by
      simp only [map_smul, smul_sub]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg)]
    refine mul_le_mul_of_nonneg_left (A1.trans ?_) (inv_pos.2 hg).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) L2 (norm_nonneg _) (by positivity)
  have e3 : ‖Lg.Ad v4 (g⁻¹ • Lg.Log v3) - g⁻¹ • Lg.Log v3‖ ≤ g⁻¹ * (E.C * s * (Real.pi * Lg.ρ / 2 * s)) := by
    have : Lg.Ad v4 (g⁻¹ • Lg.Log v3) - g⁻¹ • Lg.Log v3 = g⁻¹ • (Lg.Ad v4 (Lg.Log v3) - Lg.Log v3) := by
      simp only [map_smul, smul_sub]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg)]
    refine mul_le_mul_of_nonneg_left (A4.trans ?_) (inv_pos.2 hg).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (by linarith)) L3 (norm_nonneg _) (by positivity)
  have key : (g⁻¹ • Lg.Log v1 + g⁻¹ • Lg.Log v2 - g⁻¹ • Lg.Log v3 - g⁻¹ • Lg.Log v4) =
      (g⁻¹ • Lg.Log v1 + Lg.Ad v1 (g⁻¹ • Lg.Log v2) - Lg.Ad v4 (g⁻¹ • Lg.Log v3) - g⁻¹ • Lg.Log v4)
      - g⁻¹ • Fhol Lg (v1 * v2 * v3⁻¹ * v4⁻¹) + g⁻¹ • Fhol Lg (v1 * v2 * v3⁻¹ * v4⁻¹)
      - (Lg.Ad v1 (g⁻¹ • Lg.Log v2) - g⁻¹ • Lg.Log v2) + (Lg.Ad v4 (g⁻¹ • Lg.Log v3) - g⁻¹ • Lg.Log v3) := by
    abel
  have nF : ‖g⁻¹ • Fhol Lg (v1 * v2 * v3⁻¹ * v4⁻¹)‖ = g⁻¹ * ‖Fhol Lg (v1 * v2 * v3⁻¹ * v4⁻¹)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg)]
  have tri : ∀ P F Q1 Q2 : Lg.𝔤, ‖P - F + F - Q1 + Q2‖ ≤ ‖P - F‖ + ‖F‖ + ‖Q1‖ + ‖Q2‖ := by
    intro P F Q1 Q2
    calc ‖P - F + F - Q1 + Q2‖ ≤ ‖P - F + F - Q1‖ + ‖Q2‖ := norm_add_le _ _
      _ ≤ (‖P - F + F‖ + ‖Q1‖) + ‖Q2‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ((‖P - F‖ + ‖F‖) + ‖Q1‖) + ‖Q2‖ := by gcongr; exact norm_add_le _ _
  rw [key]
  refine (tri _ _ _ _).trans ?_
  rw [nF]
  nlinarith

end Blk
end Lat3
end UVLean
