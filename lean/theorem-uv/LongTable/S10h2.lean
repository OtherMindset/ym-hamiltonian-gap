/- Reply 22, A4, part 2: `g⁻¹F(U(x,V)) ≈ L(x;V)` and `Ad Tst(U) ≈ Ad Tst(v)`. No `sorry`. -/
import LongTable.S10h1

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

/-- `U(x,V)`: `U_l = expo(g x_l) · v_l`. -/
noncomputable def Uxv (g : ℝ) (v : Conf n G) (x : Link n → Lg.𝔤) : Conf n G :=
  fun l => Lg.expo (g • x l) * v l

/-- the four links of the plaquette `(z, I)` carry `x` of norm `≤ M` -/
def PlaqM (x : Link n → Lg.𝔤) (z : Site n) (I : Fin 3) (M : ℝ) : Prop :=
  ‖x (z, (planeDirs I).1)‖ ≤ M ∧ ‖x (shift (planeDirs I).1 z, (planeDirs I).2)‖ ≤ M ∧
    ‖x (shift (planeDirs I).2 z, (planeDirs I).1)‖ ≤ M ∧ ‖x (z, (planeDirs I).2)‖ ≤ M

theorem Fch_lin (Es : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (g : ℝ) (hg : 0 < g)
    (v : Conf n G) (x : Link n → Lg.𝔤) (z : Site n) (I : Fin 3) (M P : ℝ) (hM : 0 ≤ M) (hP0 : 0 ≤ P)
    (hx : PlaqM Lg x z I M) (hv : Lg.dist1 (hol v z I) < 1 / 4)
    (hP : ‖phiC Lg g v z I‖ ≤ P) (hS : g * (4 * M + P) ≤ 1 / 100) :
    ‖g⁻¹ • Fch Lg (Uxv Lg g v x) z I - Lc Lg g v x z I‖ ≤ Es.C * g * (4 * M + P) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  set μ := (planeDirs I).1
  set ν := (planeDirs I).2
  have hLog : Lg.Log (hol v z I) = g • phiC Lg g v z I := by
    unfold phiC Fhol
    rw [if_pos hv, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  have hhol : hol v z I = v (z, μ) * v (shift μ z, ν) * (v (shift ν z, μ))⁻¹ * (v (z, ν))⁻¹ := rfl
  have hn : ‖Lg.Log (v (z, μ) * v (shift μ z, ν) * (v (shift ν z, μ))⁻¹ * (v (z, ν))⁻¹)‖ ≤ g * P := by
    rw [← hhol, hLog, norm_smul, Real.norm_eq_abs, abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left hP hg.le
  have hS' : g * (‖x (z, μ)‖ + ‖x (shift μ z, ν)‖ + ‖x (shift ν z, μ)‖ + ‖x (z, ν)‖) +
      ‖Lg.Log (v (z, μ) * v (shift μ z, ν) * (v (shift ν z, μ))⁻¹ * (v (z, ν))⁻¹)‖ ≤ 1 / 100 := by
    have : g * (‖x (z, μ)‖ + ‖x (shift μ z, ν)‖ + ‖x (shift ν z, μ)‖ + ‖x (z, ν)‖) ≤ g * (4 * M) :=
      mul_le_mul_of_nonneg_left (by linarith) hg.le
    nlinarith
  have key := lin_curv Lg Es E3 hρ g hg (x (z, μ)) (x (shift μ z, ν)) (x (shift ν z, μ)) (x (z, ν))
    (v (z, μ)) (v (shift μ z, ν)) (v (shift ν z, μ)) (v (z, ν)) (by rw [← hhol]; exact hv) hS'
  have hU : Fch Lg (Uxv Lg g v x) z I = Fhol Lg ((Lg.expo (g • x (z, μ)) * v (z, μ)) *
      (Lg.expo (g • x (shift μ z, ν)) * v (shift μ z, ν)) *
      (Lg.expo (g • x (shift ν z, μ)) * v (shift ν z, μ))⁻¹ *
      (Lg.expo (g • x (z, ν)) * v (z, ν))⁻¹) := rfl
  rw [hU]
  set Fv := Fhol Lg ((Lg.expo (g • x (z, μ)) * v (z, μ)) *
      (Lg.expo (g • x (shift μ z, ν)) * v (shift μ z, ν)) *
      (Lg.expo (g • x (shift ν z, μ)) * v (shift ν z, μ))⁻¹ *
      (Lg.expo (g • x (z, ν)) * v (z, ν))⁻¹) with hFv
  set A := x (z, μ) + Lg.Ad (v (z, μ)) (x (shift μ z, ν)) - Lg.Ad (v (z, ν)) (x (shift ν z, μ)) - x (z, ν)
    with hA
  have hLc : Lc Lg g v x z I = A + phiC Lg g v z I := rfl
  have e1 : g⁻¹ • Fv - Lc Lg g v x z I =
      g⁻¹ • (Fv - (g • A + Lg.Log (v (z, μ) * v (shift μ z, ν) * (v (shift ν z, μ))⁻¹ * (v (z, ν))⁻¹))) := by
    rw [← hhol, hLog, hLc, smul_sub, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hg.ne', one_smul,
      one_smul]
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg)]
  have hb := key
  refine (mul_le_mul_of_nonneg_left hb (inv_pos.2 hg).le).trans ?_
  have hs : g * (‖x (z, μ)‖ + ‖x (shift μ z, ν)‖ + ‖x (shift ν z, μ)‖ + ‖x (z, ν)‖) +
      ‖Lg.Log (v (z, μ) * v (shift μ z, ν) * (v (shift ν z, μ))⁻¹ * (v (z, ν))⁻¹)‖ ≤ g * (4 * M + P) := by
    have : g * (‖x (z, μ)‖ + ‖x (shift μ z, ν)‖ + ‖x (shift ν z, μ)‖ + ‖x (z, ν)‖) ≤ g * (4 * M) :=
      mul_le_mul_of_nonneg_left (by linarith) hg.le
    nlinarith
  have s0 : 0 ≤ g * (‖x (z, μ)‖ + ‖x (shift μ z, ν)‖ + ‖x (shift ν z, μ)‖ + ‖x (z, ν)‖) +
      ‖Lg.Log (v (z, μ) * v (shift μ z, ν) * (v (shift ν z, μ))⁻¹ * (v (z, ν))⁻¹)‖ := by positivity
  have hC : 0 ≤ Es.C := by linarith [Es.C_ge]
  have := pow_le_pow_left₀ s0 hs 2
  calc g⁻¹ * (Es.C * (g * (‖x (z, μ)‖ + ‖x (shift μ z, ν)‖ + ‖x (shift ν z, μ)‖ + ‖x (z, ν)‖) +
        ‖Lg.Log (v (z, μ) * v (shift μ z, ν) * (v (shift ν z, μ))⁻¹ * (v (z, ν))⁻¹)‖) ^ 2)
      ≤ g⁻¹ * (Es.C * (g * (4 * M + P)) ^ 2) := by gcongr
    _ = Es.C * g * (4 * M + P) ^ 2 := by field_simp

theorem Ad_close (Es : LieEst Lg) (a b : G) (y : Lg.𝔤) :
    ‖Lg.Ad a y - Lg.Ad b y‖ ≤ Es.C * Lg.dist1 (a * b⁻¹) * ‖y‖ := by
  have e : Lg.Ad a y = Lg.Ad (a * b⁻¹) (Lg.Ad b y) := by
    have h : (Lg.Ad (a * b⁻¹) * Lg.Ad b) y = Lg.Ad a y := by
      rw [← map_mul, inv_mul_cancel_right]
    exact h.symm
  have := Es.ad_sub (a * b⁻¹) (Lg.Ad b y)
  rw [e]
  simpa using this

theorem T_close (Es : LieEst Lg) (E3 : LieEst3 Lg) (R : ℕ) (g : ℝ) (hg : 0 < g) (v : Conf n G)
    (x : Link n → Lg.𝔤) (z : Site n) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ e ∈ Bx R, ∀ ν, ‖x (z + dsp n e, ν)‖ ≤ M) (d : Fin 3 → ℤ) (hd : d ∈ Bx R) (y : Lg.𝔤) :
    ‖Lg.Ad (Tst (Uxv Lg g v x) z d) y - Lg.Ad (Tst v z d) y‖ ≤ Es.C * (3 * R * (g * M)) * ‖y‖ := by
  have hr := Tst_rel Lg Es R (Uxv Lg g v x) v z d hd (g * M) (by positivity) (by
    intro e he ν
    have : Uxv Lg g v x (z + dsp n e, ν) * (v (z + dsp n e, ν))⁻¹ = Lg.expo (g • x (z + dsp n e, ν)) := by
      simp [Uxv]
    rw [this]
    refine (E3.dist_expo_le _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left (hx e he ν) hg.le)
  refine (Ad_close Lg Es _ _ y).trans ?_
  have hC : 0 ≤ Es.C := by linarith [Es.C_ge]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC) (norm_nonneg _)

end Ext
end Lat3
end UVLean
