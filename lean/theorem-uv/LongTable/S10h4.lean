/- Reply 22, A4, part 4: `|r̃_z| ≤ N^24 (g + η)`. No `sorry`. -/
import LongTable.S10h3

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

/-- one term of `r_z`, with `|x| ≤ N⁴`, `|φ| ≤ N³`, `g N⁴⁰ ≤ 1/100`, `N ≥ 16`. -/
theorem rz_term {R : ℕ} (Es : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (g : ℝ) (hg : 0 < g)
    (N : ℕ) (hN : 16 ≤ N) (hC : Es.C ≤ N) (κ : ℝ) (hκ : κ ≤ N) (hRN : (R : ℝ) ≤ N)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (hm : KernelOK κ R m) (hg40 : g * (N : ℝ) ^ 40 ≤ 1 / 100)
    (v : Conf n G) (hvd : ∀ z I, Lg.dist1 (hol v z I) < 1 / 4)
    (hphi : ∀ z I, ‖phiC Lg g v z I‖ ≤ (N : ℝ) ^ 3) (x : Link n → Lg.𝔤) (z : Site n)
    (hxM : ∀ e ∈ Bx (R + 1), ∀ ν, ‖x (z + dsp n e, ν)‖ ≤ (N : ℝ) ^ 4)
    (I J : Fin 3) (d : ZP) (hd : d ∈ Bx R) :
    |(1 / (2 * g ^ 2)) * (m I J d * inner ℝ (Fch Lg (Uxv Lg g v x) z I)
          (Lg.Ad (Tst (Uxv Lg g v x) z d) (Fch Lg (Uxv Lg g v x) (z + dsp n d) J)))
        - (1 / 2) * (m I J d * inner ℝ (Lc Lg g v x z I) (T0 Lg v z d (Lc Lg g v x (z + dsp n d) J)))|
      ≤ 183 * g * (N : ℝ) ^ 15 := by
  set Nr : ℝ := (N : ℝ) with hNr
  have h16 : (16 : ℝ) ≤ Nr := by rw [hNr]; exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ Nr := by linarith
  have hN0 : 0 < Nr := by linarith
  have hgk : ∀ k : ℕ, k ≤ 40 → g * Nr ^ k ≤ 1 / 100 := fun k hk =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hk) hg.le).trans hg40
  set M : ℝ := Nr ^ 4 with hM
  set P : ℝ := Nr ^ 3 with hP
  have hM0 : 0 ≤ M := by positivity
  have hP0 : 0 ≤ P := by positivity
  have hP4 : P ≤ M := pow_le_pow_right₀ h1 (by norm_num)
  have hCn : 0 ≤ Es.C := by linarith [Es.C_ge]
  have hRn : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h4P : 4 * M + P ≤ 5 * M := by linarith
  have hS : g * (4 * M + P) ≤ 1 / 100 := by
    have := hgk 5 (by norm_num)
    have e : g * (5 * M) ≤ g * Nr ^ 5 := by
      rw [hM]
      have : 5 * Nr ^ 4 ≤ Nr ^ 5 := by
        rw [pow_succ]; nlinarith [pow_pos hN0 4]
      exact mul_le_mul_of_nonneg_left this hg.le
    nlinarith [mul_le_mul_of_nonneg_left h4P hg.le]
  -- the two plaquettes
  have z0 : z + dsp n (0 : ZP) = z := by
    have : dsp n (0 : ZP) = 0 := by funext i; simp [dsp]
    rw [this, add_zero]
  have hPlI : PlaqM Lg x z I M := by
    have := plaqM_of Lg x z R M hxM 0 (by rw [mem_Bx]; intro k; simp) I
    rwa [z0] at this
  have hPlJ : PlaqM Lg x (z + dsp n d) J M := plaqM_of Lg x z R M hxM d hd J
  set δ : ℝ := 25 * g * Nr ^ 9 with hδ
  have hδ4 : δ ≤ M := by
    have := hgk 5 (by norm_num)
    rw [hδ, hM]
    have e : 25 * g * Nr ^ 9 = (25 * (g * Nr ^ 5)) * Nr ^ 4 := by ring
    rw [e]
    have : 25 * (g * Nr ^ 5) ≤ 1 := by nlinarith
    nlinarith [pow_pos hN0 4]
  have hFl : ∀ (w : Site n) (K : Fin 3), PlaqM Lg x w K M →
      ‖g⁻¹ • Fch Lg (Uxv Lg g v x) w K - Lc Lg g v x w K‖ ≤ δ := by
    intro w K hw
    refine (Fch_lin Lg Es E3 hρ g hg v x w K M P hM0 hP0 hw (hvd w K) (hphi w K) hS).trans ?_
    rw [hδ]
    have : (4 * M + P) ^ 2 ≤ (5 * M) ^ 2 := pow_le_pow_left₀ (by positivity) h4P 2
    have h2 : Es.C * g * (4 * M + P) ^ 2 ≤ Nr * g * (5 * M) ^ 2 := by
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hCn hg.le)
      refine this.trans ?_
      have : Es.C * g ≤ Nr * g := mul_le_mul_of_nonneg_right hC hg.le
      exact mul_le_mul_of_nonneg_right this (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [hM]; ring
  have hLn : ∀ (w : Site n) (K : Fin 3), PlaqM Lg x w K M → ‖Lc Lg g v x w K‖ ≤ 5 * M := by
    intro w K hw
    obtain ⟨a1, a2, a3, a4⟩ := hw
    have := L0_norm_le Lg v x w K
    have h5 : ‖Lc Lg g v x w K‖ ≤ ‖L0 Lg v x w K‖ + ‖phiC Lg g v w K‖ := norm_add_le _ _
    have := hphi w K
    linarith
  have hL1 := hLn z I hPlI
  have hL2 := hLn _ J hPlJ
  set a := g⁻¹ • Fch Lg (Uxv Lg g v x) z I
  set a' := Lc Lg g v x z I
  set b := g⁻¹ • Fch Lg (Uxv Lg g v x) (z + dsp n d) J
  set b' := Lc Lg g v x (z + dsp n d) J
  have hb1 : ‖b‖ ≤ 6 * M := by
    have := hFl _ J hPlJ
    have := norm_le_insert' b b'
    have := norm_sub_norm_le b b'
    linarith
  have hTc := T_close Lg Es E3 R g hg v x z M hM0
    (fun e he ν => hxM e (Bx_mono (Nat.le_succ R) he) ν) d hd b
  set τ : ℝ := 3 * g * Nr ^ 6 with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hcoef : Es.C * (3 * R * (g * M)) ≤ τ := by
    have : Es.C * (3 * R * (g * M)) ≤ Nr * (3 * Nr * (g * M)) := by
      have h1' : (3 : ℝ) * R * (g * M) ≤ 3 * Nr * (g * M) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact mul_le_mul hC h1' (by positivity) (by positivity)
    refine this.trans (le_of_eq ?_)
    rw [hτ, hM]; ring
  have hT : ‖Lg.Ad (Tst (Uxv Lg g v x) z d) b - T0 Lg v z d b‖ ≤ τ * (6 * M) := by
    refine hTc.trans ?_
    exact mul_le_mul hcoef hb1 (norm_nonneg _) hτ0
  have key := term_gen (Lg.Ad (Tst (Uxv Lg g v x) z d)) (T0 Lg v z d) a a' b b' δ (5 * M) (6 * M) τ
    (by have := hFl z I hPlI; simpa [a, a'] using this) (by have := hFl _ J hPlJ; simpa [b, b'] using this)
    hL1 hb1 hT hτ0
  -- the algebra of the term
  have hmk : |m I J d| ≤ κ := abs_m_le hm I J d
  have eterm : (1 / (2 * g ^ 2)) * (m I J d * inner ℝ (Fch Lg (Uxv Lg g v x) z I)
          (Lg.Ad (Tst (Uxv Lg g v x) z d) (Fch Lg (Uxv Lg g v x) (z + dsp n d) J)))
        - (1 / 2) * (m I J d * inner ℝ (Lc Lg g v x z I) (T0 Lg v z d (Lc Lg g v x (z + dsp n d) J)))
      = (m I J d / 2) * (inner ℝ a (Lg.Ad (Tst (Uxv Lg g v x) z d) b) - inner ℝ a' (T0 Lg v z d b')) := by
    have h : inner ℝ a (Lg.Ad (Tst (Uxv Lg g v x) z d) b) = (1 / g ^ 2) *
        inner ℝ (Fch Lg (Uxv Lg g v x) z I)
          (Lg.Ad (Tst (Uxv Lg g v x) z d) (Fch Lg (Uxv Lg g v x) (z + dsp n d) J)) := by
      simp only [a, b, map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp
    rw [h]; field_simp; rfl
  rw [eterm, abs_mul]
  have hnum : δ * (6 * M) + 5 * M * (τ * (6 * M) + δ) ≤ 365 * g * Nr ^ 14 := by
    rw [hδ, hτ, hM]
    have e : 25 * g * Nr ^ 9 * (6 * Nr ^ 4) + 5 * Nr ^ 4 * (3 * g * Nr ^ 6 * (6 * Nr ^ 4) + 25 * g * Nr ^ 9)
        = 275 * g * Nr ^ 13 + 90 * g * Nr ^ 14 := by ring
    rw [e]
    have : g * Nr ^ 13 ≤ g * Nr ^ 14 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) hg.le
    nlinarith
  have hfin : |m I J d / 2| ≤ Nr / 2 := by
    rw [abs_div, abs_two]
    have : |m I J d| ≤ Nr := hmk.trans hκ
    linarith
  calc |m I J d / 2| * |inner ℝ a (Lg.Ad (Tst (Uxv Lg g v x) z d) b) - inner ℝ a' (T0 Lg v z d b')|
      ≤ (Nr / 2) * (365 * g * Nr ^ 14) :=
        mul_le_mul hfin (key.trans hnum) (abs_nonneg _) (by positivity)
    _ ≤ 183 * g * Nr ^ 15 := by
        have : (Nr / 2) * (365 * g * Nr ^ 14) = 182.5 * g * Nr ^ 15 := by ring
        rw [this]
        have : 0 ≤ g * Nr ^ 15 := by positivity
        nlinarith

end Ext
end Lat3
end UVLean
