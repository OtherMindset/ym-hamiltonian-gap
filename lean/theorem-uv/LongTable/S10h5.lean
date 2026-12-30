/- Reply 22, A4, part 5: `|r̃_z| ≤ N^24 (g + η)`. No `sorry`. -/
import LongTable.S10h4

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

open Classical in
/-- **A4.** With `N ≥ 16`, `C, κ, R ≤ N`, `g N⁴⁰ ≤ 1/100`, `|φ| ≤ N³` (`φ = g⁻¹ Log hol(v)`), `|ω| ≤ η₀` and
`|log j(y)| ≤ |y|²` for `|y| ≤ 1/8`: `|r̃_z| ≤ N²⁴ (g + η₀)`. -/
theorem rt_bound {R : ℕ} (Es : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (g : ℝ) (hg : 0 < g)
    (N : ℕ) (hN : 16 ≤ N) (hC : Es.C ≤ N) (κ : ℝ) (hκ : κ ≤ N) (hRN : (R : ℝ) ≤ N)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (hm : KernelOK κ R m) (ω : (CubeLink R → G) → ℝ) (η₀ : ℝ)
    (hη : 0 ≤ η₀) (hω : ∀ c, |ω c| ≤ η₀) (jf : Lg.𝔤 → ℝ)
    (hj : ∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → |Real.log (jf y)| ≤ ‖y‖ ^ 2)
    (hg40 : g * (N : ℝ) ^ 40 ≤ 1 / 100)
    (v : Conf n G) (hvd : ∀ z I, Lg.dist1 (hol v z I) < 1 / 4)
    (hphi : ∀ z I, ‖phiC Lg g v z I‖ ≤ (N : ℝ) ^ 3) (x : Link n → Lg.𝔤)
    (hx0 : ∀ l, ¬ Blk.isFree N l → x l = 0) (z : Site n) :
    |rtz Lg N jf m ω g v x z| ≤ (N : ℝ) ^ 24 * (g + η₀) := by
  set Nr : ℝ := (N : ℝ) with hNr
  have h16 : (16 : ℝ) ≤ Nr := by rw [hNr]; exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ Nr := by linarith
  have hN0 : 0 < Nr := by linarith
  have hgk : ∀ k : ℕ, k ≤ 40 → g * Nr ^ k ≤ 1 / 100 := fun k hk =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hk) hg.le).trans hg40
  unfold rtz
  split_ifs with hc
  swap
  · simp only [abs_zero]; positivity
  have hxM : ∀ e ∈ Bx (R + 1), ∀ ν, ‖x (z + dsp n e, ν)‖ ≤ Nr ^ 4 := by
    intro e he ν
    by_cases hf : Blk.isFree N (z + dsp n e, ν)
    · exact hc e (Bx_mono (by omega) he) ν hf
    · rw [hx0 _ hf]; simp; positivity
  unfold rz
  set S1 := ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
      ((1 / (2 * g ^ 2)) * (m I J d * inner ℝ (Fch Lg (Uxv Lg g v x) z I)
          (Lg.Ad (Tst (Uxv Lg g v x) z d) (Fch Lg (Uxv Lg g v x) (z + dsp n d) J)))
        - (1 / 2) * (m I J d * inner ℝ (Lc Lg g v x z I) (T0 Lg v z d (Lc Lg g v x (z + dsp n d) J)))) with hS1
  set S2 := omegaAt ω (Uxv Lg g v x) z with hS2
  set S3 := ∑ μ : Fin 3, if Blk.isFree N (z, μ) then Real.log (jf (g • x (z, μ))) else 0 with hS3
  have b1 : |S1| ≤ 44469 * g * Nr ^ 18 := by
    have hterm : ∀ I J, ∀ d ∈ Bx R,
        |(1 / (2 * g ^ 2)) * (m I J d * inner ℝ (Fch Lg (Uxv Lg g v x) z I)
          (Lg.Ad (Tst (Uxv Lg g v x) z d) (Fch Lg (Uxv Lg g v x) (z + dsp n d) J)))
        - (1 / 2) * (m I J d * inner ℝ (Lc Lg g v x z I) (T0 Lg v z d (Lc Lg g v x (z + dsp n d) J)))|
          ≤ 183 * g * Nr ^ 15 := fun I J d hd =>
      rz_term Lg Es E3 hρ g hg N hN hC κ hκ hRN m hm hg40 v hvd hphi x z hxM I J d hd
    have hcard : ((Bx R).card : ℝ) ≤ 27 * Nr ^ 3 := by
      rw [card_Bx]; push_cast
      have : (2 * (R : ℝ) + 1) ≤ 3 * Nr := by linarith
      calc (2 * (R : ℝ) + 1) ^ 3 ≤ (3 * Nr) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
        _ = 27 * Nr ^ 3 := by ring
    calc |S1| ≤ ∑ I : Fin 3, |∑ J : Fin 3, ∑ d ∈ Bx R, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ I : Fin 3, ∑ J : Fin 3, |∑ d ∈ Bx R, _| :=
          Finset.sum_le_sum fun I _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, (183 * g * Nr ^ 15) :=
          Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => hterm I J d hd)
      _ = 9 * ((Bx R).card : ℝ) * (183 * g * Nr ^ 15) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 9 * (27 * Nr ^ 3) * (183 * g * Nr ^ 15) := by gcongr
      _ = 44469 * g * Nr ^ 18 := by ring
  have b2 : |S2| ≤ η₀ := hω _
  have b3 : |S3| ≤ g := by
    have hM : ∀ μ : Fin 3, ‖g • x (z, μ)‖ ≤ g * Nr ^ 4 := by
      intro μ
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hg]
      refine mul_le_mul_of_nonneg_left ?_ hg.le
      have := hxM 0 (by rw [mem_Bx]; intro k; simp; positivity) μ
      have z0 : z + dsp n (0 : ZP) = z := by
        have : dsp n (0 : ZP) = 0 := by funext i; simp [dsp]
        rw [this, add_zero]
      rwa [z0] at this
    have hs : g * Nr ^ 4 ≤ 1 / 100 := by
      have := hgk 4 (by norm_num); exact this
    have each : ∀ μ : Fin 3, |if Blk.isFree N (z, μ) then Real.log (jf (g • x (z, μ))) else 0| ≤ g * (1 / 100) := by
      intro μ
      split_ifs
      · refine (hj _ ((hM μ).trans (by linarith))).trans ?_
        have h0 := norm_nonneg (g • x (z, μ))
        calc ‖g • x (z, μ)‖ ^ 2 ≤ (g * Nr ^ 4) ^ 2 := pow_le_pow_left₀ h0 (hM μ) 2
          _ = g * (g * Nr ^ 8) := by ring
          _ ≤ g * (1 / 100) := by
              have := hgk 8 (by norm_num)
              exact mul_le_mul_of_nonneg_left this hg.le
      · simp; positivity
    calc |S3| ≤ ∑ μ : Fin 3, |if Blk.isFree N (z, μ) then Real.log (jf (g • x (z, μ))) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ μ : Fin 3, g * (1 / 100) := Finset.sum_le_sum fun μ _ => each μ
      _ ≤ g := by simp; nlinarith
  have hbig : 44469 * g * Nr ^ 18 + η₀ + g ≤ Nr ^ 24 * (g + η₀) := by
    have p4 : (65536 : ℝ) ≤ Nr ^ 4 := by
      calc (65536 : ℝ) = 16 ^ 4 := by norm_num
        _ ≤ Nr ^ 4 := pow_le_pow_left₀ (by norm_num) h16 4
    have p2 : (1 : ℝ) ≤ Nr ^ 2 := one_le_pow₀ h1
    have e1 : 44469 * g * Nr ^ 18 ≤ g * Nr ^ 22 := by
      have : 44469 ≤ Nr ^ 4 := by linarith
      have e : g * Nr ^ 22 = (g * Nr ^ 18) * Nr ^ 4 := by ring
      rw [e]
      have : 0 ≤ g * Nr ^ 18 := by positivity
      nlinarith
    have e2 : g ≤ g * Nr ^ 22 := by
      have : (1 : ℝ) ≤ Nr ^ 22 := one_le_pow₀ h1
      nlinarith
    have e3 : g * Nr ^ 22 ≤ (Nr ^ 24 * g) / 2 := by
      have : (2 : ℝ) ≤ Nr ^ 2 := by nlinarith
      have e : Nr ^ 24 * g = (g * Nr ^ 22) * Nr ^ 2 := by ring
      rw [e]
      have : 0 ≤ g * Nr ^ 22 := by positivity
      nlinarith
    have e4 : η₀ ≤ Nr ^ 24 * η₀ := by
      have : (1 : ℝ) ≤ Nr ^ 24 := one_le_pow₀ h1
      nlinarith
    nlinarith
  calc |S1 + S2 - S3| ≤ |S1| + |S2| + |S3| := by
        refine (abs_sub _ _).trans ?_
        have := abs_add_le S1 S2
        linarith
    _ ≤ _ := by linarith

end Ext
end Lat3
end UVLean
