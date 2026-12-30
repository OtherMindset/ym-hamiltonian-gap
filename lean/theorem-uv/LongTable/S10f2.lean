/- Reply 22, A6 (second half), part 2: `|x_e| ≤ C N² max |L⁰x|` for `V = 1`. No `sorry`. -/
import LongTable.S10f1
import LongTable.S10e4

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk
open Cube7

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

theorem plaq_bound (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (t : ℝ) (ht : 0 < t)
    (x1 x2 x3 x4 : Lg.𝔤) (hS : t * (‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖) ≤ 1 / 100) :
    Lg.dist1 (Lg.expo (t • x1) * Lg.expo (t • x2) * (Lg.expo (t • x3))⁻¹ * (Lg.expo (t • x4))⁻¹) ≤
      t * ‖x1 + x2 - x3 - x4‖ + E.C * (t * (‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖)) ^ 2 := by
  have n1 := norm_nonneg x1
  have n2 := norm_nonneg x2
  have n3 := norm_nonneg x3
  have n4 := norm_nonneg x4
  have d : ∀ x : Lg.𝔤, t * ‖x‖ ≤ 1 / 100 → Lg.dist1 (Lg.expo (t • x)) ≤ t * ‖x‖ := by
    intro x hx
    have := E3.dist_expo_le (t • x)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at this
  have d1 := d x1 (by nlinarith)
  have d2 := d x2 (by nlinarith)
  have d3 := d x3 (by nlinarith)
  have d4 := d x4 (by nlinarith)
  have hd : Lg.dist1 (Lg.expo (t • x1) * Lg.expo (t • x2) * (Lg.expo (t • x3))⁻¹ * (Lg.expo (t • x4))⁻¹) ≤
      t * (‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖) := by
    have m1 := E.dist_mul (Lg.expo (t • x1) * Lg.expo (t • x2) * (Lg.expo (t • x3))⁻¹) (Lg.expo (t • x4))⁻¹
    have m2 := E.dist_mul (Lg.expo (t • x1) * Lg.expo (t • x2)) (Lg.expo (t • x3))⁻¹
    have m3 := E.dist_mul (Lg.expo (t • x1)) (Lg.expo (t • x2))
    rw [Lg.dist1_inv] at m1 m2
    nlinarith
  have hlt : Lg.dist1 (Lg.expo (t • x1) * Lg.expo (t • x2) * (Lg.expo (t • x3))⁻¹ * (Lg.expo (t • x4))⁻¹) < 1 / 4 := by
    linarith
  have lc := lin_curv Lg E E3 hρ t ht x1 x2 x3 x4 1 1 1 1 (by simpa using (by norm_num : (0:ℝ) < 1/4) |>.trans_eq' (by simp [Lg.dist1_one]))
    (by simp [Lg.Log_one]; nlinarith)
  simp only [mul_one, inv_one, Lg.Log_one, norm_zero, add_zero, map_one] at lc
  have hF : Lg.Ad 1 = LinearIsometryEquiv.refl ℝ Lg.𝔤 := by rw [map_one]; rfl
  have h1x : ((1 : Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)) x2 = x2 := rfl
  have h1y : ((1 : Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)) x3 = x3 := rfl
  rw [h1x, h1y] at lc
  have hFh : Fhol Lg (Lg.expo (t • x1) * Lg.expo (t • x2) * (Lg.expo (t • x3))⁻¹ * (Lg.expo (t • x4))⁻¹)
      = Lg.Log (Lg.expo (t • x1) * Lg.expo (t • x2) * (Lg.expo (t • x3))⁻¹ * (Lg.expo (t • x4))⁻¹) := by
    unfold Fhol; rw [if_pos hlt]
  have h2 := dist1_le_Log Lg hρ _ hlt
  rw [← hFh] at h2
  have h3 := norm_sub_norm_le (Fhol Lg (Lg.expo (t • x1) * Lg.expo (t • x2) * (Lg.expo (t • x3))⁻¹ * (Lg.expo (t • x4))⁻¹))
    (t • (x1 + x2 - x3 - x4))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h3
  linarith

theorem dist_expo_ge (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (y : Lg.𝔤) (hy : ‖y‖ ≤ 1 / 8) :
    2 / (Real.pi * Lg.ρ) * ‖y‖ ≤ Lg.dist1 (Lg.expo y) := by
  have hlt := E3.dist_expo_lt y hy
  rw [Lg.norm_Log _ hlt, E3.Log_expo y hy]
  have hρ0 : 0 < Lg.ρ := by linarith
  have hx : ‖y‖ / (2 * Lg.ρ) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, norm_nonneg y]
  have := Real.mul_le_sin (by positivity) hx
  have e : 2 / (Real.pi * Lg.ρ) * ‖y‖ = 2 * (2 / Real.pi * (‖y‖ / (2 * Lg.ρ))) := by
    field_simp
  rw [e]; linarith

section
variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

/-- **A6, second half, `V = 1`, linear form.** -/
theorem free_bound_one (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (x : Link n' → Lg.𝔤) (hx : ∀ l, ¬ isFree N l → x l = 0)
    (q : Site n) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ z I, Cube7.PlaqIn (N : ℤ) z I → ‖Ext.L0 Lg (1 : Conf n' G) x (embSite N n' q + dsp n' z) I‖ ≤ M)
    (l : Link n') (hl : csS N l.1 = q) :
    ‖x l‖ ≤ 8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2 * M := by
  set B := Ext.nx1 Lg x + 1 with hB
  have hB1 : 1 ≤ B := by have := Ext.nx1_nonneg Lg x; linarith
  have hC : 0 ≤ E.C := by linarith [E.C_ge]
  have hρ0 : 0 < Lg.ρ := by linarith
  set K := 8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2 with hK
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hKpos : 0 < K := by positivity
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / (400 * B) → ‖x l‖ ≤ K * (M + 16 * E.C * B ^ 2 * t) := by
    intro t ht ht0
    have htB : t * B ≤ 1 / 400 := by
      rw [le_div_iff₀ (by positivity)] at ht0; linarith
    set hh : Link n' → G := fun l' => Lg.expo (t • x l') with hhd
    have hz : ∀ l', (isTree N l' ∨ isEdge N l') → hh l' = 1 := by
      intro l' hl'
      have : x l' = 0 := hx l' (fun hf => by rcases hl' with a | a; exact hf.1 a; exact hf.2 a)
      simp only [hhd, this, smul_zero, Lg.expo_zero]
    have hUt := Ucfg_hh (n := n) N hh hz
    have hfb := hfree_bound Lg E N hN h hn (Ucfg N hh (1 : Conf n G)) q
      (t * M + E.C * (4 * t * B) ^ 2) (by positivity) (fun z I hzI => by
        rw [show holZ (pull n' (embSite N n' q) (Ucfg N hh (1 : Conf n G))) z I =
          hol (Ucfg N hh (1 : Conf n G)) (embSite N n' q + dsp n' z) I from (pull_hol n' _ _ z I).symm]
        rw [hUt]
        set w := embSite N n' q + dsp n' z
        have hxi : ∀ l', ‖x l'‖ ≤ B := fun l' => (Ext.norm_le_nx1 Lg x l').trans (by linarith)
        have hS : t * (‖x (w, (planeDirs I).1)‖ + ‖x (shift (planeDirs I).1 w, (planeDirs I).2)‖ +
            ‖x (shift (planeDirs I).2 w, (planeDirs I).1)‖ + ‖x (w, (planeDirs I).2)‖) ≤ 1 / 100 := by
          have := hxi (w, (planeDirs I).1); have := hxi (shift (planeDirs I).1 w, (planeDirs I).2)
          have := hxi (shift (planeDirs I).2 w, (planeDirs I).1); have := hxi (w, (planeDirs I).2)
          nlinarith
        have pb := plaq_bound Lg E E3 hρ t ht _ _ _ _ hS
        have hL := hM z I hzI
        rw [Ext.L0_one] at hL
        have e : hol hh w I = Lg.expo (t • x (w, (planeDirs I).1)) *
            Lg.expo (t • x (shift (planeDirs I).1 w, (planeDirs I).2)) *
            (Lg.expo (t • x (shift (planeDirs I).2 w, (planeDirs I).1)))⁻¹ *
            (Lg.expo (t • x (w, (planeDirs I).2)))⁻¹ := rfl
        rw [e]
        refine pb.trans (add_le_add (mul_le_mul_of_nonneg_left hL ht.le) ?_)
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hC
        have := hxi (w, (planeDirs I).1); have := hxi (shift (planeDirs I).1 w, (planeDirs I).2)
        have := hxi (shift (planeDirs I).2 w, (planeDirs I).1); have := hxi (w, (planeDirs I).2)
        nlinarith) l hl
    rw [hfree_Ucfg N hN h hn hh hz l] at hfb
    have hlow := dist_expo_ge Lg E3 hρ (t • x l) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have := Ext.norm_le_nx1 Lg x l
      nlinarith)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hlow
    have h2 : 2 / (Real.pi * Lg.ρ) * (t * ‖x l‖) ≤ 16 * (N : ℝ) ^ 2 * (t * M + E.C * (4 * t * B) ^ 2) :=
      hlow.trans hfb
    have hpi := Real.pi_pos
    have : ‖x l‖ * (2 / (Real.pi * Lg.ρ)) * t ≤ 16 * (N : ℝ) ^ 2 * (M + 16 * E.C * B ^ 2 * t) * t := by
      nlinarith
    have h3 := le_of_mul_le_mul_right this ht
    have e2 : ‖x l‖ * (2 / (Real.pi * Lg.ρ)) = ‖x l‖ * 2 / (Real.pi * Lg.ρ) := by ring
    rw [e2, div_le_iff₀ (by positivity)] at h3
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK' : 0 < K * (16 * E.C * B ^ 2) + 1 := by positivity
  set t := min (1 / (400 * B)) (ε / (K * (16 * E.C * B ^ 2) + 1)) with htd
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have := key t ht0 (min_le_left _ _)
  have h4 : t ≤ ε / (K * (16 * E.C * B ^ 2) + 1) := min_le_right _ _
  rw [le_div_iff₀ hK'] at h4
  nlinarith

end

end Blk
end Lat3
end UVLean
