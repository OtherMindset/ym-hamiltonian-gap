/- Job Eb7, part 6: 7d, `S_cl/τ = 𝒬/τ + Σ r_e + Σ r_p`, with `r_e`, `r_p` small and local. No `sorry`. -/
import LongTable.Eb7e

open Finset Filter Topology UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Stmt

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G)
variable {L : ℕ} [NeZero L] (s : Step G L)

/-- the truncated field of the step -/
noncomputable def wS (i : ℕ) : EE L L Lg.𝔤 :=
  wU Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i

/-- `𝒬` -/
noncomputable def Qc : ℝ :=
  Qfun (curlU Lg s.U) s.S (s.κ Lg) (s.θ Lg) (s.F Lg) (wS Lg s)

/-- `r_e` -/
noncomputable def rE (l : Link L) : ℝ :=
  1 / (2 * s.τ) * (1 / (s.S : ℝ) * ∑ i ∈ range s.S,
    (‖s.ξ Lg i l‖ ^ 2 - ‖s.θ Lg l + (s.S : ℝ) • (wS Lg s (i + 1) l - wS Lg s i l)‖ ^ 2))

/-- `r_p` -/
noncomputable def rP (p : Sites L) : ℝ :=
  s.c ^ 2 / s.τ * (1 / (s.S : ℝ) * Sp s.S fun i =>
    D.f (holS (xF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i) p)
      - 1 / Lg.ρ ^ 2 * ‖PhiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i p‖ ^ 2)

/-- **7d, the identity** -/
theorem scl_split :
    Scl D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.c / s.τ
      = Qc Lg s / s.τ + (∑ l, rE Lg s l + ∑ p, rP D Lg s p) := by
  have ePhi : ∀ i : ℕ, s.F Lg + curlU Lg s.U (((i : ℝ) / (s.S : ℝ)) • s.θ Lg + wS Lg s i)
      = PhiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i := by
    intro i
    unfold PhiF wS wU
    rw [map_add, map_smul, add_assoc]
  have nE : ∀ v : EE L L Lg.𝔤, ‖v‖ ^ 2 = ∑ l, ‖v l‖ ^ 2 := fun v => PiLp.norm_sq_eq_of_L2 _ v
  have nF : ∀ v : FF L L Lg.𝔤, ‖v‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 := fun v => PiLp.norm_sq_eq_of_L2 _ v
  have hQ : Qc Lg s = (1 / (2 * (s.S : ℝ))) * ∑ i ∈ range s.S,
        ∑ l, ‖s.θ Lg l + (s.S : ℝ) • (wS Lg s (i + 1) l - wS Lg s i l)‖ ^ 2
      + (s.κ Lg / s.S) * Sp s.S (fun i => ∑ p,
        ‖PhiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i p‖ ^ 2) := by
    unfold Qc Qfun
    simp only [ePhi]
    congr 1
    · congr 1
      exact sum_congr rfl fun i _ => by rw [nE]; rfl
    · congr 1
      exact congrArg _ (funext fun i => nF _)
  have spS : ∀ (n : ℕ) (g : Sites L → ℕ → ℝ),
      ∑ p, Sp n (g p) = Sp n (fun i => ∑ p, g p i) := by
    intro n g
    unfold Sp
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  have hE : ∑ l, rE Lg s l = 1 / (2 * s.τ) * (1 / (s.S : ℝ) * ∑ i ∈ range s.S,
      (∑ l, ‖s.ξ Lg i l‖ ^ 2
        - ∑ l, ‖s.θ Lg l + (s.S : ℝ) • (wS Lg s (i + 1) l - wS Lg s i l)‖ ^ 2)) := by
    unfold rE
    rw [← mul_sum, ← mul_sum, sum_comm]
    simp only [sum_sub_distrib]
  have hP : ∑ p, rP D Lg s p = s.c ^ 2 / s.τ * (1 / (s.S : ℝ) *
      (Sp s.S (fun i => ∑ p, D.f (holS (xF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i) p))
       - 1 / Lg.ρ ^ 2 * Sp s.S (fun i => ∑ p,
          ‖PhiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i p‖ ^ 2))) := by
    unfold rP
    rw [← mul_sum, ← mul_sum, spS]
    congr 2
    unfold Sp
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [sum_sub_distrib, ← mul_sum]; ring
  have hS : Scl D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.c
      = 1 / (s.S : ℝ) * ∑ i ∈ range s.S, (1 / 2) * ∑ l, ‖s.ξ Lg i l‖ ^ 2
        + s.c ^ 2 * (1 / (s.S : ℝ) * Sp s.S fun i => ∑ p,
          D.f (holS (xF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i) p)) := rfl
  have hκ : s.κ Lg = s.c ^ 2 * (1 / Lg.ρ ^ 2) := by unfold Step.κ; ring
  rw [hS, hQ, hE, hP]
  simp only [sum_sub_distrib, ← mul_sum]
  generalize (∑ i ∈ range s.S, ∑ l, ‖s.ξ Lg i l‖ ^ 2) = X
  generalize (∑ i ∈ range s.S,
    ∑ l, ‖s.θ Lg l + (s.S : ℝ) • (wS Lg s (i + 1) l - wS Lg s i l)‖ ^ 2) = Y
  generalize (Sp s.S fun i => ∑ p,
    D.f (holS (xF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i) p)) = A
  generalize (Sp s.S fun i => ∑ p,
    ‖PhiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i p‖ ^ 2) = B
  rw [hκ]
  ring

variable {D Lg s}

/-- **7d, `r_e`** -/
theorem rE_bound {C : ℝ} (hC : Chart Lg C) {p0a : ℝ} (hτ : 0 < s.τ) (hp : 1 ≤ p0a)
    (hκ0 : 0 ≤ s.κ Lg) (hκ1 : s.κ Lg ≤ 1 / 16)
    (hM1 : p0a * Real.sqrt s.τ ≤ 1 / 300) (hM2 : 8 * C * (p0a * Real.sqrt s.τ) ≤ 1)
    (l : Link L) (hsm : Small Lg (s.θ Lg) (s.F Lg) l (s.m + 1) (p0a * Real.sqrt s.τ)) :
    |rE Lg s l| ≤ 14 * C * p0a ^ 3 * Real.sqrt s.τ := by
  set M : ℝ := p0a * Real.sqrt s.τ with hM
  have M0 : 0 ≤ M := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have C0 := hC.C_nonneg
  have S0 : 0 < s.S := by unfold Step.S; omega
  have Sr : (0 : ℝ) < (s.S : ℝ) := by exact_mod_cast S0
  have one : ∀ i ∈ range s.S, |‖s.ξ Lg i l‖ ^ 2
      - ‖s.θ Lg l + (s.S : ℝ) • (wS Lg s (i + 1) l - wS Lg s i l)‖ ^ 2| ≤ 28 * C * M ^ 3 := by
    intro i hi
    have hi' : i + 1 ≤ s.S := by have := mem_range.1 hi; omega
    have h1 : ‖s.ξ Lg i l - (s.θ Lg l + (s.S : ℝ) • (wS Lg s (i + 1) l - wS Lg s i l))‖
        ≤ 4 * C * M ^ 2 := by
      rw [← sub_sub]
      exact shift_one Lg s.U s.S (s.κ Lg) (s.θ Lg) (s.F Lg) hC S0 hκ0 hκ1 M0 hM1 hsm i hi'
    have h2 := xi_le hC s hκ0 hκ1 M0 hM1 hM2 l hsm i hi'
    set a := s.ξ Lg i l
    set b := s.θ Lg l + (s.S : ℝ) • (wS Lg s (i + 1) l - wS Lg s i l)
    have h3 : 4 * C * M ^ 2 ≤ M := by
      have := mul_le_mul_of_nonneg_right (show 4 * C * M ≤ 1 by nlinarith) M0
      nlinarith
    have hb : ‖b‖ ≤ 4 * M := by
      have := norm_sub_norm_le b a
      rw [norm_sub_rev] at this
      linarith
    have e : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    refine (mul_le_mul ((abs_norm_sub_norm_le a b).trans h1) (show ‖a‖ + ‖b‖ ≤ 7 * M by linarith)
      (add_nonneg (norm_nonneg a) (norm_nonneg b)) (by positivity)).trans (le_of_eq (by ring))
  have hsum : |1 / (s.S : ℝ) * ∑ i ∈ range s.S, (‖s.ξ Lg i l‖ ^ 2
      - ‖s.θ Lg l + (s.S : ℝ) • (wS Lg s (i + 1) l - wS Lg s i l)‖ ^ 2)| ≤ 28 * C * M ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (s.S : ℝ))]
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum one))
      (by positivity)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  unfold rE
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * s.τ))]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  have e : M ^ 3 = p0a ^ 3 * Real.sqrt s.τ * s.τ := by
    rw [hM, mul_pow, pow_succ (Real.sqrt s.τ) 2, Real.sq_sqrt hτ.le]; ring
  rw [e]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- **7d, `r_p`** -/
theorem rP_bound {C C3 : ℝ} (hC : Chart Lg C) (C30 : 0 ≤ C3)
    (h3d : ∀ (U : Link L → G) (y : EE L L Lg.𝔤) (z : Sites L),
      Lg.dist1 (holS U z) < 1 / 4 → ‖Lg.Log (holS U z)‖ ≤ 1 / 100 →
      ‖y (z, 0)‖ ≤ 1 / 100 → ‖y (z + e0, 1)‖ ≤ 1 / 100 → ‖y (z + e1, 0)‖ ≤ 1 / 100 →
      ‖y (z, 1)‖ ≤ 1 / 100 →
      ‖Lg.Log (holS (fun l => U l * Lg.expo (y l)) z) - Lg.Log (holS U z) - curlU Lg U y z‖
        ≤ C3 * (‖Lg.Log (holS U z)‖
                * (‖y (z, 0)‖ + ‖y (z + e0, 1)‖ + ‖y (z + e1, 0)‖ + ‖y (z, 1)‖)
            + (‖y (z, 0)‖ + ‖y (z + e0, 1)‖ + ‖y (z + e1, 0)‖ + ‖y (z, 1)‖) ^ 2))
    (H : GrpOK Lg) (hρ1 : 1 ≤ Lg.ρ)
    (hf : ∀ g, Lg.dist1 g < 1 / 4 → ‖Lg.Log g‖ ≤ 1 / 2 →
      |D.f g - ‖Lg.Log g‖ ^ 2 / Lg.ρ ^ 2| ≤ ‖Lg.Log g‖ ^ 4)
    (hLogd : ∀ g, Lg.dist1 g < 1 / 4 → ‖Lg.Log g‖ ≤ 4 * Lg.dist1 g)
    {p0a : ℝ} (hτ : 0 < s.τ) (hτ4 : s.τ ≤ 1 / 4) (hp : 1 ≤ p0a) (hc : s.c ^ 2 ≤ 1)
    (hκ0 : 0 ≤ s.κ Lg) (hκ1 : s.κ Lg ≤ 1 / 16)
    (hM1 : p0a * Real.sqrt s.τ ≤ 1 / 300) (hM3 : 1000 * (C3 + 1) * (p0a * Real.sqrt s.τ) ≤ 1)
    (p : Sites L) (hSF : s.SF Lg (s.m + 2) (p0a * Real.sqrt s.τ) p) :
    |rP D Lg s p| ≤ (1500 * C3 + 2000) * p0a ^ 3 * Real.sqrt s.τ := by
  set M : ℝ := p0a * Real.sqrt s.τ with hM
  have M0 : 0 ≤ M := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have S0 : 0 < s.S := by unfold Step.S; omega
  have Sr : (0 : ℝ) < (s.S : ℝ) := by exact_mod_cast S0
  have C3M : C3 * M ≤ 1 / 1000 := by
    have h := mul_le_mul_of_nonneg_right (show C3 ≤ C3 + 1 by linarith) M0
    nlinarith
  have hl : ((p, 0) : Link L) ∈ linksOf (a := L) (b := L) p := by simp [linksOf]
  have hb : ((p, 0) : Link L) ∈ Ball (a := L) (b := L) ((p, 0) : Link L) (s.m + 2) :=
    ball_mono _ (Nat.zero_le _) (by simp [Ball])
  have hF := (hSF _ hl _ hb).2.2 p (mem_plaqOf_of _ _ hl)
  have hFU : s.F Lg p = Lg.Log (holS s.U p) := rfl
  have hFn : ‖Lg.Log (holS s.U p)‖ ≤ M := hFU ▸ hF.2
  have hd : Lg.dist1 (holS s.U p) ≤ M := hol_of_SF H s hSF
  have one : ∀ i ∈ range (s.S + 1),
      |D.f (holS (xF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i) p)
        - 1 / Lg.ρ ^ 2 * ‖PhiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i p‖ ^ 2|
        ≤ (1500 * C3 + 2000) * M ^ 3 := by
    intro i hi
    have hi' : i ≤ s.S := by have := mem_range.1 hi; omega
    set z := zF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i with hz
    have zb : ∀ l ∈ linksOf (a := L) (b := L) p, ‖z l‖ ≤ (5 / 4) * M := by
      intro l hl'
      have hsm := small_of_SF s hSF l hl'
      have hw := w_sup Lg s.U s.S (s.κ Lg) (s.θ Lg) (s.F Lg) (e := l) (n := s.m + 1) (M := M)
        S0 hκ0 hκ1 M0 hsm (s.m + 1) 0 (by omega) l (by simp [Ball]) i hi'
      have hθ : ‖s.θ Lg l‖ ≤ M := (hsm l (by
        exact ball_mono l (Nat.zero_le _) (by simp [Ball]))).1
      have hsi : ‖((i : ℝ) / (s.S : ℝ)) • s.θ Lg l‖ ≤ M := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have : (i : ℝ) / (s.S : ℝ) ≤ 1 := by
          rw [div_le_one Sr]; exact_mod_cast hi'
        exact (mul_le_of_le_one_left (norm_nonneg _) this).trans hθ
      have hwb : ‖wU Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i l‖ ≤ M / 4 := by
        refine hw.trans ?_
        have := mul_le_mul_of_nonneg_right hκ1 M0
        nlinarith
      have e : z l = ((i : ℝ) / (s.S : ℝ)) • s.θ Lg l
          + wU Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i l := rfl
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    have z1 := zb (p, 0) (by simp [linksOf])
    have z2 := zb (p + e0, 1) (by simp [linksOf])
    have z3 := zb (p + e1, 0) (by simp [linksOf])
    have z4 := zb (p, 1) (by simp [linksOf])
    set Y := ‖z (p, 0)‖ + ‖z (p + e0, 1)‖ + ‖z (p + e1, 0)‖ + ‖z (p, 1)‖ with hY
    have Y0 : 0 ≤ Y := by positivity
    have Y5 : Y ≤ 5 * M := by linarith
    have h3 := h3d s.U z p (lt_of_le_of_lt (hd.trans hM1) (by norm_num))
      (hFn.trans (by linarith)) (z1.trans (by linarith)) (z2.trans (by linarith))
      (z3.trans (by linarith)) (z4.trans (by linarith))
    have hx : xF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i
        = fun l => s.U l * Lg.expo (z l) := rfl
    have hΦ : PhiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i p
        = Lg.Log (holS s.U p) + curlU Lg s.U z p := by
      have e : PhiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i
          = s.F Lg + curlU Lg s.U z := by
        rw [hz]; unfold PhiF zF wU; rw [map_add, map_smul, add_assoc]
      rw [e]; rfl
    have hdx : Lg.dist1 (holS (fun l => s.U l * Lg.expo (z l)) p) ≤ 6 * M := by
      have h := dist_holS hC s.U (fun l => z l) p
      linarith
    have hdx4 : Lg.dist1 (holS (fun l => s.U l * Lg.expo (z l)) p) < 1 / 4 :=
      lt_of_le_of_lt (hdx.trans (by linarith : 6 * M ≤ 1 / 50)) (by norm_num)
    rw [hx]
    set g := holS (fun l => s.U l * Lg.expo (z l)) p with hg
    set A := Lg.Log g with hA
    set Φ := PhiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i p with hΦd
    have An : ‖A‖ ≤ 24 * M := (hLogd g hdx4).trans (by linarith)
    have diff : ‖A - Φ‖ ≤ 30 * C3 * M ^ 2 := by
      rw [hΦ, ← sub_sub]
      refine h3.trans ?_
      have h1 : ‖Lg.Log (holS s.U p)‖ * Y ≤ M * (5 * M) := mul_le_mul hFn Y5 Y0 M0
      have h2 : Y ^ 2 ≤ (5 * M) ^ 2 := pow_le_pow_left₀ Y0 Y5 2
      have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) C30
      refine this.trans (le_of_eq (by ring))
    have Φn : ‖Φ‖ ≤ 25 * M := by
      have h := norm_sub_norm_le Φ A
      rw [norm_sub_rev] at h
      have : 30 * C3 * M ^ 2 ≤ M := by
        have := mul_le_mul_of_nonneg_right (show 30 * C3 * M ≤ 1 by nlinarith) M0
        nlinarith
      linarith
    have hq := hf g hdx4 (An.trans (by linarith))
    have hsq : |‖A‖ ^ 2 - ‖Φ‖ ^ 2| ≤ (30 * C3 * M ^ 2) * (49 * M) := by
      have e : ‖A‖ ^ 2 - ‖Φ‖ ^ 2 = (‖A‖ - ‖Φ‖) * (‖A‖ + ‖Φ‖) := by ring
      rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg A) (norm_nonneg Φ))]
      exact mul_le_mul ((abs_norm_sub_norm_le A Φ).trans diff) (by linarith)
        (add_nonneg (norm_nonneg A) (norm_nonneg Φ)) (by positivity)
    have h4 : ‖A‖ ^ 4 ≤ 2000 * M ^ 3 := by
      have h := pow_le_pow_left₀ (norm_nonneg A) An 4
      have h' : (24 * M) ^ 4 ≤ 2000 * M ^ 3 := by
        have : 331776 * M ≤ 2000 := by linarith
        have := mul_le_mul_of_nonneg_right this (pow_nonneg M0 3)
        nlinarith [this]
      exact h.trans h'
    have hρ2 : 1 / Lg.ρ ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos Lg.ρ_pos 2)]; exact one_le_pow₀ hρ1
    have e : D.f g - 1 / Lg.ρ ^ 2 * ‖Φ‖ ^ 2
        = (D.f g - ‖A‖ ^ 2 / Lg.ρ ^ 2) + 1 / Lg.ρ ^ 2 * (‖A‖ ^ 2 - ‖Φ‖ ^ 2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Lg.ρ ^ 2)]
    have h5 : 1 / Lg.ρ ^ 2 * |‖A‖ ^ 2 - ‖Φ‖ ^ 2| ≤ (30 * C3 * M ^ 2) * (49 * M) :=
      (mul_le_of_le_one_left (abs_nonneg _) hρ2).trans hsq
    have c0 : 0 ≤ M ^ 3 := pow_nonneg M0 3
    have h6 : (30 * C3 * M ^ 2) * (49 * M) ≤ 1500 * C3 * M ^ 3 := by
      have h7 : (30 * C3 * M ^ 2) * (49 * M) = 1470 * (C3 * M ^ 3) := by ring
      have := mul_nonneg C30 c0
      rw [h7]; linarith
    nlinarith [hq, h4, h5, h6]
  have hsum : |1 / (s.S : ℝ) * Sp s.S fun i =>
      D.f (holS (xF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i) p)
        - 1 / Lg.ρ ^ 2 * ‖PhiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i p‖ ^ 2|
      ≤ (1500 * C3 + 2000) * M ^ 3 := by
    set B := (1500 * C3 + 2000) * M ^ 3 with hB
    have B0 : 0 ≤ B := by positivity
    have hw : ∑ i ∈ range (s.S + 1), QuadBound.wt s.S i = (s.S : ℝ) := by
      have h := sp_const s.S S0 1
      unfold Sp at h
      simpa using h
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (s.S : ℝ))]
    unfold Sp
    have h : ∀ i ∈ range (s.S + 1), |QuadBound.wt s.S i *
        (D.f (holS (xF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i) p)
          - 1 / Lg.ρ ^ 2 * ‖PhiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i p‖ ^ 2)|
        ≤ QuadBound.wt s.S i * B := by
      intro i hi
      have w0 : 0 ≤ QuadBound.wt s.S i := by unfold QuadBound.wt; split_ifs <;> norm_num
      rw [abs_mul, abs_of_nonneg w0]
      exact mul_le_mul_of_nonneg_left (one i hi) w0
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h))
      (by positivity)).trans (le_of_eq ?_)
    rw [← sum_mul, hw]; field_simp
  unfold rP
  rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hτ.le)]
  refine (mul_le_mul (div_le_div_of_nonneg_right hc hτ.le) hsum (abs_nonneg _)
    (by positivity)).trans (le_of_eq ?_)
  have e : M ^ 3 = p0a ^ 3 * Real.sqrt s.τ * s.τ := by
    rw [hM, mul_pow, pow_succ (Real.sqrt s.τ) 2, Real.sq_sqrt hτ.le]; ring
  rw [e]
  field_simp

end
end UVLean.Eb
