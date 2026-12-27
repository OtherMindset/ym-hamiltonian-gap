/- Section 7, job C (part 11): the estimate `|E_q| ≤ K(R) ν s³`.  No `sorry`. -/
import LongTable.S7c10

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- the box `[-R, R]³` -/
def Bx (R : ℕ) : Finset ZP := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(R : ℤ)) R)

theorem mem_Bx (R : ℕ) (d : ZP) : d ∈ Bx R ↔ ∀ k, -(R : ℤ) ≤ d k ∧ d k ≤ R := by
  unfold Bx
  simp [Fintype.mem_piFinset]

theorem card_Bx (R : ℕ) : (Bx R).card = (2 * R + 1) ^ 3 := by
  unfold Bx
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- `E_q` as a finite sum over the box -/
theorem EP_box (τ σ : Fin 3 → ZP → ℝ) (R : ℕ) (P : ZP → Fin 3 → Fin 3 → ZP → ℝ) (q : ZP)
    (hτ : ∀ i d, τ i d ≠ 0 → d ∈ Bx R) (hσ : ∀ j d, σ j d ≠ 0 → d ∈ Bx R) :
    EP τ σ P q =
      (∑ i, ∑ d ∈ Bx R, τ i d * ∑ j, (P (q - d) i j (d + eZ j) - P (q - d) i j d))
      - ∑ j, ∑ d ∈ Bx R, σ j d * ∑ i, (P (q + eZ i) i j (d - eZ i) - P q i j d) := by
  unfold EP
  congr 1
  · have h : ∀ i j, ∑ᶠ d, τ i d * (P (q - d) i j (d + eZ j) - P (q - d) i j d) =
        ∑ d ∈ Bx R, τ i d * (P (q - d) i j (d + eZ j) - P (q - d) i j d) := by
      intro i j
      apply finsum_eq_sum_of_support_subset
      intro d hd
      have : τ i d * (P (q - d) i j (d + eZ j) - P (q - d) i j d) ≠ 0 := hd
      exact hτ i d (left_ne_zero_of_mul this)
    simp only [h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
  · have h : ∀ i j, ∑ᶠ d, σ j d * (P (q + eZ i) i j (d - eZ i) - P q i j d) =
        ∑ d ∈ Bx R, σ j d * (P (q + eZ i) i j (d - eZ i) - P q i j d) := by
      intro i j
      apply finsum_eq_sum_of_support_subset
      intro d hd
      have : σ j d * (P (q + eZ i) i j (d - eZ i) - P q i j d) ≠ 0 := hd
      exact hσ j d (left_ne_zero_of_mul this)
    simp only [h]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]

/-- the constant of the estimate -/
def Kc (C : ℝ) (R : ℕ) (W : ℕ) : ℝ := 6 * ((2 * R + 1 : ℕ) : ℝ) ^ 3 * C * (1 + 72 * ((R : ℝ) + 1) * W)

theorem Kc_nonneg (C : ℝ) (hC : 0 ≤ C) (R W : ℕ) : 0 ≤ Kc C R W := by
  unfold Kc; positivity

/-- **the estimate, gauge-fixed form** -/
theorem E_bound_fixed (Lg : LieData G) (E : LieEst Lg) (R W : ℕ) (s ν B : ℝ) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 100) (hB : 0 ≤ B) (hν : 0 ≤ ν) (L : ZC G)
    (hsmall : ∀ p μ, InCube (W : ℤ) p μ → Lg.dist1 (L p μ) ≤ B)
    (hplaq : ∀ z I, PlaqIn (W : ℤ) z I → Lg.dist1 (holZ L z I) ≤ s ∧ ‖Fhol Lg (holZ L z I)‖ ≤ s)
    (τ σ : Fin 3 → ZP → ℝ) (hτ : ∀ i d, τ i d ≠ 0 → d ∈ Bx R) (hσ : ∀ j d, σ j d ≠ 0 → d ∈ Bx R)
    (hτν : ∀ i d, |τ i d| ≤ ν) (hσν : ∀ j d, |σ j d| ≤ ν)
    (q : ZP) (hq : Marg R (W : ℤ) q) :
    |EZ Lg τ σ L q| ≤ 6 * ((2 * R + 1 : ℕ) : ℝ) ^ 3 * ν *
      (s * (E.C * s ^ 2 + 3 * (2 * E.C * (6 * ((R : ℝ) + 1) * B) * s))) := by
  have hC : 0 ≤ E.C := le_trans zero_le_one E.C_ge
  set K : ℝ := s * (E.C * s ^ 2 + 3 * (2 * E.C * (6 * ((R : ℝ) + 1) * B) * s)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; have : 0 ≤ 6 * ((R : ℝ) + 1) * B := by positivity
                         positivity
  unfold EZ
  rw [EP_box τ σ R _ q hτ hσ]
  have hN : ((Bx R).card : ℝ) = ((2 * R + 1 : ℕ) : ℝ) ^ 3 := by
    rw [card_Bx]; push_cast; ring
  have t1 : |∑ i, ∑ d ∈ Bx R, τ i d * ∑ j, (PZ Lg L (q - d) i j (d + eZ j) - PZ Lg L (q - d) i j d)|
      ≤ 3 * (((Bx R).card : ℝ) * (ν * K)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        |∑ d ∈ Bx R, τ i d * ∑ j, (PZ Lg L (q - d) i j (d + eZ j) - PZ Lg L (q - d) i j d)|
          ≤ ((Bx R).card : ℝ) * (ν * K) := by
      intro i _
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hh : ∀ d ∈ Bx R, |τ i d * ∑ j, (PZ Lg L (q - d) i j (d + eZ j) - PZ Lg L (q - d) i j d)| ≤ ν * K := by
        intro d hd
        rw [abs_mul]
        exact mul_le_mul (hτν i d) (X_bound Lg E R (W : ℤ) s B hs0 hs hB L hsmall hplaq q d hq
        ((mem_Bx R d).1 hd) i) (abs_nonneg _) hν
      refine le_trans (Finset.sum_le_sum hh) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans (Finset.sum_le_sum this) ?_
    simp
  have t2 : |∑ j, ∑ d ∈ Bx R, σ j d * ∑ i, (PZ Lg L (q + eZ i) i j (d - eZ i) - PZ Lg L q i j d)|
      ≤ 3 * (((Bx R).card : ℝ) * (ν * K)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        |∑ d ∈ Bx R, σ j d * ∑ i, (PZ Lg L (q + eZ i) i j (d - eZ i) - PZ Lg L q i j d)|
          ≤ ((Bx R).card : ℝ) * (ν * K) := by
      intro j _
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hh : ∀ d ∈ Bx R, |σ j d * ∑ i, (PZ Lg L (q + eZ i) i j (d - eZ i) - PZ Lg L q i j d)| ≤ ν * K := by
        intro d hd
        rw [abs_mul]
        exact mul_le_mul (hσν j d) (Y_bound Lg E R (W : ℤ) s B hs0 hs hB L hsmall hplaq q d hq
        ((mem_Bx R d).1 hd) j) (abs_nonneg _) hν
      refine le_trans (Finset.sum_le_sum hh) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans (Finset.sum_le_sum this) ?_
    simp
  refine le_trans (abs_sub _ _) ?_
  rw [hN] at t1 t2
  nlinarith [t1, t2]

/-- **the estimate** (any configuration whose plaquettes in the cube are small):
`|E_q| ≤ K(R, W) · ν · s³` with `K(R,W) = 6 (2R+1)³ C (1 + 72 (R+1) W)`. -/
theorem E_bound (Lg : LieData G) (E : LieEst Lg) (R W : ℕ) (s ν : ℝ) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 100) (hν : 0 ≤ ν) (L : ZC G)
    (hplaq : ∀ z I, PlaqIn (W : ℤ) z I → Lg.dist1 (holZ L z I) ≤ s ∧ ‖Fhol Lg (holZ L z I)‖ ≤ s)
    (τ σ : Fin 3 → ZP → ℝ) (hτ : ∀ i d, τ i d ≠ 0 → d ∈ Bx R) (hσ : ∀ j d, σ j d ≠ 0 → d ∈ Bx R)
    (hτν : ∀ i d, |τ i d| ≤ ν) (hσν : ∀ j d, |σ j d| ≤ ν)
    (q : ZP) (hq : Marg R (W : ℤ) q) :
    |EZ Lg τ σ L q| ≤ Kc E.C R W * ν * s ^ 3 := by
  have hC : 0 ≤ E.C := le_trans zero_le_one E.C_ge
  have hsm := comb_gauge Lg E W s hs0 L (fun z I h => (hplaq z I h).1)
  have hpl' : ∀ z I, PlaqIn (W : ℤ) z I →
      Lg.dist1 (holZ (gactZ (Hc L) L) z I) ≤ s ∧ ‖Fhol Lg (holZ (gactZ (Hc L) L) z I)‖ ≤ s := by
    intro z I h
    rw [holZ_gact, Lg.dist1_conj, Fhol_conj, LinearIsometryEquiv.norm_map]
    exact hplaq z I h
  have := E_bound_fixed Lg E R W s ν (2 * W * s) hs0 hs (by positivity) hν (gactZ (Hc L) L) hsm hpl'
    τ σ hτ hσ hτν hσν q hq
  rw [EZ_gact] at this
  refine le_trans this (le_of_eq ?_)
  unfold Kc
  ring

end Cube7
end Lat3
end UVLean
