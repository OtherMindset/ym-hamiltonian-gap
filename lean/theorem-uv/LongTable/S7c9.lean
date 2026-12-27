/- Section 7, job C (part 9): the pointwise estimates for the two kinds of terms in `E_q`.
   No `sorry`. -/
import LongTable.S7c8

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

theorem Ad_mul_apply (Lg : LieData G) (g h : G) (v : Lg.𝔤) :
    Lg.Ad (g * h) v = Lg.Ad g (Lg.Ad h v) := by
  rw [map_mul]; rfl

theorem Ad_one_apply (Lg : LieData G) (v : Lg.𝔤) : Lg.Ad 1 v = v := by
  rw [map_one]; rfl

theorem adsum_bound (Lg : LieData G) (E : LieEst Lg) (g U : Fin 3 → G) (w w' : Fin 3 → Lg.𝔤)
    (s Γ : ℝ) (hΓ : 0 ≤ Γ) (hs : 0 ≤ s)
    (hw : ∀ j, ‖w j‖ ≤ s) (hg : ∀ j, Lg.dist1 (g j) ≤ Γ) (hU : ∀ j, Lg.dist1 (U j) ≤ Γ) :
    ‖∑ j, (Lg.Ad (g j) (w j) - w' j)‖ ≤ ‖∑ j, (Lg.Ad (U j) (w j) - w' j)‖ + 3 * (2 * E.C * Γ * s) := by
  have hC : 0 ≤ E.C := le_trans zero_le_one E.C_ge
  have e : ∑ j, (Lg.Ad (g j) (w j) - w' j) =
      ∑ j, (Lg.Ad (U j) (w j) - w' j) + ∑ j, (Lg.Ad (g j) (w j) - Lg.Ad (U j) (w j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    abel
  rw [e]
  refine le_trans (norm_add_le _ _) (add_le_add le_rfl ?_)
  refine le_trans (norm_sum_le _ _) ?_
  have each : ∀ j ∈ (Finset.univ : Finset (Fin 3)), ‖Lg.Ad (g j) (w j) - Lg.Ad (U j) (w j)‖ ≤ 2 * E.C * Γ * s := by
    intro j _
    have h1 : Lg.Ad (g j) (w j) - Lg.Ad (U j) (w j) =
        Lg.Ad (U j) (Lg.Ad ((U j)⁻¹ * g j) (w j) - w j) := by
      rw [map_sub]
      have : Lg.Ad (g j) (w j) = Lg.Ad (U j) (Lg.Ad ((U j)⁻¹ * g j) (w j)) := by
        rw [← Ad_mul_apply, mul_inv_cancel_left]
      rw [← this]
    rw [h1, LinearIsometryEquiv.norm_map]
    have h2 := E.ad_sub ((U j)⁻¹ * g j) (w j)
    have h3 : Lg.dist1 ((U j)⁻¹ * g j) ≤ 2 * Γ := by
      refine le_trans (E.dist_mul _ _) ?_
      rw [Lg.dist1_inv]; linarith [hU j, hg j]
    have h4 : 0 ≤ ‖w j‖ := norm_nonneg _
    have h5 := hw j
    calc _ ≤ E.C * Lg.dist1 ((U j)⁻¹ * g j) * ‖w j‖ := h2
      _ ≤ E.C * (2 * Γ) * s := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h3 hC) h5 h4 (by positivity)
      _ = 2 * E.C * Γ * s := by ring
  refine le_trans (Finset.sum_le_sum each) ?_
  simp

theorem inner_Ad (Lg : LieData G) (g : G) (a v : Lg.𝔤) :
    inner ℝ a (Lg.Ad g v) = inner ℝ (Lg.Ad g⁻¹ a) v := by
  have := LinearIsometryEquiv.inner_map_map (Lg.Ad g⁻¹) a (Lg.Ad g v)
  rw [← this]
  congr 1
  rw [← Ad_mul_apply, inv_mul_cancel, Ad_one_apply]

theorem sg_abs (i : Fin 3) : |sg i| = 1 := by
  fin_cases i <;> simp [sg]

theorem phiZ_norm (Lg : LieData G) (L : ZC G) (z : ZP) (i : Fin 3) :
    ‖phiZ Lg L z i‖ = ‖Fhol Lg (holZ L z (Fin.rev i))‖ := by
  unfold phiZ
  rw [norm_smul, Real.norm_eq_abs, sg_abs, one_mul]

theorem bianchi_vec (Lg : LieData G) (E : LieEst Lg) (L : ZC G) (q : ZP) (s : ℝ)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 100)
    (h0 : Lg.dist1 (holZ L q 0) ≤ s) (h1 : Lg.dist1 (holZ L (q + eZ 1) 1) ≤ s)
    (h2 : Lg.dist1 (holZ L q 2) ≤ s) (h3 : Lg.dist1 (holZ L (q + eZ 2) 0) ≤ s)
    (h4 : Lg.dist1 (holZ L q 1) ≤ s) (h5 : Lg.dist1 (holZ L (q + eZ 0) 2) ≤ s) :
    ‖∑ j, (Lg.Ad (L q j) (phiZ Lg L (q + eZ j) j) - phiZ Lg L q j)‖ ≤ E.C * s ^ 2 := by
  have := bianchiZ_norm Lg E L q s hs0 hs h0 h1 h2 h3 h4 h5
  have r0 : Fin.rev (0 : Fin 3) = 2 := by decide
  have r1 : Fin.rev (1 : Fin 3) = 1 := by decide
  have r2 : Fin.rev (2 : Fin 3) = 0 := by decide
  rw [Fin.sum_univ_three]
  unfold phiZ
  simp only [r0, r1, r2, map_smul]
  have s0 : sg 0 = 1 := by simp [sg]
  have s1 : sg 1 = -1 := by simp [sg]
  have s2 : sg 2 = 1 := by simp [sg]
  rw [s0, s1, s2]
  simp only [one_smul, neg_smul]
  rw [← norm_neg]
  convert this using 2
  abel

end Cube7
end Lat3
end UVLean
