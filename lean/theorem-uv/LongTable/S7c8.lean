/- Section 7, job C (part 8): Bianchi on `ℤ³`, covariance of the chart, gauge invariance of `E`.
   No `sorry`. -/
import LongTable.S7c7
import LongTable.S7c5

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

theorem bianchiZ (L : ZC G) (q : ZP) :
    holZ L q 0 * (L q 1 * holZ L (q + eZ 1) 1 * (L q 1)⁻¹) * holZ L q 2 *
      (L q 2 * holZ L (q + eZ 2) 0 * (L q 2)⁻¹)⁻¹ * (holZ L q 1)⁻¹ *
      (L q 0 * holZ L (q + eZ 0) 2 * (L q 0)⁻¹)⁻¹ = 1 := by
  have s01 : q + eZ 1 + eZ 0 = q + eZ 0 + eZ 1 := add_right_comm _ _ _
  have s02 : q + eZ 2 + eZ 0 = q + eZ 0 + eZ 2 := add_right_comm _ _ _
  have s12 : q + eZ 2 + eZ 1 = q + eZ 1 + eZ 2 := add_right_comm _ _ _
  simp only [holZ, planeDirs, s01, s02, s12]
  group

theorem Fhol_eq (Lg : LieData G) {h : G} (hh : Lg.dist1 h < 1 / 4) : Fhol Lg h = Lg.Log h := by
  unfold Fhol; rw [if_pos hh]

theorem bianchiZ_norm (Lg : LieData G) (E : LieEst Lg) (L : ZC G) (q : ZP) (s : ℝ)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 100)
    (h0 : Lg.dist1 (holZ L q 0) ≤ s) (h1 : Lg.dist1 (holZ L (q + eZ 1) 1) ≤ s)
    (h2 : Lg.dist1 (holZ L q 2) ≤ s) (h3 : Lg.dist1 (holZ L (q + eZ 2) 0) ≤ s)
    (h4 : Lg.dist1 (holZ L q 1) ≤ s) (h5 : Lg.dist1 (holZ L (q + eZ 0) 2) ≤ s) :
    ‖Fhol Lg (holZ L q 0) + Lg.Ad (L q 1) (Fhol Lg (holZ L (q + eZ 1) 1)) + Fhol Lg (holZ L q 2)
        - Lg.Ad (L q 2) (Fhol Lg (holZ L (q + eZ 2) 0)) - Fhol Lg (holZ L q 1)
        - Lg.Ad (L q 0) (Fhol Lg (holZ L (q + eZ 0) 2))‖ ≤ E.C * s ^ 2 := by
  have hq : s < 1 / 4 := by linarith
  have c0 := Fhol_eq Lg (h := holZ L q 0) (by linarith)
  have c1 := Fhol_eq Lg (h := holZ L (q + eZ 1) 1) (by linarith)
  have c2 := Fhol_eq Lg (h := holZ L q 2) (by linarith)
  have c3 := Fhol_eq Lg (h := holZ L (q + eZ 2) 0) (by linarith)
  have c4 := Fhol_eq Lg (h := holZ L q 1) (by linarith)
  have c5 := Fhol_eq Lg (h := holZ L (q + eZ 0) 2) (by linarith)
  have hb := bianchiZ L q
  have key := E.log_sum6 (holZ L q 0) (L q 1 * holZ L (q + eZ 1) 1 * (L q 1)⁻¹) (holZ L q 2)
    (L q 2 * holZ L (q + eZ 2) 0 * (L q 2)⁻¹)⁻¹ (holZ L q 1)⁻¹
    (L q 0 * holZ L (q + eZ 0) 2 * (L q 0)⁻¹)⁻¹ s hs0 hs h0
    (by rw [Lg.dist1_conj]; exact h1) h2 (by rw [Lg.dist1_inv, Lg.dist1_conj]; exact h3)
    (by rw [Lg.dist1_inv]; exact h4) (by rw [Lg.dist1_inv, Lg.dist1_conj]; exact h5) hb
  have l1 : Lg.Log (L q 1 * holZ L (q + eZ 1) 1 * (L q 1)⁻¹) = Lg.Ad (L q 1) (Lg.Log (holZ L (q + eZ 1) 1)) :=
    Lg.Log_conj _ _ (by linarith)
  have l3 : Lg.Log (L q 2 * holZ L (q + eZ 2) 0 * (L q 2)⁻¹)⁻¹ =
      - Lg.Ad (L q 2) (Lg.Log (holZ L (q + eZ 2) 0)) := by
    rw [Lg.Log_inv _ (by rw [Lg.dist1_conj]; linarith), Lg.Log_conj _ _ (by linarith)]
  have l4 : Lg.Log (holZ L q 1)⁻¹ = - Lg.Log (holZ L q 1) := Lg.Log_inv _ (by linarith)
  have l5 : Lg.Log (L q 0 * holZ L (q + eZ 0) 2 * (L q 0)⁻¹)⁻¹ =
      - Lg.Ad (L q 0) (Lg.Log (holZ L (q + eZ 0) 2)) := by
    rw [Lg.Log_inv _ (by rw [Lg.dist1_conj]; linarith), Lg.Log_conj _ _ (by linarith)]
  rw [l1, l3, l4, l5] at key
  rw [c0, c1, c2, c3, c4, c5]
  convert key using 2
  abel

/-- covariance of the chart -/
theorem Fhol_conj (Lg : LieData G) (h g : G) : Fhol Lg (h * g * h⁻¹) = Lg.Ad h (Fhol Lg g) := by
  unfold Fhol
  by_cases hg : Lg.dist1 g < 1 / 4
  · have hc : Lg.dist1 (h * g * h⁻¹) < 1 / 4 := by rw [Lg.dist1_conj]; exact hg
    simp only [hg, hc, ↓reduceIte]
    exact Lg.Log_conj g h hg
  · have hc : ¬ Lg.dist1 (h * g * h⁻¹) < 1 / 4 := by rw [Lg.dist1_conj]; exact hg
    simp only [hg, hc, ↓reduceIte, map_zero]

/-- the vector `φ_i(z)` -/
theorem phiZ_gact (Lg : LieData G) (H : ZP → G) (L : ZC G) (z : ZP) (i : Fin 3) :
    phiZ Lg (gactZ H L) z i = Lg.Ad (H z) (phiZ Lg L z i) := by
  unfold phiZ
  rw [holZ_gact, Fhol_conj, map_smul]

theorem PZ_gact (Lg : LieData G) (H : ZP → G) (L : ZC G) (z : ZP) (i j : Fin 3) (d : ZP) :
    PZ Lg (gactZ H L) z i j d = PZ Lg L z i j d := by
  unfold PZ
  rw [phiZ_gact, phiZ_gact, TstZ_gact, map_mul, map_mul, map_inv]
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
  rw [LinearIsometryEquiv.inner_map_map]
  simp

/-- `E` is gauge invariant -/
theorem EZ_gact (Lg : LieData G) (τ σ : Fin 3 → ZP → ℝ) (H : ZP → G) (L : ZC G) (q : ZP) :
    EZ Lg τ σ (gactZ H L) q = EZ Lg τ σ L q := by
  unfold EZ
  simp only [PZ_gact]

end Cube7
end Lat3
end UVLean
