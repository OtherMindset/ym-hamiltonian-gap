/- Section 7, job A2: the Bianchi identity.  No `sorry`. -/
import LongTable.S7a4

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G]

/-- A2, exact: the product of six plaquette holonomies, each transported to `q`, is `1`
(directions `1,2,3` are `0,1,2`). -/
theorem bianchi {n : Tor} (U : Conf n G) (q : Site n) :
    hol U q 0 * (U (q, 1) * hol U (shift 1 q) 1 * (U (q, 1))⁻¹) * hol U q 2 *
      (U (q, 2) * hol U (shift 2 q) 0 * (U (q, 2))⁻¹)⁻¹ * (hol U q 1)⁻¹ *
      (U (q, 0) * hol U (shift 0 q) 2 * (U (q, 0))⁻¹)⁻¹ = 1 := by
  have s01 : ∀ z : Site n, shift 0 (shift 1 z) = shift 1 (shift 0 z) := fun z => shift_comm 0 1 z
  have s02 : ∀ z : Site n, shift 0 (shift 2 z) = shift 2 (shift 0 z) := fun z => shift_comm 0 2 z
  have s12 : ∀ z : Site n, shift 1 (shift 2 z) = shift 2 (shift 1 z) := fun z => shift_comm 1 2 z
  simp only [hol, planeDirs, s01, s02, s12]
  group


variable [TopologicalSpace G] [MeasurableSpace G]

theorem Fch_eq {n : Tor} (Lg : LieData G) (U : Conf n G) (z : Site n) (I : Fin 3)
    (h : Lg.dist1 (hol U z I) < 1 / 4) : Fch Lg U z I = Lg.Log (hol U z I) := by
  unfold Fch Fhol; rw [if_pos h]

/-- A2: `‖B_q‖ ≤ C_G s²` for the six covariantly transported plaquette charts. -/
theorem bianchi_norm {n : Tor} (Lg : LieData G) (E : LieEst Lg) (U : Conf n G) (q : Site n) (s : ℝ)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 100)
    (h0 : Lg.dist1 (hol U q 0) ≤ s) (h1 : Lg.dist1 (hol U (shift 1 q) 1) ≤ s)
    (h2 : Lg.dist1 (hol U q 2) ≤ s) (h3 : Lg.dist1 (hol U (shift 2 q) 0) ≤ s)
    (h4 : Lg.dist1 (hol U q 1) ≤ s) (h5 : Lg.dist1 (hol U (shift 0 q) 2) ≤ s) :
    ‖Fch Lg U q 0 + Lg.Ad (U (q, 1)) (Fch Lg U (shift 1 q) 1) + Fch Lg U q 2
        - Lg.Ad (U (q, 2)) (Fch Lg U (shift 2 q) 0) - Fch Lg U q 1
        - Lg.Ad (U (q, 0)) (Fch Lg U (shift 0 q) 2)‖ ≤ E.C * s ^ 2 := by
  have hq : s < 1 / 4 := by linarith
  have c0 := Fch_eq Lg U q 0 (by linarith)
  have c1 := Fch_eq Lg U (shift 1 q) 1 (by linarith)
  have c2 := Fch_eq Lg U q 2 (by linarith)
  have c3 := Fch_eq Lg U (shift 2 q) 0 (by linarith)
  have c4 := Fch_eq Lg U q 1 (by linarith)
  have c5 := Fch_eq Lg U (shift 0 q) 2 (by linarith)
  have hb := bianchi U q
  have key := E.log_sum6 (hol U q 0) (U (q, 1) * hol U (shift 1 q) 1 * (U (q, 1))⁻¹) (hol U q 2)
    (U (q, 2) * hol U (shift 2 q) 0 * (U (q, 2))⁻¹)⁻¹ (hol U q 1)⁻¹
    (U (q, 0) * hol U (shift 0 q) 2 * (U (q, 0))⁻¹)⁻¹ s hs0 hs h0
    (by rw [Lg.dist1_conj]; exact h1) h2 (by rw [Lg.dist1_inv, Lg.dist1_conj]; exact h3)
    (by rw [Lg.dist1_inv]; exact h4) (by rw [Lg.dist1_inv, Lg.dist1_conj]; exact h5) hb
  have l1 : Lg.Log (U (q, 1) * hol U (shift 1 q) 1 * (U (q, 1))⁻¹) = Lg.Ad (U (q, 1)) (Lg.Log (hol U (shift 1 q) 1)) :=
    Lg.Log_conj _ _ (by linarith)
  have l3 : Lg.Log (U (q, 2) * hol U (shift 2 q) 0 * (U (q, 2))⁻¹)⁻¹ =
      - Lg.Ad (U (q, 2)) (Lg.Log (hol U (shift 2 q) 0)) := by
    rw [Lg.Log_inv _ (by rw [Lg.dist1_conj]; linarith), Lg.Log_conj _ _ (by linarith)]
  have l4 : Lg.Log (hol U q 1)⁻¹ = - Lg.Log (hol U q 1) := Lg.Log_inv _ (by linarith)
  have l5 : Lg.Log (U (q, 0) * hol U (shift 0 q) 2 * (U (q, 0))⁻¹)⁻¹ =
      - Lg.Ad (U (q, 0)) (Lg.Log (hol U (shift 0 q) 2)) := by
    rw [Lg.Log_inv _ (by rw [Lg.dist1_conj]; linarith), Lg.Log_conj _ _ (by linarith)]
  rw [l1, l3, l4, l5] at key
  rw [c0, c1, c2, c3, c4, c5]
  convert key using 2
  abel

end Lat3
end UVLean
