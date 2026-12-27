/- Section 7, job F (part 24): bounds for the construction in (b).  No `sorry`. -/
import LongTable.S7f23

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem K2a_bd {R : ℕ} {B : ℝ} {r : ZP → ℝ} (hr : Sp R r) (hb : Bd B r) (ε : ℤ) :
    Bd ((2 * R + 1) * ((2 * R + 1) * B)) (K2a ε r) :=
  iv_bd (Ei_sp hr 0) (Ei_bd hr hb 0) 2 ε

theorem K2b_bd {R : ℕ} {B : ℝ} {r : ZP → ℝ} (hr : Sp R r) (hb : Bd B r) (ε : ℤ) :
    Bd ((2 * R + 1) * (B + (2 * R + 1) * B)) (K2b ε r) :=
  iv_bd (sp_sub hr (Ei_sp hr 0)) (bd_sub hb (Ei_bd hr hb 0)) 0 ε

theorem n0B_bd {R : ℕ} {H : Fin 3 → Fin 3 → ZP → ℝ} (hH : ∀ i j, Sp R (H i j))
    (hf : AlgFacts R H) {N : ℝ} (hN : 0 ≤ N) (hb : ∀ i j, Bd N (H i j)) (i l : Fin 3) :
    Bd (100 * (2 * ((R + 2 : ℕ) : ℝ) + 1) ^ 9 * N) (n0B H i l) := by
  set R' : ℕ := R + 2 with hR'
  set w : ℝ := 2 * (R' : ℝ) + 1 with hw
  have hw1 : 1 ≤ w := by rw [hw]; have : (0:ℝ) ≤ R' := Nat.cast_nonneg _; linarith
  have P : ∀ a b : ℕ, a ≤ b → w ^ a * N ≤ w ^ b * N := fun a b h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw1 h) hN
  have P2 := P 2 3 (by norm_num)
  have P3 := P 3 4 (by norm_num)
  have P4 := P 4 5 (by norm_num)
  have P5 := P 5 6 (by norm_num)
  have P6 := P 6 7 (by norm_num)
  have P7 := P 7 8 (by norm_num)
  have P8 := P 8 9 (by norm_num)
  have P1 := P 1 2 (by norm_num)
  have P0 := P 0 1 (by norm_num)
  have hH' : ∀ i j, Sp R' (H i j) := fun i j => sp_mono (by omega) (hH i j)
  -- entries of the three-vectors `sigma`
  have hK2a : ∀ r : ZP → ℝ, ∀ B : ℝ, Sp R' r → Bd B r → ∀ ε,
      Bd (w * (w * B)) (K2a ε r) := fun r B hr hb ε => K2a_bd hr hb ε
  have hK2b : ∀ r : ZP → ℝ, ∀ B : ℝ, Sp R' r → Bd B r → ∀ ε,
      Bd (w * (B + w * B)) (K2b ε r) := fun r B hr hb ε => K2b_bd hr hb ε
  have hσ : ∀ i l, Bd (2 * w ^ 2 * N) (sigR H i l) := by
    intro i l
    have a1 := hK2a (H i 1) N (hH' i 1) (hb i 1) (-1)
    have b1 := hK2b (H i 2) N (hH' i 2) (hb i 2) (-1)
    have b2 := hK2b (H i 1) N (hH' i 1) (hb i 1) (-1)
    fin_cases l
    · refine bd_mono ?_ a1; nlinarith [P0, P1]
    · refine bd_mono ?_ b1; nlinarith [P0, P1]
    · refine bd_mono ?_ (bd_neg b2); nlinarith [P0, P1]
  have hMm : ∀ i l, Bd (2 * w ^ 2 * N) (MmB H i l) := fun i l => bd_neg (hσ i l)
  have hXB : ∀ l, Bd (12 * w ^ 2 * N) (XB H l) := by
    intro l
    have h := bd_add (bd_add (bd_dl (eZ 0) (hMm 0 l)) (bd_dl (eZ 1) (hMm 1 l)))
      (bd_dl (eZ 2) (hMm 2 l))
    exact bd_mono (by nlinarith [P0, P1]) h
  have hXsp : ∀ l, Sp R' (XB H l) := fun l => sp_mono (by omega) (hf.xb l)
  have hvsp : Sp R' (varr H) := sp_mono (by omega) hf.vr
  have hvr : Bd (12 * w ^ 3 * N) (varr H) := by
    have h : Bd (w * (12 * w ^ 2 * N)) (varr H) := iv_bd (hXsp 0) (hXB 0) 0 (-1)
    exact bd_mono (by nlinarith [P0, P1]) h
  have hE0 : Bd (12 * w ^ 4 * N) (Ei 0 (varr H)) := by
    have h := Ei_bd hvsp hvr 0
    exact bd_mono (by nlinarith [P0, P1]) h
  have hE1 : Bd (12 * w ^ 5 * N) (Ei 1 (Ei 0 (varr H))) := by
    have h := Ei_bd (Ei_sp hvsp 0) hE0 1
    exact bd_mono (by nlinarith [P0, P1]) h
  have hE2 : Bd (12 * w ^ 6 * N) (Ei 2 (Ei 1 (Ei 0 (varr H)))) := by
    have h := Ei_bd (Ei_sp (Ei_sp hvsp 0) 1) hE1 2
    exact bd_mono (by nlinarith [P0, P1]) h
  have ht : ∀ i, Bd (24 * w ^ 7 * N) (tvec H i) := by
    intro i
    fin_cases i
    · have h : Bd (w * (12 * w ^ 3 * N + 12 * w ^ 4 * N)) (iv 0 1 (varr H - Ei 0 (varr H))) :=
        iv_bd (sp_sub hvsp (Ei_sp hvsp 0)) (bd_sub hvr hE0) 0 1
      exact bd_mono (by nlinarith [P0, P1, P2, P3, P4, P5, P6]) h
    · have h : Bd (w * (12 * w ^ 4 * N + 12 * w ^ 5 * N))
          (iv 1 1 (Ei 0 (varr H) - Ei 1 (Ei 0 (varr H)))) :=
        iv_bd (sp_sub (Ei_sp hvsp 0) (Ei_sp (Ei_sp hvsp 0) 1)) (bd_sub hE0 hE1) 1 1
      exact bd_mono (by nlinarith [P0, P1, P2, P3, P4, P5, P6]) h
    · have h : Bd (w * (12 * w ^ 5 * N + 12 * w ^ 6 * N))
          (iv 2 1 (Ei 1 (Ei 0 (varr H)) - Ei 2 (Ei 1 (Ei 0 (varr H))))) :=
        iv_bd (sp_sub (Ei_sp (Ei_sp hvsp 0) 1) (Ei_sp (Ei_sp (Ei_sp hvsp 0) 1) 2))
          (bd_sub hE1 hE2) 2 1
      exact bd_mono (by nlinarith [P0, P1, P2, P3, P4, P5, P6]) h
  have hM2 : ∀ i l, Bd (50 * w ^ 7 * N) (M2B H i l) := by
    intro i l
    have h := bd_sub (hMm i l) (bd_dl (-eZ l) (ht i))
    exact bd_mono (by nlinarith [P0, P1, P2, P3, P4, P5, P6]) h
  have hs' : ∀ l j, Bd (100 * w ^ 9 * N) (sprime H l j) := by
    intro l j
    have m1 := hf.m2 1 l
    have m2 := hf.m2 2 l
    have a1 := hK2a (M2B H 1 l) _ m1 (hM2 1 l) 1
    have b1 := hK2b (M2B H 2 l) _ m2 (hM2 2 l) 1
    have b2 := hK2b (M2B H 1 l) _ m1 (hM2 1 l) 1
    fin_cases j
    · exact bd_mono (by nlinarith [P0, P1, P2, P3, P4, P5, P6, P7, P8]) a1
    · exact bd_mono (by nlinarith [P0, P1, P2, P3, P4, P5, P6, P7, P8]) b1
    · exact bd_mono (by nlinarith [P0, P1, P2, P3, P4, P5, P6, P7, P8]) (bd_neg b2)
  exact bd_neg (hs' l i)

end SymF
end Lat3
end UVLean
