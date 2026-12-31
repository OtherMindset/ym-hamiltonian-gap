/- Reply 29, `Num_sat`, part 16 (layer B, 2): from the bound `Y` to the size hypotheses of `num_of_atoms`.  No `sorry`. -/
import LongTable.S12t18

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk UVLean.Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

theorem YN {Y N : ℝ} (hY : 200 ≤ Y) (hN : Y ^ 500 ≤ N) :
    40 * Y ≤ N ∧ Y ^ 3 ≤ N ∧ 120 * Y ^ 2 ≤ N ∧ Y ^ 4 ≤ N := by
  have hY1 : (1:ℝ) ≤ Y := by linarith
  have h2 : Y ^ 2 ≤ N := (pow_le_pow_right₀ hY1 (by norm_num)).trans hN
  have h3 : Y ^ 3 ≤ N := (pow_le_pow_right₀ hY1 (by norm_num)).trans hN
  have h4 : Y ^ 4 ≤ N := (pow_le_pow_right₀ hY1 (by norm_num)).trans hN
  refine ⟨?_, h3, ?_, h4⟩
  · nlinarith
  · have : 120 * Y ^ 2 ≤ Y ^ 3 := by nlinarith [sq_nonneg Y]
    linarith

theorem sq_atom {N : ℝ} (hN : (2:ℝ) ^ 256 ≤ N) : Real.sqrt N * 20 + 20 ≤ N := by
  have hN0 : 0 ≤ N := by linarith [show (0:ℝ) < 2 ^ 256 by positivity]
  have hs := Real.sq_sqrt hN0
  have hs0 := Real.sqrt_nonneg N
  have h128 : (2:ℝ) ^ 128 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) hN0]; calc ((2:ℝ) ^ 128) ^ 2 = 2 ^ 256 := by norm_num
      _ ≤ N := hN
  have : (100:ℝ) ≤ Real.sqrt N := le_trans (by norm_num) h128
  nlinarith

theorem atoms_of_Y {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g Y : ℝ} (hY : 200 ≤ Y) (hYN : Y ^ 500 ≤ (N : ℝ))
    (hNr : (2:ℝ) ^ 256 ≤ N) (hsq : sq = Real.sqrt N)
    (hρ : 1 ≤ ρ) (hρY : ρ ≤ Y) (hEC : 1 ≤ EC) (hECY : EC ≤ Y) (hκ : 1 ≤ κ) (hκY : κ ≤ Y)
    (hM0 : 0 ≤ Mm) (hMY : Mm ≤ Y) (hpp0 : 0 ≤ pp) (hppY : pp ≤ Y) (hCs0 : 0 ≤ Cs) (hCsY : Cs ≤ Y)
    (hR1 : 1 ≤ R) (hRY : (R : ℝ) ≤ Y) (hr5 : 5 ≤ r) (hrY : (r : ℝ) ≤ Y) (hW1 : 1 ≤ W) (hWY : (W : ℝ) ≤ Y)
    (hϱY : (ϱ : ℝ) ≤ Y) (hg : 0 < g) (hgN : g * (N : ℝ) ^ 2000 ≤ 1) :
    AtC N R r W ϱ ρ EC κ Mm pp Cs sq g := by
  obtain ⟨h40, -, -, -⟩ := YN hY hYN
  have hRr : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have hrr : (5:ℝ) ≤ r := by exact_mod_cast hr5
  have hWw : (1:ℝ) ≤ W := by exact_mod_cast hW1
  refine ⟨hNr, by linarith, by linarith, by linarith, hM0, hpp0, hCs0, by linarith, by linarith, by linarith,
    Nat.cast_nonneg _, ?_, hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgN⟩
  · rw [hsq]; exact Real.sqrt_pos.mpr (by linarith [show (0:ℝ) < 2 ^ 256 by positivity])
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [hsq]; exact sq_atom hNr

end NumSat
end UVLean
