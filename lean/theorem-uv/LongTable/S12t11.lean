/- Reply 29, `Num_sat`, part 8: the fields `hη`, `hη'` and the tail `η`-term of `hebar`.  No `sorry`. -/
import LongTable.S12t10
import LongTable.S12t9

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

/-- `Y = A4 N^24 (g+η₀) ≤ bb^4` -/
theorem Y_le {N R r W ϱ A4 : ℕ} {ρ EC κ Mm pp Cs sq g η₀ bb : ℝ} (h' : AtC N R r W ϱ ρ EC κ Mm pp Cs sq (g + η₀))
    (hA4 : (A4 : ℝ) ≤ (N : ℝ) * bb ^ 4) (hbb : 0 < bb) :
    (A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) ≤ bb ^ 4 := by
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) h'.hN
  have hN0 : (0:ℝ) < N := by linarith
  have h1 := fin_g h'.hN h'.g0 h'.gN (j := 24) (i := 1) le_rfl (by norm_num)
  rw [pow_one] at h1
  have h2 : (N : ℝ) ^ 24 * (g + η₀) ≤ 1 / N := h1
  have h3 : (A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) ≤ ((N : ℝ) * bb ^ 4) * (1 / N) :=
    mul_le_mul hA4 h2 (by have := h'.g0; positivity) (by positivity)
  calc _ ≤ _ := h3
    _ = bb ^ 4 := by field_simp

theorem fld_eta {N R r W ϱ A4 : ℕ} {ρ EC κ Mm pp Cs sq g η₀ bb T c : ℝ} (h' : AtC N R r W ϱ ρ EC κ Mm pp Cs sq (g + η₀))
    (hA4 : (A4 : ℝ) ≤ (N : ℝ) * bb ^ 4) (hNb : (N : ℝ) ≤ bb) (hT : T = bb ^ 6) (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (n : ℕ) (hn : (16 * n + 100 : ℝ) ≤ bb) :
    (Real.sqrt 2) ^ A4 * Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + c) + 1 - T / 8) ≤ 1 / bb ^ n := by
  have hb1 : (2:ℝ) ^ 256 ≤ bb := le_trans h'.hN hNb
  have hb100 : (100:ℝ) ≤ bb := le_trans (by norm_num) hb1
  have hbb : 0 < bb := by linarith
  subst hT
  have hY := Y_le h' hA4 hbb
  have hY0 : 0 ≤ (A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) := by have := h'.g0; positivity
  have hA5 : (A4 : ℝ) ≤ bb ^ 5 := by
    calc (A4 : ℝ) ≤ (N : ℝ) * bb ^ 4 := hA4
      _ ≤ bb * bb ^ 4 := mul_le_mul_of_nonneg_right hNb (by positivity)
      _ = bb ^ 5 := by ring
  exact (eta_bound hb100 hA5 hY hc2 hc0 hY0).trans (exp_tail n hn)

theorem fld_hη {N R r W ϱ A4 : ℕ} {ρ EC κ Mm pp Cs sq g η₀ bb T : ℝ} (h' : AtC N R r W ϱ ρ EC κ Mm pp Cs sq (g + η₀))
    (hA4 : (A4 : ℝ) ≤ (N : ℝ) * bb ^ 4) (hNb : (N : ℝ) ≤ bb) (hT : T = bb ^ 6) :
    (Real.sqrt 2) ^ A4 * Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀))) + 1 - T / 8) ≤ 1 / 2 := by
  have hb1 : (2:ℝ) ^ 256 ≤ bb := le_trans h'.hN hNb
  have := fld_eta h' hA4 hNb hT (c := 0) le_rfl (by norm_num) 1 (by push_cast; linarith [show (116:ℝ) ≤ 2 ^ 256 by norm_num])
  rw [add_zero] at this
  refine this.trans ?_
  rw [pow_one, div_le_div_iff₀ (by linarith [show (0:ℝ) < 2 ^ 256 by positivity]) (by norm_num)]
  linarith [show (2:ℝ) ≤ 2 ^ 256 by norm_num]

theorem fld_hη' {N R r W ϱ A4 : ℕ} {ρ EC κ Mm pp Cs sq g η₀ bb T : ℝ} (h' : AtC N R r W ϱ ρ EC κ Mm pp Cs sq (g + η₀))
    (hA4 : (A4 : ℝ) ≤ (N : ℝ) * bb ^ 4) (hNb : (N : ℝ) ≤ bb) (hT : T = bb ^ 6) :
    (Real.sqrt 2) ^ A4 * Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + Real.log 2) + 1 - T / 8) ≤ 1 / 2 := by
  have hb1 : (2:ℝ) ^ 256 ≤ bb := le_trans h'.hN hNb
  have hl : Real.log 2 ≤ 2 := by
    have := Real.log_two_lt_d9; linarith
  have := fld_eta h' hA4 hNb hT (c := Real.log 2) (Real.log_nonneg (by norm_num)) hl 1
    (by push_cast; linarith [show (116:ℝ) ≤ 2 ^ 256 by norm_num])
  refine this.trans ?_
  rw [pow_one, div_le_div_iff₀ (by linarith [show (0:ℝ) < 2 ^ 256 by positivity]) (by norm_num)]
  linarith [show (2:ℝ) ≤ 2 ^ 256 by norm_num]

end NumSat
end UVLean
