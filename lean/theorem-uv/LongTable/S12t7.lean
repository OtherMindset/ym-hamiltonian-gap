/- Reply 29, `Num_sat`, part 4: one lemma per field of `Num`, stated with the names `delta0C`, `Kgrad`, `BnOf`, `HptQ`, `HptBound`
   as they stand.  Parameters are variables with size bounds as hypotheses.  No `sorry`. -/
import LongTable.S12t6

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

theorem fld_delta0 {N r : ℕ} {ρ EC κ Mm pp Cs RR WW vr sq g W' bb : ℝ} (K0 : ℕ)
    (h : At (N : ℝ) ρ EC κ Mm pp Cs RR (r : ℝ) WW vr sq g) (hCu : CupR κ ≤ (N : ℝ) ^ 2)
    (hWh : 3 ≤ W') (hWhN : W' * 20 + 20 ≤ (N : ℝ)) (hNb : (N : ℝ) ≤ bb)
    (hE : Real.exp (-((r : ℝ) - 3) / W') * bb ^ (K0 + 1000) ≤ 1) :
    delta0C N r κ W' ρ ≤ 1 / bb ^ (K0 + 101) := by
  have hCu0 : 0 ≤ CupR κ := by
    have := h.kap0; unfold CupR; positivity
  have h25 := lz_CzCu (CupR κ) hCu0 hCu h
  have hS3 : 1 + (36 * (8 * Real.pi * ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3)) * CupR κ ≤ (N : ℝ) ^ 26 := by
    have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) h.hN
    have : (N : ℝ) ^ 25 + 1 ≤ (N : ℝ) ^ 26 := by
      have : (1:ℝ) ≤ (N:ℝ) ^ 25 := one_le_pow₀ hN1
      nlinarith [pow_succ (N:ℝ) 25]
    linarith
  have hS30 : 0 ≤ 1 + (36 * (8 * Real.pi * ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3)) * CupR κ := by
    have := h.kap0; have := h.hN
    have : (0:ℝ) < N := by linarith
    positivity
  exact dz_d0 K0 (CupR κ) hCu0 hCu _ hS30 hS3 h hWh hWhN hNb (Real.exp_pos _).le hE
end NumSat
end UVLean
