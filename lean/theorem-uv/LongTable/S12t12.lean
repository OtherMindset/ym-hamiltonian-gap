/- Reply 29, `Num_sat`, part 9: the fields `hbigW` and `hHB`.  No `sorry`. -/
import LongTable.S12t11

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

/-- the explicit lower bound for `(p/4)^2` -/
noncomputable def Hmain (dm : ℕ) (κ Wh Bh : ℝ) : ℝ := 4 * dm * 810000 * (2 * κ) ^ 4 * Wh ^ 3 * Bh ^ 2 + 8 * 10 ^ 10 + 2

theorem fld_hbigW {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g Wh Bh bb : ℝ} (K0 : ℕ)
    (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g) (hsq : sq = Real.sqrt N) (hBh : Bh = pp + 1)
    (hW3 : 3 ≤ Wh) (hWN : Wh * 20 + 20 ≤ (N : ℝ)) (hNb : (N : ℝ) ≤ bb)
    (hE : Real.exp (-((r : ℝ) - 3) / Wh) * bb ^ (K0 + 1000) ≤ 1) :
    (2 * (r : ℝ) + 7) ^ 3 * (3 * ((N : ℝ) + 1) ^ 3) *
      (4 * (8 * Real.pi * ρ * (N : ℝ) ^ 2) * (4 * Bh + Real.sqrt N * Bh) + Real.sqrt N * Bh) ^ 2 *
        Real.exp (-(2 * ((r : ℝ) - 1) / Wh)) ≤ Wh ^ 3 * Bh ^ 2 := by
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) h.hN
  have hN0 : (0:ℝ) < N := by linarith
  have hb1 : (2:ℝ) ^ 256 ≤ bb := le_trans h.hN hNb
  have hbb : 0 < bb := by linarith [show (0:ℝ) < 2 ^ 256 by positivity]
  have hW0 : 0 < Wh := by linarith
  have hsqN : Real.sqrt N ≤ N := sqrt_aux (le_refl _) hN1
  have hsq0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hBh1 : 1 ≤ Bh := by have := h.pp0; linarith
  have hBhN : Bh ≤ N := by have := h.ppN; linarith
  have hρN : ρ ≤ N := by have := h.rhoN; linarith
  have hπ : 8 * Real.pi ≤ 26 := by have := Real.pi_lt_d2; linarith
  have hQ0 : 0 ≤ 4 * (8 * Real.pi * ρ * (N : ℝ) ^ 2) * (4 * Bh + Real.sqrt N * Bh) + Real.sqrt N * Bh := by
    have := h.rho0; positivity
  have hQ2 : 4 * (8 * Real.pi * ρ * (N : ℝ) ^ 2) * (4 * Bh + Real.sqrt N * Bh) + Real.sqrt N * Bh ≤ (N : ℝ) ^ 10 := by
    have h1 : 8 * Real.pi * ρ * (N : ℝ) ^ 2 ≤ 26 * (N:ℝ) * (N:ℝ) ^ 2 := by
      have := h.rho0
      calc 8 * Real.pi * ρ * (N : ℝ) ^ 2 = (8 * Real.pi) * ρ * (N : ℝ) ^ 2 := by ring
        _ ≤ 26 * (N:ℝ) * (N:ℝ) ^ 2 := by gcongr
    have h2 : 4 * Bh + Real.sqrt N * Bh ≤ 5 * (N:ℝ) ^ 2 := by
      have : Real.sqrt N * Bh ≤ (N:ℝ) * (N:ℝ) := mul_le_mul hsqN hBhN (by linarith) hN0.le
      nlinarith
    have h3 : 4 * (8 * Real.pi * ρ * (N : ℝ) ^ 2) * (4 * Bh + Real.sqrt N * Bh) ≤ 4 * (26 * (N:ℝ) * (N:ℝ) ^ 2) * (5 * (N:ℝ) ^ 2) := by
      apply mul_le_mul (by linarith) h2 (by positivity) (by positivity)
    have h4 : Real.sqrt N * Bh ≤ (N:ℝ) * (N:ℝ) := mul_le_mul hsqN hBhN (by linarith) hN0.le
    have h5 : (N : ℝ) ^ 6 ≤ (N:ℝ) ^ 10 := pow_le_pow_right₀ hN1 (by norm_num)
    have h6 : (521 : ℝ) ≤ (N:ℝ) := le_trans (by norm_num) h.hN
    have h7 : 4 * (26 * (N:ℝ) * (N:ℝ) ^ 2) * (5 * (N:ℝ) ^ 2) + (N:ℝ) * (N:ℝ) ≤ (N:ℝ) ^ 6 := by
      have e1 : 4 * (26 * (N:ℝ) * (N:ℝ) ^ 2) * (5 * (N:ℝ) ^ 2) = 520 * (N:ℝ) ^ 5 := by ring
      have e2 : (N:ℝ) * (N:ℝ) ≤ (N:ℝ) ^ 5 := by
        calc (N:ℝ) * (N:ℝ) = (N:ℝ) ^ 2 := by ring
          _ ≤ (N:ℝ) ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
      have e3 : (N:ℝ) ^ 6 = (N:ℝ) * (N:ℝ) ^ 5 := by ring
      have e4 : (521:ℝ) * (N:ℝ) ^ 5 ≤ (N:ℝ) * (N:ℝ) ^ 5 := mul_le_mul_of_nonneg_right h6 (by positivity)
      rw [e1, e3]; linarith
    linarith
  have hexp : Real.exp (-(2 * ((r : ℝ) - 1) / Wh)) ≤ Real.exp (-((r : ℝ) - 3) / Wh) := by
    apply Real.exp_le_exp.mpr
    have hr := h.rr0
    have : (-((r : ℝ) - 3)) / Wh = -((r - 3) / Wh) := by ring
    rw [this]
    have : (r - 3 : ℝ) / Wh ≤ 2 * ((r : ℝ) - 1) / Wh := by
      apply div_le_div_of_nonneg_right _ hW0.le; linarith
    linarith
  have key := dz_bigW (N := (N:ℝ)) (rho := ρ) (EC := EC) (kap := κ) (Mm := Mm) (pp := pp) (Cs := Cs) (RR := (R:ℝ))
    (rr := (r:ℝ)) (WW := (W:ℝ)) (vr := (ϱ:ℝ)) (sq := sq) (g := g) (bb := bb) (EE := Real.exp (-((r : ℝ) - 3) / Wh))
    K0 _ (Real.exp (-(2 * ((r : ℝ) - 1) / Wh))) hQ0 hQ2 (Real.exp_pos _).le hexp h hW3 hWN hNb (Real.exp_pos _).le hE
  have hpow : (1:ℝ) ≤ bb ^ (K0 + 100) := one_le_pow₀ (by linarith [show (1:ℝ) ≤ 2 ^ 256 by norm_num])
  have hk1 : 1 / bb ^ (K0 + 100) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hpow
  have hrhs : (1:ℝ) ≤ Wh ^ 3 * Bh ^ 2 := by
    have h1 : (1:ℝ) ≤ Wh ^ 3 := one_le_pow₀ (by linarith)
    have h2 : (1:ℝ) ≤ Bh ^ 2 := one_le_pow₀ hBh1
    nlinarith
  exact key.trans (hk1.trans hrhs)

end NumSat
end UVLean
