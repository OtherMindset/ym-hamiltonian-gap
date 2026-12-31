/- Reply 29, `Num_sat`, part 10: the field `hHB`.  No `sorry`. -/
import LongTable.S12t12

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

theorem fld_hHB {N R r W ϱ dm : ℕ} {ρ EC κ Mm pp Cs sq g Fm Wh Bh bb sB εh K p : ℝ} (K0 : ℕ)
    (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g) (hFm : Fm = pp * sq * g) (hr5 : 5 ≤ r)
    (hW3 : 3 ≤ Wh) (hWN : Wh * 20 + 20 ≤ (N : ℝ)) (hNb : (N : ℝ) ≤ bb)
    (hE : Real.exp (-((r : ℝ) - 3) / Wh) * bb ^ (K0 + 1000) ≤ 1) (hCu : CupR κ ≤ (N : ℝ) ^ 2)
    (hsB : sB = 4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g)))
    (hεh : εh = (16 * EC + 2 * EC * (Real.pi * ρ / 2)) * g * (4 * ((r : ℝ) + 8) * (Cs * (pp * sq))) ^ 2)
    (hK : K = (N : ℝ) ^ 60) (hp : 4 * Real.sqrt (Hmain dm κ Wh Bh) ≤ p) :
    HptBound N R r κ ρ Mm g Fm Wh Bh εh K sB (CzR ρ κ N) (CupR κ) dm ≤ (p / 4) ^ 2 := by
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) h.hN
  have hb1 : (2:ℝ) ^ 256 ≤ bb := le_trans h.hN hNb
  have hg := h.g0.ne'
  have hCu0 : 0 ≤ CupR κ := by have := h.kap0; unfold CupR; positivity
  have e : g⁻¹ * Fm = pp * sq := by subst hFm; field_simp
  obtain ⟨hex, hexb⟩ := exp_facts hr5 hW3
  -- the `HptQ` term
  have hQ : 32 * (81 * ((N : ℝ) + 1) ^ 3) * HptQ N R r κ ρ Mm g Fm Wh (CzR ρ κ N) (CupR κ) ≤ 1 := by
    have key := dz_HptQ (N := (N:ℝ)) (rho := ρ) (EC := EC) (kap := κ) (Mm := Mm) (pp := pp) (Cs := Cs) (RR := (R:ℝ))
      (rr := (r:ℝ)) (WW := (W:ℝ)) (vr := (ϱ:ℝ)) (sq := sq) (g := g) (bb := bb) (EE := Real.exp (-((r : ℝ) - 3) / Wh))
      K0 (CupR κ) hCu0 hCu (Real.exp (2 * 2 / Wh)) (Real.exp (-2 * (((r - 2 : ℕ) : ℝ) - 1) / Wh))
      (Real.exp_pos _).le (hex.trans (by linarith [show (8:ℝ) ≤ 2 ^ 256 by norm_num, h.hN])) (Real.exp_pos _).le
      (le_of_eq hexb) h hW3 hWN hNb (Real.exp_pos _).le hE
    have hk1 : 1 / bb ^ (K0 + 100) ≤ 1 := by
      rw [div_le_one (by have : (0:ℝ) < bb := by linarith [show (0:ℝ) < 2 ^ 256 by positivity]
                         positivity)]
      exact one_le_pow₀ (by linarith [show (1:ℝ) ≤ 2 ^ 256 by norm_num])
    refine le_trans (le_of_eq ?_) (key.trans hk1)
    unfold HptQ CzR; rw [e, Cube7.card_Bx]; push_cast; ring
  -- the `K^16` term
  have hSE : 0 ≤ sB + εh := by
    have := h.Cs0; have := h.pp0; have := h.sq0; have := h.g0; have := h.rr0; have := h.EC0; have := h.rho0
    rw [hsB, hεh]; positivity
  have hC1 : 16 * EC + 2 * EC * (Real.pi * ρ / 2) ≤ (N : ℝ) ^ 4 := by
    have := lz_C2 h; have := h.EC0; have := h.rho0
    have : 0 ≤ 2 * EC * (Real.pi * ρ / 2) := by positivity
    linarith
  have hC10 : 0 ≤ 16 * EC + 2 * EC * (Real.pi * ρ / 2) := by have := h.EC0; have := h.rho0; positivity
  have hεle : εh ≤ (N : ℝ) ^ 14 * g := by
    have := lz_eh (16 * EC + 2 * EC * (Real.pi * ρ / 2)) hC10 hC1 h
    rw [hεh]; exact this
  have hsle : sB ≤ (N : ℝ) ^ 5 * g := by rw [hsB]; exact lz_sBle h
  have hSEle : sB + εh ≤ (N : ℝ) ^ 15 * g := by
    have h1 : (N : ℝ) ^ 5 * g ≤ (N : ℝ) ^ 14 * g := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 (by norm_num)) h.g0.le
    have h2 : 2 * ((N : ℝ) ^ 14 * g) ≤ (N : ℝ) ^ 15 * g := by
      have e : (N : ℝ) ^ 15 * g - 2 * ((N : ℝ) ^ 14 * g) = ((N : ℝ) ^ 14 * g) * ((N : ℝ) - 2) := by ring
      have : 0 ≤ ((N : ℝ) ^ 14 * g) * ((N : ℝ) - 2) :=
        mul_nonneg (by have := h.g0; positivity) (by linarith [show (2:ℝ) ≤ 2 ^ 256 by norm_num, h.hN])
      linarith
    linarith
  have hK16 : 4 * 10 ^ 10 * K ^ 16 * (sB + εh) ^ 2 ≤ 1 := by
    rw [hK]; exact lz_hK16 (sB + εh) hSE hSEle h
  -- the main part
  have hH0 : 0 ≤ Hmain dm κ Wh Bh := by
    have := h.kap0
    unfold Hmain
    have hW0 : 0 ≤ Wh := by linarith
    positivity
  have hpH : Hmain dm κ Wh Bh ≤ (p / 4) ^ 2 := by
    have h1 : Real.sqrt (Hmain dm κ Wh Bh) ≤ p / 4 := by linarith
    have h2 := Real.sq_sqrt hH0
    nlinarith [Real.sqrt_nonneg (Hmain dm κ Wh Bh)]
  refine le_trans ?_ hpH
  unfold HptBound Hmain
  have hW0 : 0 ≤ Wh := by linarith
  have hmain0 : 0 ≤ (dm : ℝ) * (810000 * (2 * κ) ^ 4 * Wh ^ 3 * Bh ^ 2) := by
    have := h.kap0; positivity
  nlinarith [hQ, hK16, hmain0]

end NumSat
end UVLean
