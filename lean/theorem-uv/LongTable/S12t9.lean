/- Reply 29, `Num_sat`, part 6: the decay fields in the names of `Kgrad`, `BnOf`, `delta0C`.  No `sorry`. -/
import LongTable.S12t8

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

/-- the three exponential facts used by the decay fields -/
theorem exp_facts {r : ℕ} {W' : ℝ} (hr : 5 ≤ r) (hW : 3 ≤ W') :
    Real.exp (2 * 2 / W') ≤ 8 ∧ Real.exp (-2 * (((r - 2 : ℕ) : ℝ) - 1) / W') = (Real.exp (-((r : ℝ) - 3) / W')) ^ 2 := by
  have hW0 : 0 < W' := by linarith
  constructor
  · have h1 : 2 * 2 / W' ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hW0 (by norm_num)]; linarith
    calc Real.exp (2 * 2 / W') ≤ Real.exp (4 / 3) := Real.exp_le_exp.mpr h1
      _ ≤ 8 := by
        have := Real.exp_one_lt_d9
        have h2 : Real.exp (4 / 3) ≤ Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; norm_num
        nlinarith [Real.exp_pos 1]
  · have hc : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc, ← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem fld_hδq {N R r W ϱ A4 : ℕ} {ρ EC κ Mm pp Cs sq g Fm W' bb : ℝ} (K0 : ℕ)
    (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g) (hFm : Fm = pp * sq * g) (hr5 : 5 ≤ r)
    (hW3 : 3 ≤ W') (hWN : W' * 20 + 20 ≤ (N : ℝ)) (hNb : (N : ℝ) ≤ bb)
    (hE : Real.exp (-((r : ℝ) - 3) / W') * bb ^ (K0 + 1000) ≤ 1) (hCu : CupR κ ≤ (N : ℝ) ^ 2)
    (hA4 : (A4 : ℝ) ≤ (N : ℝ) * bb ^ 4) :
    Real.sqrt (((Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) Mm g Fm)) ^ 2 * (A4 : ℝ)) * CzR ρ κ N *
      (1 + delta0C N r κ W' ρ)) / 2 + delta0C N r κ W' ρ / 2 ≤ 1 / bb ^ (K0 + 101) := by
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) h.hN
  have hb1 : (2:ℝ) ^ 256 ≤ bb := le_trans h.hN hNb
  have hb0 : 0 < bb := by linarith [show (0:ℝ) < 2 ^ 256 by positivity]
  have hCu0 : 0 ≤ CupR κ := by have := h.kap0; unfold CupR; positivity
  have hg := h.g0.ne'
  have hd0 := fld_delta0 K0 h hCu hW3 hWN hNb hE
  have hdn : 0 ≤ delta0C N r κ W' ρ := by
    have := h.kap0; have := h.rho0
    have hW0 : 0 < W' := by linarith
    unfold delta0C; positivity
  have hpow : (8:ℝ) ≤ bb ^ (K0 + 101) := by
    have : (2:ℝ) ^ 256 ≤ bb ^ (K0 + 101) := by
      calc (2:ℝ) ^ 256 ≤ bb := hb1
        _ = bb ^ 1 := (pow_one _).symm
        _ ≤ bb ^ (K0 + 101) := pow_le_pow_right₀ (by linarith [show (1:ℝ) ≤ 2 ^ 256 by norm_num]) (by omega)
    have h8 : (8:ℝ) ≤ 2 ^ 256 := by norm_num
    linarith
  have hpos : 0 < bb ^ (K0 + 101) := by positivity
  have hd1 : delta0C N r κ W' ρ ≤ 1 / 8 := hd0.trans (by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith)
  -- the Kgrad part
  have e : g⁻¹ * Fm = pp * sq := by subst hFm; field_simp
  have hBn : BnOf N R r (CzR ρ κ N) Mm g Fm = (36 * (8 * Real.pi * ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3)) *
      (Mm * (3 * (2 * (R : ℝ) + 1) ^ 3 * (((N : ℝ) ^ 3 * (2 * ((r : ℝ) + 2) + 1) ^ 3) * 3 * (pp * sq)) *
        (((N : ℝ) ^ 3 * (2 * ((r : ℝ) + 2) + 1) ^ 3) * 3 * (pp * sq)))) := by
    unfold BnOf CzR; rw [e, Cube7.card_Bx]; push_cast; ring
  obtain ⟨hex, hexb⟩ := exp_facts hr5 hW3
  have hS0 : 0 ≤ 3 * (2 * ((R : ℝ) + 2) + 1) ^ 3 *
        (4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * ρ * (N : ℝ) ^ 2) ^ 4) *
        (Real.exp (2 * 2 / W') * Real.exp (-2 * (((r - 2 : ℕ) : ℝ) - 1) / W')) *
        (CupR κ ^ 2 * (4 * BnOf N R r (CzR ρ κ N) Mm g Fm))) := by
    have := h.kap0; have := h.rho0; have := h.RR0; have := h.pp0; have := h.sq0; have := h.EC0
    have hMm := h.Mm0
    rw [hBn]; positivity
  have hK2 : (Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) Mm g Fm)) ^ 2 =
      CupR κ ^ 2 * (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3 *
        (4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * ρ * (N : ℝ) ^ 2) ^ 4) *
        (Real.exp (2 * 2 / W') * Real.exp (-2 * (((r - 2 : ℕ) : ℝ) - 1) / W')) *
        (CupR κ ^ 2 * (4 * BnOf N R r (CzR ρ κ N) Mm g Fm)))) := by
    unfold Kgrad; rw [mul_pow, Real.sq_sqrt hS0]
  have hX := dz_X (N := (N:ℝ)) (rho := ρ) (EC := EC) (kap := κ) (Mm := Mm) (pp := pp) (Cs := Cs) (RR := (R:ℝ))
    (rr := (r:ℝ)) (WW := (W:ℝ)) (vr := (ϱ:ℝ)) (sq := sq) (g := g) (bb := bb) (EE := Real.exp (-((r : ℝ) - 3) / W'))
    K0 (CupR κ) hCu0 hCu (Real.exp (2 * 2 / W')) (Real.exp (-2 * (((r - 2 : ℕ) : ℝ) - 1) / W')) (A4 : ℝ)
    (Real.exp_pos _).le (hex.trans (by linarith [show (8:ℝ) ≤ 2 ^ 256 by norm_num, h.hN]) ) (Real.exp_pos _).le
    (le_of_eq hexb) (Nat.cast_nonneg _) hA4 h hW3 hWN hNb (Real.exp_pos _).le hE
  have hXe : (Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) Mm g Fm)) ^ 2 * (A4 : ℝ) * CzR ρ κ N * 2 ≤
      1 / bb ^ (2 * K0 + 202) := by
    rw [hK2, hBn]; unfold CzR; refine le_trans (le_of_eq ?_) hX; ring
  have hCz0 : 0 ≤ CzR ρ κ N := by have := h.kap0; have := h.rho0; unfold CzR; positivity
  have hKA : 0 ≤ (Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) Mm g Fm)) ^ 2 * (A4 : ℝ) * CzR ρ κ N := by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hCz0
  set q : ℝ := 1 / bb ^ (K0 + 101) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ^ 2 = 1 / bb ^ (2 * K0 + 202) := by
    rw [hq, div_pow, one_pow, ← pow_mul]; congr 2; ring
  have hsq : Real.sqrt (((Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) Mm g Fm)) ^ 2 * (A4 : ℝ)) *
      CzR ρ κ N * (1 + delta0C N r κ W' ρ)) ≤ q := by
    rw [Real.sqrt_le_iff]
    refine ⟨hq0, ?_⟩
    rw [hq2]
    refine le_trans ?_ hXe
    have h2 : 1 + delta0C N r κ W' ρ ≤ 2 := by linarith
    exact mul_le_mul_of_nonneg_left h2 hKA
  linarith

theorem fld_hδ {N R r W ϱ A4 : ℕ} {ρ EC κ Mm pp Cs sq g Fm W' bb : ℝ} (K0 : ℕ)
    (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g) (hFm : Fm = pp * sq * g) (hr5 : 5 ≤ r)
    (hW3 : 3 ≤ W') (hWN : W' * 20 + 20 ≤ (N : ℝ)) (hNb : (N : ℝ) ≤ bb)
    (hE : Real.exp (-((r : ℝ) - 3) / W') * bb ^ (K0 + 1000) ≤ 1) (hCu : CupR κ ≤ (N : ℝ) ^ 2)
    (hA4 : (A4 : ℝ) ≤ (N : ℝ) * bb ^ 4) :
    Real.sqrt (((Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) Mm g Fm)) ^ 2 * (A4 : ℝ)) * CzR ρ κ N *
      (1 + delta0C N r κ W' ρ)) / 2 + delta0C N r κ W' ρ / 2 ≤ 1 / 8 := by
  have hq := fld_hδq (A4 := A4) K0 h hFm hr5 hW3 hWN hNb hE hCu hA4
  have hb1 : (2:ℝ) ^ 256 ≤ bb := le_trans h.hN hNb
  have hpos : 0 < bb ^ (K0 + 101) := by
    have : (0:ℝ) < bb := by linarith [show (0:ℝ) < 2 ^ 256 by positivity]
    positivity
  have hpow : (8:ℝ) ≤ bb ^ (K0 + 101) := by
    calc (8:ℝ) ≤ 2 ^ 256 := by norm_num
      _ ≤ bb := hb1
      _ = bb ^ 1 := (pow_one _).symm
      _ ≤ bb ^ (K0 + 101) := pow_le_pow_right₀ (by linarith [show (1:ℝ) ≤ 2 ^ 256 by norm_num]) (by omega)
  refine hq.trans ?_
  rw [div_le_div_iff₀ hpos (by norm_num)]; linarith

end NumSat
end UVLean
