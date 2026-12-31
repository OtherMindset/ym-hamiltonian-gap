/- Reply 29, `Num_sat`, part 3: the fields of `Num` that use the decay `e^{-(r-3)/W}` of the cell estimates.  Every polylogarithmic
quantity and every constant is at most `N`; `N ≤ 1/a`; `E · a^{-(K0+1000)} ≤ 1`.  Generated; degrees are checked by `ring`.  No `sorry`. -/
import LongTable.S12t5

open scoped Classical

namespace UVLean
namespace NumSat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

theorem sqrt_aux {X Y : ℝ} (h : X ≤ Y) (hY : 1 ≤ Y) : Real.sqrt X ≤ Y := by
  calc Real.sqrt X ≤ Real.sqrt Y := Real.sqrt_le_sqrt h
    _ ≤ Y := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

theorem fin_E {N b EE : ℝ} {j i k Cr m : ℕ} (hN : (2:ℝ)^256 ≤ N) (hNb : N ≤ b) (hE0 : 0 ≤ EE) (hE : EE * b ^ Cr ≤ 1) (hk : 1 ≤ k)
    (hm : j + i + m ≤ Cr * k) : N ^ j * b ^ i * EE ^ k ≤ 1 / b ^ m := by
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) hN
  have hb1 : (1:ℝ) ≤ b := hN1.trans hNb
  have hb0 : 0 < b := by linarith
  rw [le_div_iff₀ (by positivity)]
  have h1 : N ^ j ≤ b ^ j := pow_le_pow_left₀ (by linarith) hNb j
  have h2 : (EE * b ^ Cr) ^ k ≤ 1 := pow_le_one₀ (by positivity) hE
  calc N ^ j * b ^ i * EE ^ k * b ^ m ≤ b ^ j * b ^ i * EE ^ k * b ^ m := by gcongr
    _ = b ^ (j + i + m) * EE ^ k := by ring
    _ ≤ b ^ (Cr * k) * EE ^ k := by gcongr
    _ = (EE * b ^ Cr) ^ k := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ 1 := h2

theorem dz_d0 {N rho EC kap Mm pp Cs RR rr WW vr sq g Wh bb EE : ℝ} (K0 : ℕ) (Cu : ℝ) (hCu0 : 0 ≤ Cu) (hCu : Cu ≤ N ^ 2) (S3 : ℝ) (hS30 : 0 ≤ S3) (hS3 : S3 ≤ N ^ 26) (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g)
    (hWh : 3 ≤ Wh) (hWhN : Wh * 20 + 20 ≤ N) (hNb : N ≤ bb) (hE0 : 0 ≤ EE) (hE : EE * bb ^ (K0 + 1000) ≤ 1) :
    ((2 * Real.sqrt (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * EE * Cu) * Real.sqrt (3 * (2 * ((rr + 2) * N) + 1) ^ 3) * Cu * Real.sqrt (2 * S3)) * (2 * (2 * rr + 4) + 1) ^ 3 * (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) ≤ 1 / bb ^ (K0 + 101) := by
  obtain ⟨hN, rho0, EC0, kap0, Mm0, pp0, Cs0, RR0, rr0, WW0, vr0, sq0, g0, rhoN', ECN', kapN', MmN', ppN', CsN', RRN', rrN', WWN', vrN', sqN', gN⟩ := h
  have rhoN : rho ≤ N := by linarith
  have ECN : EC ≤ N := by linarith
  have kapN : kap ≤ N := by linarith
  have MmN : Mm ≤ N := by linarith
  have ppN : pp ≤ N := by linarith
  have CsN : Cs ≤ N := by linarith
  have RRN : RR ≤ N := by linarith
  have rrN : rr ≤ N := by linarith
  have WWN : WW ≤ N := by linarith
  have vrN : vr ≤ N := by linarith
  have sqN : sq ≤ N := by linarith
  have WhN : Wh ≤ N := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) hN
  have h16 : (16384:ℝ) ≤ N := le_trans (by norm_num) hN
  have hb0 : 0 < bb := lt_of_lt_of_le hN0 hNb
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hl1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl2 : (2 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl36 : (36 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl8 : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hsm0 : ((2 * N + 1) : ℝ) ≤ N * N := by
    nlinarith [hN1, hN]
  have hsm1 : ((2 * ((rr + 2) * N) + 1) : ℝ) ≤ N * (N * N) := by
    nlinarith [hN1, hN, rrN, mul_nonneg rr0.le hN0.le]
  have hsq0 : Real.sqrt (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) ≤ N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4 := sqrt_aux (by gcongr <;> first | linarith [h16] | norm_num) (by rw [show N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4 = (8 : ℝ) * N ^ 51 by ring]; exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hN1))
  have hsq1 : Real.sqrt (3 * (2 * ((rr + 2) * N) + 1) ^ 3) ≤ N * (N * (N * N)) ^ 3 := sqrt_aux (by gcongr <;> first | linarith [h16] | norm_num) (by rw [show N * (N * (N * N)) ^ 3 = (1 : ℝ) * N ^ 10 by ring]; exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hN1))
  have hsq2 : Real.sqrt (2 * S3) ≤ N * (N ^ 26) := sqrt_aux (by gcongr <;> first | linarith [h16] | norm_num) (by rw [show N * (N ^ 26) = (1 : ℝ) * N ^ 27 by ring]; exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hN1))
  have hcmp3 : ((2 * (2 * rr + 4) + 1) : ℝ) ≤ N := by linarith
  have key : ((2 * Real.sqrt (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * EE * Cu) * Real.sqrt (3 * (2 * ((rr + 2) * N) + 1) ^ 3) * Cu * Real.sqrt (2 * S3)) * (2 * (2 * rr + 4) + 1) ^ 3 * (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) ≤ ((N * (N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4) * EE * (N ^ 2)) * (N * (N * (N * N)) ^ 3) * (N ^ 2) * (N * (N ^ 26))) * N ^ 3 * (N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) := by gcongr <;> first | linarith [h16] | norm_num
  have e : ((N * (N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4) * EE * (N ^ 2)) * (N * (N * (N * N)) ^ 3) * (N ^ 2) * (N * (N ^ 26))) * N ^ 3 * (N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) = (64 : ℝ) * (N ^ 115 * bb ^ 0 * EE ^ 1) := by ring
  have hcc : (64 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : ((2 * Real.sqrt (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * EE * Cu) * Real.sqrt (3 * (2 * ((rr + 2) * N) + 1) ^ 3) * Cu * Real.sqrt (2 * S3)) * (2 * (2 * rr + 4) + 1) ^ 3 * (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) ≤ N ^ 116 * bb ^ 0 * EE ^ 1 := by
    calc ((2 * Real.sqrt (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * EE * Cu) * Real.sqrt (3 * (2 * ((rr + 2) * N) + 1) ^ 3) * Cu * Real.sqrt (2 * S3)) * (2 * (2 * rr + 4) + 1) ^ 3 * (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) ≤ ((N * (N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4) * EE * (N ^ 2)) * (N * (N * (N * N)) ^ 3) * (N ^ 2) * (N * (N ^ 26))) * N ^ 3 * (N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) := key
      _ = (64 : ℝ) * (N ^ 115 * bb ^ 0 * EE ^ 1) := e
      _ ≤ N * (N ^ 115 * bb ^ 0 * EE ^ 1) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 116 * bb ^ 0 * EE ^ 1 := by ring
  exact key1.trans (fin_E (Cr := K0 + 1000) (m := K0 + 101) hN hNb hE0 hE (by norm_num) (by omega))

theorem dz_X {N rho EC kap Mm pp Cs RR rr WW vr sq g Wh bb EE : ℝ} (K0 : ℕ) (Cu : ℝ) (hCu0 : 0 ≤ Cu) (hCu : Cu ≤ N ^ 2) (EX EB AA : ℝ) (hEX0 : 0 ≤ EX) (hEX : EX ≤ N) (hEB0 : 0 ≤ EB) (hEB : EB ≤ EE ^ 2) (hAA0 : 0 ≤ AA) (hAA : AA ≤ N * bb ^ 4) (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g)
    (hWh : 3 ≤ Wh) (hWhN : Wh * 20 + 20 ≤ N) (hNb : N ≤ bb) (hE0 : 0 ≤ EE) (hE : EE * bb ^ (K0 + 1000) ≤ 1) :
    Cu ^ 2 * (3 * (2 * (RR + 2) + 1) ^ 3 * (4 * (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * (EX * EB) * (Cu ^ 2 * (4 * ((36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * (Mm * (3 * (2 * RR + 1) ^ 3 * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)) * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq))))))))) * AA * (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * 2 ≤ 1 / bb ^ (2 * K0 + 202) := by
  obtain ⟨hN, rho0, EC0, kap0, Mm0, pp0, Cs0, RR0, rr0, WW0, vr0, sq0, g0, rhoN', ECN', kapN', MmN', ppN', CsN', RRN', rrN', WWN', vrN', sqN', gN⟩ := h
  have rhoN : rho ≤ N := by linarith
  have ECN : EC ≤ N := by linarith
  have kapN : kap ≤ N := by linarith
  have MmN : Mm ≤ N := by linarith
  have ppN : pp ≤ N := by linarith
  have CsN : Cs ≤ N := by linarith
  have RRN : RR ≤ N := by linarith
  have rrN : rr ≤ N := by linarith
  have WWN : WW ≤ N := by linarith
  have vrN : vr ≤ N := by linarith
  have sqN : sq ≤ N := by linarith
  have WhN : Wh ≤ N := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) hN
  have h16 : (16384:ℝ) ≤ N := le_trans (by norm_num) hN
  have hb0 : 0 < bb := lt_of_lt_of_le hN0 hNb
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hl1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl16384 : (16384 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl2 : (2 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl3 : (3 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl36 : (36 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl8 : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hsm0 : ((2 * N + 1) : ℝ) ≤ N * N := by
    nlinarith [hN1, hN]
  have hcmp0 : ((2 * (RR + 2) + 1) : ℝ) ≤ N := by linarith
  have hcmp1 : ((2 * RR + 1) : ℝ) ≤ N := by linarith
  have hcmp2 : ((2 * (rr + 2) + 1) : ℝ) ≤ N := by linarith
  have hcmp3 : ((2 * (rr + 2) + 1) : ℝ) ≤ N := by linarith
  have key : Cu ^ 2 * (3 * (2 * (RR + 2) + 1) ^ 3 * (4 * (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * (EX * EB) * (Cu ^ 2 * (4 * ((36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * (Mm * (3 * (2 * RR + 1) ^ 3 * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)) * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq))))))))) * AA * (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * 2 ≤ (N ^ 2) ^ 2 * (N * N ^ 3 * (N * (N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4) * ((N) * (EE ^ 2)) * ((N ^ 2) ^ 2 * (N * ((N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * (N * (N * N ^ 3 * ((N ^ 3 * N ^ 3) * N * (N * N)) * ((N ^ 3 * N ^ 3) * N * (N * N))))))))) * (N * bb ^ 4) * (N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * N := by gcongr <;> first | linarith [h16] | norm_num
  have e : (N ^ 2) ^ 2 * (N * N ^ 3 * (N * (N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4) * ((N) * (EE ^ 2)) * ((N ^ 2) ^ 2 * (N * ((N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * (N * (N * N ^ 3 * ((N ^ 3 * N ^ 3) * N * (N * N)) * ((N ^ 3 * N ^ 3) * N * (N * N))))))))) * (N * bb ^ 4) * (N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * N = (512 : ℝ) * (N ^ 129 * bb ^ 4 * EE ^ 2) := by ring
  have hcc : (512 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : Cu ^ 2 * (3 * (2 * (RR + 2) + 1) ^ 3 * (4 * (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * (EX * EB) * (Cu ^ 2 * (4 * ((36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * (Mm * (3 * (2 * RR + 1) ^ 3 * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)) * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq))))))))) * AA * (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * 2 ≤ N ^ 130 * bb ^ 4 * EE ^ 2 := by
    calc Cu ^ 2 * (3 * (2 * (RR + 2) + 1) ^ 3 * (4 * (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * (EX * EB) * (Cu ^ 2 * (4 * ((36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * (Mm * (3 * (2 * RR + 1) ^ 3 * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)) * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq))))))))) * AA * (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * 2 ≤ (N ^ 2) ^ 2 * (N * N ^ 3 * (N * (N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4) * ((N) * (EE ^ 2)) * ((N ^ 2) ^ 2 * (N * ((N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * (N * (N * N ^ 3 * ((N ^ 3 * N ^ 3) * N * (N * N)) * ((N ^ 3 * N ^ 3) * N * (N * N))))))))) * (N * bb ^ 4) * (N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * N := key
      _ = (512 : ℝ) * (N ^ 129 * bb ^ 4 * EE ^ 2) := e
      _ ≤ N * (N ^ 129 * bb ^ 4 * EE ^ 2) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 130 * bb ^ 4 * EE ^ 2 := by ring
  exact key1.trans (fin_E (Cr := K0 + 1000) (m := 2 * K0 + 202) hN hNb hE0 hE (by norm_num) (by omega))

theorem dz_bigW {N rho EC kap Mm pp Cs RR rr WW vr sq g Wh bb EE : ℝ} (K0 : ℕ) (Q2 EF : ℝ) (hQ20 : 0 ≤ Q2) (hQ2 : Q2 ≤ N ^ 10) (hEF0 : 0 ≤ EF) (hEF : EF ≤ EE) (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g)
    (hWh : 3 ≤ Wh) (hWhN : Wh * 20 + 20 ≤ N) (hNb : N ≤ bb) (hE0 : 0 ≤ EE) (hE : EE * bb ^ (K0 + 1000) ≤ 1) :
    (2 * rr + 7) ^ 3 * (3 * (N + 1) ^ 3) * Q2 ^ 2 * EF ≤ 1 / bb ^ (K0 + 100) := by
  obtain ⟨hN, rho0, EC0, kap0, Mm0, pp0, Cs0, RR0, rr0, WW0, vr0, sq0, g0, rhoN', ECN', kapN', MmN', ppN', CsN', RRN', rrN', WWN', vrN', sqN', gN⟩ := h
  have rhoN : rho ≤ N := by linarith
  have ECN : EC ≤ N := by linarith
  have kapN : kap ≤ N := by linarith
  have MmN : Mm ≤ N := by linarith
  have ppN : pp ≤ N := by linarith
  have CsN : Cs ≤ N := by linarith
  have RRN : RR ≤ N := by linarith
  have rrN : rr ≤ N := by linarith
  have WWN : WW ≤ N := by linarith
  have vrN : vr ≤ N := by linarith
  have sqN : sq ≤ N := by linarith
  have WhN : Wh ≤ N := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) hN
  have h16 : (16384:ℝ) ≤ N := le_trans (by norm_num) hN
  have hb0 : 0 < bb := lt_of_lt_of_le hN0 hNb
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hl1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl3 : (3 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hcmp0 : ((2 * rr + 7) : ℝ) ≤ N := by linarith
  have key : (2 * rr + 7) ^ 3 * (3 * (N + 1) ^ 3) * Q2 ^ 2 * EF ≤ N ^ 3 * (N * (N + N) ^ 3) * (N ^ 10) ^ 2 * (EE) := by gcongr <;> first | linarith [h16] | norm_num
  have e : N ^ 3 * (N * (N + N) ^ 3) * (N ^ 10) ^ 2 * (EE) = (8 : ℝ) * (N ^ 27 * bb ^ 0 * EE ^ 1) := by ring
  have hcc : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : (2 * rr + 7) ^ 3 * (3 * (N + 1) ^ 3) * Q2 ^ 2 * EF ≤ N ^ 28 * bb ^ 0 * EE ^ 1 := by
    calc (2 * rr + 7) ^ 3 * (3 * (N + 1) ^ 3) * Q2 ^ 2 * EF ≤ N ^ 3 * (N * (N + N) ^ 3) * (N ^ 10) ^ 2 * (EE) := key
      _ = (8 : ℝ) * (N ^ 27 * bb ^ 0 * EE ^ 1) := e
      _ ≤ N * (N ^ 27 * bb ^ 0 * EE ^ 1) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 28 * bb ^ 0 * EE ^ 1 := by ring
  exact key1.trans (fin_E (Cr := K0 + 1000) (m := K0 + 100) hN hNb hE0 hE (by norm_num) (by omega))

theorem dz_HptQ {N rho EC kap Mm pp Cs RR rr WW vr sq g Wh bb EE : ℝ} (K0 : ℕ) (Cu : ℝ) (hCu0 : 0 ≤ Cu) (hCu : Cu ≤ N ^ 2) (EX EB : ℝ) (hEX0 : 0 ≤ EX) (hEX : EX ≤ N) (hEB0 : 0 ≤ EB) (hEB : EB ≤ EE ^ 2) (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g)
    (hWh : 3 ≤ Wh) (hWhN : Wh * 20 + 20 ≤ N) (hNb : N ≤ bb) (hE0 : 0 ≤ EE) (hE : EE * bb ^ (K0 + 1000) ≤ 1) :
    32 * (81 * (N + 1) ^ 3) * (4 * (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * (EX * EB) * (Cu ^ 2 * (4 * ((36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * (Mm * (3 * (2 * RR + 1) ^ 3 * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)) * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)))))))) ≤ 1 / bb ^ (K0 + 100) := by
  obtain ⟨hN, rho0, EC0, kap0, Mm0, pp0, Cs0, RR0, rr0, WW0, vr0, sq0, g0, rhoN', ECN', kapN', MmN', ppN', CsN', RRN', rrN', WWN', vrN', sqN', gN⟩ := h
  have rhoN : rho ≤ N := by linarith
  have ECN : EC ≤ N := by linarith
  have kapN : kap ≤ N := by linarith
  have MmN : Mm ≤ N := by linarith
  have ppN : pp ≤ N := by linarith
  have CsN : Cs ≤ N := by linarith
  have RRN : RR ≤ N := by linarith
  have rrN : rr ≤ N := by linarith
  have WWN : WW ≤ N := by linarith
  have vrN : vr ≤ N := by linarith
  have sqN : sq ≤ N := by linarith
  have WhN : Wh ≤ N := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) hN
  have h16 : (16384:ℝ) ≤ N := le_trans (by norm_num) hN
  have hb0 : 0 < bb := lt_of_lt_of_le hN0 hNb
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hl1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl16384 : (16384 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl2 : (2 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl3 : (3 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl32 : (32 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl36 : (36 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl8 : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl81 : (81 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hsm0 : ((2 * N + 1) : ℝ) ≤ N * N := by
    nlinarith [hN1, hN]
  have hcmp0 : ((2 * RR + 1) : ℝ) ≤ N := by linarith
  have hcmp1 : ((2 * (rr + 2) + 1) : ℝ) ≤ N := by linarith
  have hcmp2 : ((2 * (rr + 2) + 1) : ℝ) ≤ N := by linarith
  have key : 32 * (81 * (N + 1) ^ 3) * (4 * (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * (EX * EB) * (Cu ^ 2 * (4 * ((36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * (Mm * (3 * (2 * RR + 1) ^ 3 * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)) * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)))))))) ≤ N * (N * (N + N) ^ 3) * (N * (N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4) * ((N) * (EE ^ 2)) * ((N ^ 2) ^ 2 * (N * ((N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * (N * (N * N ^ 3 * ((N ^ 3 * N ^ 3) * N * (N * N)) * ((N ^ 3 * N ^ 3) * N * (N * N)))))))) := by gcongr <;> first | linarith [h16] | norm_num
  have e : N * (N * (N + N) ^ 3) * (N * (N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4) * ((N) * (EE ^ 2)) * ((N ^ 2) ^ 2 * (N * ((N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * (N * (N * N ^ 3 * ((N ^ 3 * N ^ 3) * N * (N * N)) * ((N ^ 3 * N ^ 3) * N * (N * N)))))))) = (512 : ℝ) * (N ^ 105 * bb ^ 0 * EE ^ 2) := by ring
  have hcc : (512 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : 32 * (81 * (N + 1) ^ 3) * (4 * (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * (EX * EB) * (Cu ^ 2 * (4 * ((36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * (Mm * (3 * (2 * RR + 1) ^ 3 * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)) * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)))))))) ≤ N ^ 106 * bb ^ 0 * EE ^ 2 := by
    calc 32 * (81 * (N + 1) ^ 3) * (4 * (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * (EX * EB) * (Cu ^ 2 * (4 * ((36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * (Mm * (3 * (2 * RR + 1) ^ 3 * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)) * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)))))))) ≤ N * (N * (N + N) ^ 3) * (N * (N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4) * ((N) * (EE ^ 2)) * ((N ^ 2) ^ 2 * (N * ((N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * (N * (N * N ^ 3 * ((N ^ 3 * N ^ 3) * N * (N * N)) * ((N ^ 3 * N ^ 3) * N * (N * N)))))))) := key
      _ = (512 : ℝ) * (N ^ 105 * bb ^ 0 * EE ^ 2) := e
      _ ≤ N * (N ^ 105 * bb ^ 0 * EE ^ 2) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 106 * bb ^ 0 * EE ^ 2 := by ring
  exact key1.trans (fin_E (Cr := K0 + 1000) (m := K0 + 100) hN hNb hE0 hE (by norm_num) (by omega))

end NumSat
end UVLean
