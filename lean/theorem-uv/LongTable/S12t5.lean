/- Reply 29, `Num_sat`, part 2: the "lazy" fields of `Num` (every polylogarithmic quantity and every constant is at most `N`;
`g` is at most `N^{-2000}`).  Generated degrees are checked by `ring`.  No `sorry`. -/
import LongTable.S12t4

open scoped Classical

namespace UVLean
namespace NumSat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

structure At (N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ) : Prop where
  hN : (2:ℝ)^256 ≤ N
  rho0 : 0 < rho
  EC0 : 0 < EC
  kap0 : 0 < kap
  Mm0 : 0 ≤ Mm
  pp0 : 0 ≤ pp
  Cs0 : 0 ≤ Cs
  RR0 : 0 < RR
  rr0 : 0 < rr
  WW0 : 0 < WW
  vr0 : 0 ≤ vr
  sq0 : 0 < sq
  g0 : 0 < g
  rhoN : rho * 20 + 20 ≤ N
  ECN : EC * 20 + 20 ≤ N
  kapN : kap * 20 + 20 ≤ N
  MmN : Mm * 20 + 20 ≤ N
  ppN : pp * 20 + 20 ≤ N
  CsN : Cs * 20 + 20 ≤ N
  RRN : RR * 20 + 20 ≤ N
  rrN : rr * 20 + 20 ≤ N
  WWN : WW * 20 + 20 ≤ N
  vrN : vr * 20 + 20 ≤ N
  sqN : sq * 20 + 20 ≤ N
  gN : g * N ^ 2000 ≤ 1

theorem fin_g {N g : ℝ} (hN : (2:ℝ)^256 ≤ N) (g0 : 0 < g) (gN : g * N ^ 2000 ≤ 1) {j i : ℕ} (hi : 1 ≤ i) (hj : j + 1 ≤ 2000) :
    N ^ j * g ^ i ≤ 1 / N := by
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) hN
  have hN0 : 0 < N := by linarith
  have hg1 : g ≤ 1 := by
    have : (1:ℝ) ≤ N ^ 2000 := one_le_pow₀ hN1
    nlinarith
  have hgi : g ^ i ≤ g := by
    calc g ^ i ≤ g ^ 1 := pow_le_pow_of_le_one g0.le hg1 hi
      _ = g := pow_one g
  have h1 : N ^ j * g ^ i ≤ N ^ j * g := mul_le_mul_of_nonneg_left hgi (by positivity)
  have h2 : N ^ j * g * N ≤ 1 := by
    calc N ^ j * g * N = g * N ^ (j + 1) := by ring
      _ ≤ g * N ^ 2000 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 hj) g0.le
      _ ≤ 1 := gN
  rw [le_div_iff₀ hN0]
  exact (mul_le_mul_of_nonneg_right h1 hN0.le).trans h2

theorem fin_pow {N : ℝ} (hN : (2:ℝ)^256 ≤ N) {j J : ℕ} (hj : j ≤ J) : N ^ j ≤ N ^ J :=
  pow_le_pow_right₀ (le_trans (by norm_num) hN) hj

theorem inv_le_c {N c : ℝ} (hN : (2:ℝ)^256 ≤ N) (hc0 : 0 < c) (hc : c ≤ 2 ^ 256) : 1 / N ≤ 1 / c :=
  one_div_le_one_div_of_le hc0 (hc.trans hN)

theorem inv_le_one {N : ℝ} (hN : (2:ℝ)^256 ≤ N) : 1 / N ≤ 1 := by
  rw [div_le_one (lt_of_lt_of_le (by positivity) hN)]; exact le_trans (by norm_num) hN

theorem lz_hphi {N rho Cs pp sq : ℝ} (hN : (2:ℝ)^256 ≤ N) (hrho : 0 < rho) (hCs : 0 ≤ Cs) (hpp : 0 ≤ pp) (hq0 : 0 < sq)
    (hq : sq ≤ N) (hprod : rho * Cs * pp ≤ N) : Real.pi * rho / 2 * (Cs * (pp * sq)) ≤ N ^ 3 := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h2 : Real.pi / 2 ≤ N := by
    have := Real.pi_le_four; have : (4:ℝ) ≤ N := le_trans (by norm_num) hN; linarith
  have e : Real.pi * rho / 2 * (Cs * (pp * sq)) = (Real.pi / 2) * (rho * Cs * pp) * sq := by ring
  rw [e]
  calc (Real.pi / 2) * (rho * Cs * pp) * sq ≤ N * N * N := by
        have := Real.pi_pos
        have : 0 ≤ rho * Cs * pp := by positivity
        gcongr
    _ = N ^ 3 := by ring

theorem lz_C2 {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    16 * EC + 2 * EC * (Real.pi * rho / 2) + 2 * EC * (Real.pi * rho / 2) ≤ N ^ 4 := by
  obtain ⟨hN, rho0, EC0, kap0, Mm0, pp0, Cs0, RR0, rr0, WW0, vr0, sq0, g0, rhoN', ECN', kapN', MmN', ppN', CsN', RRN', rrN', WWN', vrN', sqN', gN⟩ := h
  have rhoN : rho ≤ N := by linarith
  have ECN : EC ≤ N := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have h100 : (100:ℝ) ≤ N := le_trans (by norm_num) hN
  have h1 : EC * (Real.pi * rho) ≤ N * (N * N) := by gcongr
  have h2 : N * (N * N) * 4 ≤ N ^ 4 := by nlinarith [mul_pos hN0 hN0, mul_pos (mul_pos hN0 hN0) hN0]
  nlinarith

theorem lz_hsmall {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    144 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (EC * (2 * (Cs * (pp * sq * g)))) ^ 2 ≤ 1 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hl1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl144 : (144 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl2 : (2 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl8 : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : 144 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (EC * (2 * (Cs * (pp * sq * g)))) ^ 2 ≤ N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * (N * (N * (N * N * g)))) ^ 2 := by gcongr <;> norm_num
  have e : N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * (N * (N * (N * N * g)))) ^ 2 = (8 : ℝ) * (N ^ 27 * g ^ 2) := by ring
  have hcc : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : 144 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (EC * (2 * (Cs * (pp * sq * g)))) ^ 2 ≤ N ^ 28 * g ^ 2 := by
    calc 144 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (EC * (2 * (Cs * (pp * sq * g)))) ^ 2 ≤ N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * (N * (N * (N * N * g)))) ^ 2 := key
      _ = (8 : ℝ) * (N ^ 27 * g ^ 2) := e
      _ ≤ N * (N ^ 27 * g ^ 2) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 28 * g ^ 2 := by ring
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_one hN))

theorem lz_hsmall0 {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    144 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (EC * (2 * (4 * (2 * (2 * vr + 1) * (Cs * (pp * sq * g)))))) ^ 2 ≤ 1 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((2 * vr + 1) : ℝ) ≤ N := by linarith
  have hl1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl144 : (144 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl2 : (2 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl8 : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : 144 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (EC * (2 * (4 * (2 * (2 * vr + 1) * (Cs * (pp * sq * g)))))) ^ 2 ≤ N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * (N * (N * (N * N * (N * (N * N * g)))))) ^ 2 := by gcongr <;> norm_num
  have e : N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * (N * (N * (N * N * (N * (N * N * g)))))) ^ 2 = (8 : ℝ) * (N ^ 33 * g ^ 2) := by ring
  have hcc : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : 144 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (EC * (2 * (4 * (2 * (2 * vr + 1) * (Cs * (pp * sq * g)))))) ^ 2 ≤ N ^ 34 * g ^ 2 := by
    calc 144 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (EC * (2 * (4 * (2 * (2 * vr + 1) * (Cs * (pp * sq * g)))))) ^ 2 ≤ N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * (N * (N * (N * N * (N * (N * N * g)))))) ^ 2 := key
      _ = (8 : ℝ) * (N ^ 33 * g ^ 2) := e
      _ ≤ N * (N ^ 33 * g ^ 2) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 34 * g ^ 2 := by ring
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_one hN))

theorem lz_hsp {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    6 * RR * WW * EC * (Cs * (pp * sq * g)) * (8 * kap ^ 2 * (3 * (2 * RR + 1) ^ 3)) ≤ 1 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((2 * RR + 1) : ℝ) ≤ N := by linarith
  have hl3 : (3 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl6 : (6 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl8 : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : 6 * RR * WW * EC * (Cs * (pp * sq * g)) * (8 * kap ^ 2 * (3 * (2 * RR + 1) ^ 3)) ≤ N * N * N * N * (N * (N * N * g)) * (N * N ^ 2 * (N * N ^ 3)) := by gcongr <;> norm_num
  have e : N * N * N * N * (N * (N * N * g)) * (N * N ^ 2 * (N * N ^ 3)) = N ^ 14 * g ^ 1 := by ring
  have key1 : 6 * RR * WW * EC * (Cs * (pp * sq * g)) * (8 * kap ^ 2 * (3 * (2 * RR + 1) ^ 3)) ≤ N ^ 14 * g ^ 1 := key.trans (le_of_eq e)
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_one hN))

theorem lz_hsp0 {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    6 * RR * WW * EC * (4 * (2 * (2 * vr + 1) * (Cs * (pp * sq * g)))) * (8 * kap ^ 2 * (3 * (2 * RR + 1) ^ 3)) ≤ 1 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((2 * vr + 1) : ℝ) ≤ N := by linarith
  have hc1 : ((2 * RR + 1) : ℝ) ≤ N := by linarith
  have hl2 : (2 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl3 : (3 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl6 : (6 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl8 : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : 6 * RR * WW * EC * (4 * (2 * (2 * vr + 1) * (Cs * (pp * sq * g)))) * (8 * kap ^ 2 * (3 * (2 * RR + 1) ^ 3)) ≤ N * N * N * N * (N * (N * N * (N * (N * N * g)))) * (N * N ^ 2 * (N * N ^ 3)) := by gcongr <;> norm_num
  have e : N * N * N * N * (N * (N * N * (N * (N * N * g)))) * (N * N ^ 2 * (N * N ^ 3)) = N ^ 17 * g ^ 1 := by ring
  have key1 : 6 * RR * WW * EC * (4 * (2 * (2 * vr + 1) * (Cs * (pp * sq * g)))) * (8 * kap ^ 2 * (3 * (2 * RR + 1) ^ 3)) ≤ N ^ 17 * g ^ 1 := key.trans (le_of_eq e)
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_one hN))

theorem lz_TS {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (TT : ℝ) (hT0 : 0 ≤ TT) (hT4 : TT ≤ N ^ 5 * g) (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    8 * (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * (432 * Mm * (2 * RR + 1) ^ 3 * EC * (TT + 3 * RR * TT)) ^ 2 * (3 * (2 * (RR + 2) + 1) ^ 3) ^ 2 ≤ 1 / 2 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hsum0 : (2 * N + 1) ≤ N * N := by
    nlinarith
  have hsum1 : (TT + 3 * RR * TT) ≤ N * N * (N ^ 5 * g) := by
    calc TT + 3 * RR * TT = TT * (1 + 3 * RR) := by ring
      _ ≤ (N ^ 5 * g) * (N * N) := mul_le_mul hT4 (by nlinarith) (by positivity) (by positivity)
      _ = N * N * (N ^ 5 * g) := by ring
  have hc0 : ((2 * RR + 1) : ℝ) ≤ N := by linarith
  have hc1 : ((2 * (RR + 2) + 1) : ℝ) ≤ N := by linarith
  have hl1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl16384 : (16384 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl2 : (2 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl3 : (3 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl432 : (432 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl8 : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : 8 * (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * (432 * Mm * (2 * RR + 1) ^ 3 * EC * (TT + 3 * RR * TT)) ^ 2 * (3 * (2 * (RR + 2) + 1) ^ 3) ^ 2 ≤ N * (N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4) * (N * N * N ^ 3 * N * (N * N * (N ^ 5 * g))) ^ 2 * (N * N ^ 3) ^ 2 := by gcongr <;> norm_num
  have e : N * (N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4) * (N * N * N ^ 3 * N * (N * N * (N ^ 5 * g))) ^ 2 * (N * N ^ 3) ^ 2 = (8 : ℝ) * (N ^ 86 * g ^ 2) := by ring
  have hcc : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : 8 * (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * (432 * Mm * (2 * RR + 1) ^ 3 * EC * (TT + 3 * RR * TT)) ^ 2 * (3 * (2 * (RR + 2) + 1) ^ 3) ^ 2 ≤ N ^ 87 * g ^ 2 := by
    calc 8 * (16384 * (2 * kap) ^ 6 * (3 * (N + 1) ^ 3) * (3 * (2 * N + 1) ^ 3) ^ 2 * (8 * Real.pi * rho * N ^ 2) ^ 4) * (432 * Mm * (2 * RR + 1) ^ 3 * EC * (TT + 3 * RR * TT)) ^ 2 * (3 * (2 * (RR + 2) + 1) ^ 3) ^ 2 ≤ N * (N * (N * N) ^ 6 * (N * (N + N) ^ 3) * (N * (N * N) ^ 3) ^ 2 * (N * N * N * N ^ 2) ^ 4) * (N * N * N ^ 3 * N * (N * N * (N ^ 5 * g))) ^ 2 * (N * N ^ 3) ^ 2 := key
      _ = (8 : ℝ) * (N ^ 86 * g ^ 2) := e
      _ ≤ N * (N ^ 86 * g ^ 2) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 87 * g ^ 2 := by ring
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_c hN (by norm_num) (by norm_num : (2:ℝ) ≤ 2 ^ 256)))

theorem lz_sBle {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    (4 * (rr + 8) * (Cs * (pp * sq * g))) ≤ N ^ 5 * g := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((rr + 8) : ℝ) ≤ N := by linarith
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : (4 * (rr + 8) * (Cs * (pp * sq * g))) ≤ (N * N * (N * (N * N * g))) := by gcongr <;> norm_num
  have e : (N * N * (N * (N * N * g))) = N ^ 5 * g ^ 1 := by ring
  have key1 : (4 * (rr + 8) * (Cs * (pp * sq * g))) ≤ N ^ 5 * g ^ 1 := key.trans (le_of_eq e)
  have key := key1
  rw [pow_one] at key
  exact key.trans (mul_le_mul_of_nonneg_right (fin_pow hN (by norm_num)) g0.le)

theorem lz_hsmallp {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    2 * (8 * Real.pi * rho * N ^ 2) * EC * (4 * (rr + 8) * (Cs * (pp * sq * g))) ≤ 1 / 2 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((rr + 8) : ℝ) ≤ N := by linarith
  have hl2 : (2 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl8 : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : 2 * (8 * Real.pi * rho * N ^ 2) * EC * (4 * (rr + 8) * (Cs * (pp * sq * g))) ≤ N * (N * N * N * N ^ 2) * N * (N * N * (N * (N * N * g))) := by gcongr <;> norm_num
  have e : N * (N * N * N * N ^ 2) * N * (N * N * (N * (N * N * g))) = N ^ 12 * g ^ 1 := by ring
  have key1 : 2 * (8 * Real.pi * rho * N ^ 2) * EC * (4 * (rr + 8) * (Cs * (pp * sq * g))) ≤ N ^ 12 * g ^ 1 := key.trans (le_of_eq e)
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_c hN (by norm_num) (by norm_num : (2:ℝ) ≤ 2 ^ 256)))

theorem lz_hsBp {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    (4 * (rr + 8) * (Cs * (pp * sq * g))) ≤ 1 / 400 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((rr + 8) : ℝ) ≤ N := by linarith
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : (4 * (rr + 8) * (Cs * (pp * sq * g))) ≤ (N * N * (N * (N * N * g))) := by gcongr <;> norm_num
  have e : (N * N * (N * (N * N * g))) = N ^ 5 * g ^ 1 := by ring
  have key1 : (4 * (rr + 8) * (Cs * (pp * sq * g))) ≤ N ^ 5 * g ^ 1 := key.trans (le_of_eq e)
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_c hN (by norm_num) (by norm_num : (400:ℝ) ≤ 2 ^ 256)))

theorem lz_hg40 {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    g * N ^ 40 ≤ 1 / 100 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have key : g * N ^ 40 ≤ g * N ^ 40 := by gcongr <;> norm_num
  have e : g * N ^ 40 = N ^ 40 * g ^ 1 := by ring
  have key1 : g * N ^ 40 ≤ N ^ 40 * g ^ 1 := key.trans (le_of_eq e)
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_c hN (by norm_num) (by norm_num : (100:ℝ) ≤ 2 ^ 256)))

theorem lz_hd1 {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    N ^ 3 * (N ^ 24 * g) ≤ 1 / 10 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have key : N ^ 3 * (N ^ 24 * g) ≤ N ^ 3 * (N ^ 24 * g) := by gcongr <;> norm_num
  have e : N ^ 3 * (N ^ 24 * g) = N ^ 27 * g ^ 1 := by ring
  have key1 : N ^ 3 * (N ^ 24 * g) ≤ N ^ 27 * g ^ 1 := key.trans (le_of_eq e)
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_c hN (by norm_num) (by norm_num : (10:ℝ) ≤ 2 ^ 256)))

theorem lz_hb {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    3 * (N ^ 3 * (N ^ 24 * g)) * ((4 * rr + 9) ^ 3) ^ 2 ≤ 1 / 4 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((4 * rr + 9) : ℝ) ≤ N := by linarith
  have hl3 : (3 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : 3 * (N ^ 3 * (N ^ 24 * g)) * ((4 * rr + 9) ^ 3) ^ 2 ≤ N * (N ^ 3 * (N ^ 24 * g)) * (N ^ 3) ^ 2 := by gcongr <;> norm_num
  have e : N * (N ^ 3 * (N ^ 24 * g)) * (N ^ 3) ^ 2 = N ^ 34 * g ^ 1 := by ring
  have key1 : 3 * (N ^ 3 * (N ^ 24 * g)) * ((4 * rr + 9) ^ 3) ^ 2 ≤ N ^ 34 * g ^ 1 := key.trans (le_of_eq e)
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_c hN (by norm_num) (by norm_num : (4:ℝ) ≤ 2 ^ 256)))

theorem lz_hCz {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) ≤ N ^ 60 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hl1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl36 : (36 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl8 : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) ≤ (N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) := by gcongr <;> norm_num
  have e : (N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) = (8 : ℝ) * (N ^ 19 * g ^ 0) := by ring
  have hcc : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) ≤ N ^ 20 * g ^ 0 := by
    calc (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) ≤ (N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) := key
      _ = (8 : ℝ) * (N ^ 19 * g ^ 0) := e
      _ ≤ N * (N ^ 19 * g ^ 0) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 20 * g ^ 0 := by ring
  have key := key1
  have e0 : N ^ 20 * g ^ 0 = N ^ 20 := by simp
  rw [e0] at key
  exact key.trans (fin_pow hN (by norm_num))

theorem lz_hBx {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    (2 * RR + 1) ^ 3 ≤ N ^ 60 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((2 * RR + 1) : ℝ) ≤ N := by linarith
  have key : (2 * RR + 1) ^ 3 ≤ N ^ 3 := by gcongr <;> norm_num
  have e : N ^ 3 = N ^ 3 * g ^ 0 := by ring
  have key1 : (2 * RR + 1) ^ 3 ≤ N ^ 3 * g ^ 0 := key.trans (le_of_eq e)
  have key := key1
  have e0 : N ^ 3 * g ^ 0 = N ^ 3 := by simp
  rw [e0] at key
  exact key.trans (fin_pow hN (by norm_num))

theorem lz_hXK {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    (3 * (N ^ 3 * (2 * rr + 1) ^ 3)) * ((36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * (Mm * (3 * (2 * RR + 1) ^ 3 * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)) * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq))))) ≤ N ^ 120 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((2 * rr + 1) : ℝ) ≤ N := by linarith
  have hc1 : ((2 * RR + 1) : ℝ) ≤ N := by linarith
  have hc2 : ((2 * (rr + 2) + 1) : ℝ) ≤ N := by linarith
  have hc3 : ((2 * (rr + 2) + 1) : ℝ) ≤ N := by linarith
  have hl1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl3 : (3 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl36 : (36 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl8 : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : (3 * (N ^ 3 * (2 * rr + 1) ^ 3)) * ((36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * (Mm * (3 * (2 * RR + 1) ^ 3 * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)) * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq))))) ≤ (N * (N ^ 3 * N ^ 3)) * ((N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * (N * (N * N ^ 3 * ((N ^ 3 * N ^ 3) * N * (N * N)) * ((N ^ 3 * N ^ 3) * N * (N * N))))) := by gcongr <;> norm_num
  have e : (N * (N ^ 3 * N ^ 3)) * ((N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * (N * (N * N ^ 3 * ((N ^ 3 * N ^ 3) * N * (N * N)) * ((N ^ 3 * N ^ 3) * N * (N * N))))) = (8 : ℝ) * (N ^ 49 * g ^ 0) := by ring
  have hcc : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : (3 * (N ^ 3 * (2 * rr + 1) ^ 3)) * ((36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * (Mm * (3 * (2 * RR + 1) ^ 3 * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)) * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq))))) ≤ N ^ 50 * g ^ 0 := by
    calc (3 * (N ^ 3 * (2 * rr + 1) ^ 3)) * ((36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * (Mm * (3 * (2 * RR + 1) ^ 3 * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq)) * ((N ^ 3 * (2 * (rr + 2) + 1) ^ 3) * 3 * (pp * sq))))) ≤ (N * (N ^ 3 * N ^ 3)) * ((N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * (N * (N * N ^ 3 * ((N ^ 3 * N ^ 3) * N * (N * N)) * ((N ^ 3 * N ^ 3) * N * (N * N))))) := key
      _ = (8 : ℝ) * (N ^ 49 * g ^ 0) := e
      _ ≤ N * (N ^ 49 * g ^ 0) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 50 * g ^ 0 := by ring
  have key := key1
  have e0 : N ^ 50 * g ^ 0 = N ^ 50 := by simp
  rw [e0] at key
  exact key.trans (fin_pow hN (by norm_num))

theorem lz_hAK {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    (3 * (N ^ 3 * (2 * (rr + 5) + 1) ^ 3)) * (Real.pi * rho / 2 * (4 * (rr + 8) * (Cs * (pp * sq)))) ≤ N ^ 60 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((2 * (rr + 5) + 1) : ℝ) ≤ N := by linarith
  have hc1 : ((rr + 8) : ℝ) ≤ N := by linarith
  have hl3 : (3 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : (3 * (N ^ 3 * (2 * (rr + 5) + 1) ^ 3)) * (Real.pi * rho / 2 * (4 * (rr + 8) * (Cs * (pp * sq)))) ≤ (N * (N ^ 3 * N ^ 3)) * (N * N / 1 * (N * N * (N * (N * N)))) := by gcongr <;> norm_num
  have e : (N * (N ^ 3 * N ^ 3)) * (N * N / 1 * (N * N * (N * (N * N)))) = N ^ 14 * g ^ 0 := by ring
  have key1 : (3 * (N ^ 3 * (2 * (rr + 5) + 1) ^ 3)) * (Real.pi * rho / 2 * (4 * (rr + 8) * (Cs * (pp * sq)))) ≤ N ^ 14 * g ^ 0 := key.trans (le_of_eq e)
  have key := key1
  have e0 : N ^ 14 * g ^ 0 = N ^ 14 := by simp
  rw [e0] at key
  exact key.trans (fin_pow hN (by norm_num))

theorem lz_hZK {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    N ^ 3 * (2 * (rr + 1) + 1) ^ 3 ≤ N ^ 60 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((2 * (rr + 1) + 1) : ℝ) ≤ N := by linarith
  have key : N ^ 3 * (2 * (rr + 1) + 1) ^ 3 ≤ N ^ 3 * N ^ 3 := by gcongr <;> norm_num
  have e : N ^ 3 * N ^ 3 = N ^ 6 * g ^ 0 := by ring
  have key1 : N ^ 3 * (2 * (rr + 1) + 1) ^ 3 ≤ N ^ 6 * g ^ 0 := key.trans (le_of_eq e)
  have key := key1
  have e0 : N ^ 6 * g ^ 0 = N ^ 6 := by simp
  rw [e0] at key
  exact key.trans (fin_pow hN (by norm_num))

theorem lz_hSK {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    3 * (N ^ 3 * (2 * (rr + 5) + 1) ^ 3) ≤ N ^ 60 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((2 * (rr + 5) + 1) : ℝ) ≤ N := by linarith
  have hl3 : (3 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : 3 * (N ^ 3 * (2 * (rr + 5) + 1) ^ 3) ≤ N * (N ^ 3 * N ^ 3) := by gcongr <;> norm_num
  have e : N * (N ^ 3 * N ^ 3) = N ^ 7 * g ^ 0 := by ring
  have key1 : 3 * (N ^ 3 * (2 * (rr + 5) + 1) ^ 3) ≤ N ^ 7 * g ^ 0 := key.trans (le_of_eq e)
  have key := key1
  have e0 : N ^ 7 * g ^ 0 = N ^ 7 := by simp
  rw [e0] at key
  exact key.trans (fin_pow hN (by norm_num))

theorem lz_hPK {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    81 * (N + 1) ^ 3 ≤ N ^ 60 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hl1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl81 : (81 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : 81 * (N + 1) ^ 3 ≤ N * (N + N) ^ 3 := by gcongr <;> norm_num
  have e : N * (N + N) ^ 3 = (8 : ℝ) * (N ^ 4 * g ^ 0) := by ring
  have hcc : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : 81 * (N + 1) ^ 3 ≤ N ^ 5 * g ^ 0 := by
    calc 81 * (N + 1) ^ 3 ≤ N * (N + N) ^ 3 := key
      _ = (8 : ℝ) * (N ^ 4 * g ^ 0) := e
      _ ≤ N * (N ^ 4 * g ^ 0) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 5 * g ^ 0 := by ring
  have key := key1
  have e0 : N ^ 5 * g ^ 0 = N ^ 5 := by simp
  rw [e0] at key
  exact key.trans (fin_pow hN (by norm_num))

theorem lz_hS {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (PP : ℝ) (hP0 : 0 ≤ PP) (hP4 : PP ≤ N ^ 5) (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    g * (4 * N ^ 4 + PP) ≤ 1 / 100 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : g * (4 * N ^ 4 + PP) ≤ g * (N * N ^ 4 + (N ^ 5)) := by gcongr <;> norm_num
  have e : g * (N * N ^ 4 + (N ^ 5)) = (2 : ℝ) * (N ^ 5 * g ^ 1) := by ring
  have hcc : (2 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : g * (4 * N ^ 4 + PP) ≤ N ^ 6 * g ^ 1 := by
    calc g * (4 * N ^ 4 + PP) ≤ g * (N * N ^ 4 + (N ^ 5)) := key
      _ = (2 : ℝ) * (N ^ 5 * g ^ 1) := e
      _ ≤ N * (N ^ 5 * g ^ 1) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 6 * g ^ 1 := by ring
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_c hN (by norm_num) (by norm_num : (100:ℝ) ≤ 2 ^ 256)))

theorem lz_hcurv {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (PP : ℝ) (hP0 : 0 ≤ PP) (hP4 : PP ≤ N ^ 5) (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    EC * g * (4 * N ^ 4 + PP) ^ 2 ≤ 1 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : EC * g * (4 * N ^ 4 + PP) ^ 2 ≤ N * g * (N * N ^ 4 + (N ^ 5)) ^ 2 := by gcongr <;> norm_num
  have e : N * g * (N * N ^ 4 + (N ^ 5)) ^ 2 = (4 : ℝ) * (N ^ 11 * g ^ 1) := by ring
  have hcc : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : EC * g * (4 * N ^ 4 + PP) ^ 2 ≤ N ^ 12 * g ^ 1 := by
    calc EC * g * (4 * N ^ 4 + PP) ^ 2 ≤ N * g * (N * N ^ 4 + (N ^ 5)) ^ 2 := key
      _ = (4 : ℝ) * (N ^ 11 * g ^ 1) := e
      _ ≤ N * (N ^ 11 * g ^ 1) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 12 * g ^ 1 := by ring
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_one hN))

theorem lz_hBh {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (C2 : ℝ) (hC20 : 0 ≤ C2) (hC2 : C2 ≤ N ^ 4) (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    C2 * g * (4 * (rr + 8) * (Cs * (pp * sq))) ^ 2 ≤ 1 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((rr + 8) : ℝ) ≤ N := by linarith
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : C2 * g * (4 * (rr + 8) * (Cs * (pp * sq))) ^ 2 ≤ (N ^ 4) * g * (N * N * (N * (N * N))) ^ 2 := by gcongr <;> norm_num
  have e : (N ^ 4) * g * (N * N * (N * (N * N))) ^ 2 = N ^ 14 * g ^ 1 := by ring
  have key1 : C2 * g * (4 * (rr + 8) * (Cs * (pp * sq))) ^ 2 ≤ N ^ 14 * g ^ 1 := key.trans (le_of_eq e)
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_one hN))

theorem lz_CzCu {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (Cu : ℝ) (hCu0 : 0 ≤ Cu) (hCu : Cu ≤ N ^ 2) (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * Cu ≤ N ^ 25 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hl1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl36 : (36 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl8 : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * Cu ≤ (N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * (N ^ 2) := by gcongr <;> norm_num
  have e : (N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * (N ^ 2) = (8 : ℝ) * (N ^ 21 * g ^ 0) := by ring
  have hcc : (8 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key1 : (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * Cu ≤ N ^ 22 * g ^ 0 := by
    calc (36 * (8 * Real.pi * rho) ^ 2 * N ^ 7 * (N + 1) ^ 3 * (4 * kap / 3)) * Cu ≤ (N * (N * N * N) ^ 2 * N ^ 7 * (N + N) ^ 3 * (N * N / 1)) * (N ^ 2) := key
      _ = (8 : ℝ) * (N ^ 21 * g ^ 0) := e
      _ ≤ N * (N ^ 21 * g ^ 0) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = N ^ 22 * g ^ 0 := by ring
  have key := key1
  have e0 : N ^ 22 * g ^ 0 = N ^ 22 := by simp
  rw [e0] at key
  exact key.trans (fin_pow hN (by norm_num))

theorem lz_eh {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (C1 : ℝ) (hC10 : 0 ≤ C1) (hC1 : C1 ≤ N ^ 4) (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    C1 * g * (4 * (rr + 8) * (Cs * (pp * sq))) ^ 2 ≤ N ^ 14 * g := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hc0 : ((rr + 8) : ℝ) ≤ N := by linarith
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : C1 * g * (4 * (rr + 8) * (Cs * (pp * sq))) ^ 2 ≤ (N ^ 4) * g * (N * N * (N * (N * N))) ^ 2 := by gcongr <;> norm_num
  have e : (N ^ 4) * g * (N * N * (N * (N * N))) ^ 2 = N ^ 14 * g ^ 1 := by ring
  have key1 : C1 * g * (4 * (rr + 8) * (Cs * (pp * sq))) ^ 2 ≤ N ^ 14 * g ^ 1 := key.trans (le_of_eq e)
  have key := key1
  rw [pow_one] at key
  exact key.trans (mul_le_mul_of_nonneg_right (fin_pow hN (by norm_num)) g0.le)

theorem lz_hK16 {N rho EC kap Mm pp Cs RR rr WW vr sq g : ℝ} (SE : ℝ) (hSE0 : 0 ≤ SE) (hSE : SE ≤ N ^ 15 * g) (h : At N rho EC kap Mm pp Cs RR rr WW vr sq g) :
    4 * 10 ^ 10 * (N ^ 60) ^ 16 * SE ^ 2 ≤ 1 := by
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
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hpi : Real.pi ≤ N := le_trans Real.pi_le_four (le_trans (by norm_num) hN)
  have hpi0 := Real.pi_pos
  have hl10 : (10 : ℝ) ≤ N := le_trans (by norm_num) hN
  have hl4 : (4 : ℝ) ≤ N := le_trans (by norm_num) hN
  have key : 4 * 10 ^ 10 * (N ^ 60) ^ 16 * SE ^ 2 ≤ N * N ^ 10 * (N ^ 60) ^ 16 * (N ^ 15 * g) ^ 2 := by gcongr <;> norm_num
  have e : N * N ^ 10 * (N ^ 60) ^ 16 * (N ^ 15 * g) ^ 2 = N ^ 1001 * g ^ 2 := by ring
  have key1 : 4 * 10 ^ 10 * (N ^ 60) ^ 16 * SE ^ 2 ≤ N ^ 1001 * g ^ 2 := key.trans (le_of_eq e)
  have key := key1
  exact key.trans ((fin_g hN g0 gN (by norm_num) (by norm_num)).trans (inv_le_one hN))

end NumSat
end UVLean
