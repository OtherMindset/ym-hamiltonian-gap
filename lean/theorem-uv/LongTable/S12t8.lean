/- Reply 29, `Num_sat`, part 5: one lemma per polynomial field of `Num`.  Every lemma has the name of its field; the
   parameters are variables, the size bounds are the hypotheses `At …`.  No `sorry`. -/
import LongTable.S12t7

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

/-- the atoms: `N, R, r, W, ϱ` as casts -/
abbrev AtC (N R r W ϱ : ℕ) (ρ EC κ Mm pp Cs sq g : ℝ) : Prop :=
  At (N : ℝ) ρ EC κ Mm pp Cs (R : ℝ) (r : ℝ) (W : ℝ) (ϱ : ℝ) sq g

theorem fld_ns {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g s : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g)
    (hs : s = Cs * (pp * sq * g)) (hW1 : 1 ≤ W) (hWd : 24 * κ ^ 2 * R * Cov.cR R ≤ W) :
    NumSReal ρ EC κ W R N s := by
  subst hs
  have hs0 : 0 ≤ Cs * (pp * sq * g) := by
    have := h.Cs0; have := h.pp0; have := h.sq0; have := h.g0; positivity
  refine ⟨h.kap0, hW1, hWd, hs0, ?_, ?_⟩
  · have := lz_hsmall h
    simpa using this
  · have h1 := lz_hsp h
    have hA : 0 < 8 * κ ^ 2 * Cov.cR R := by have := h.kap0; have := Cov.cR_pos R; positivity
    have h2 : 6 * (R : ℝ) * W * EC * (Cs * (pp * sq * g)) * (8 * κ ^ 2 * Cov.cR R) ≤ 1 := by
      unfold Cov.cR; linarith [h1]
    rw [← mul_le_mul_iff_of_pos_right hA, inv_mul_cancel₀ hA.ne']
    exact h2


theorem fld_ns0 {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g s : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g)
    (hs : s = Cs * (pp * sq * g)) (hW1 : 1 ≤ W) (hWd : 24 * κ ^ 2 * R * Cov.cR R ≤ W) :
    NumSReal ρ EC κ W R N (4 * (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s)) := by
  subst hs
  have hs0 : 0 ≤ 4 * (2 * (2 * (ϱ : ℝ) + 1) * (Cs * (pp * sq * g))) := by
    have := h.Cs0; have := h.pp0; have := h.sq0; have := h.g0; positivity
  have hc : ((2 * ϱ + 1 : ℕ) : ℝ) = 2 * (ϱ : ℝ) + 1 := by push_cast; ring
  rw [hc]
  refine ⟨h.kap0, hW1, hWd, hs0, ?_, ?_⟩
  · simpa using lz_hsmall0 h
  · have h1 := lz_hsp0 h
    have hA : 0 < 8 * κ ^ 2 * Cov.cR R := by have := h.kap0; have := Cov.cR_pos R; positivity
    have h2 : 6 * (R : ℝ) * W * EC * (4 * (2 * (2 * (ϱ : ℝ) + 1) * (Cs * (pp * sq * g)))) * (8 * κ ^ 2 * Cov.cR R) ≤ 1 := by
      unfold Cov.cR; linarith [h1]
    rw [← mul_le_mul_iff_of_pos_right hA, inv_mul_cancel₀ hA.ne']
    exact h2

theorem fld_hsmall' {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g t : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g)
    (ht : t = 4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g))) :
    2 * (8 * Real.pi * ρ * (N : ℝ) ^ 2) * EC * t ≤ 1 / 2 := by
  subst ht; exact lz_hsmallp h

theorem fld_hsB' {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g sB : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g)
    (ht : sB = 4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g))) : sB ≤ 1 / 400 := by
  subst ht; exact lz_hsBp h

theorem fld_hsB {r : ℕ} {Cs pp sq g s sB : ℝ} (hs : s = Cs * (pp * sq * g))
    (ht : sB = 4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g))) : 2 * (2 * ((r + 8 : ℕ) : ℝ)) * s ≤ sB := by
  subst hs; subst ht; push_cast; linarith

theorem fld_hg40 {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g) :
    g * (N : ℝ) ^ 40 ≤ 1 / 100 := lz_hg40 h

theorem fld_hδ1 {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g η₀ : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq (g + η₀)) :
    (N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀)) ≤ 1 / 10 := lz_hd1 h

theorem fld_hb {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g η₀ : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq (g + η₀)) :
    3 * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2 ≤ 1 / 4 := by
  have := lz_hb h
  have hc : (((4 * r + 9) ^ 3 : ℕ) : ℝ) = (4 * (r : ℝ) + 9) ^ 3 := by push_cast; ring
  rw [hc]; exact this

theorem fld_hCzK {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g) :
    CzR ρ κ N ≤ (N : ℝ) ^ 60 := lz_hCz h

theorem fld_hBxK {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g) :
    ((Cube7.Bx R).card : ℝ) ≤ (N : ℝ) ^ 60 := by
  rw [Cube7.card_Bx]; push_cast; exact lz_hBx h

theorem fld_hZK {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g) :
    (N : ℝ) ^ 3 * (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 3 ≤ (N : ℝ) ^ 60 := by
  push_cast; exact lz_hZK h

theorem fld_hSK {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g) :
    3 * ((N : ℝ) ^ 3 * (2 * ((r + 5 : ℕ) : ℝ) + 1) ^ 3) ≤ (N : ℝ) ^ 60 := by
  push_cast; exact lz_hSK h

theorem fld_hPK {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g) :
    81 * ((N : ℝ) + 1) ^ 3 ≤ (N : ℝ) ^ 60 := lz_hPK h

theorem fld_hAK {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g sB : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g)
    (hsB : sB = 4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g))) (hg : g ≠ 0) :
    (3 * ((N : ℝ) ^ 3 * (2 * ((r + 5 : ℕ) : ℝ) + 1) ^ 3)) * (g⁻¹ * (Real.pi * ρ / 2 * sB)) ≤ (N : ℝ) ^ 60 := by
  subst hsB
  have e : g⁻¹ * (Real.pi * ρ / 2 * (4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g)))) =
      Real.pi * ρ / 2 * (4 * ((r : ℝ) + 8) * (Cs * (pp * sq))) := by field_simp
  rw [e]; push_cast; exact lz_hAK h


theorem fld_hP {pp sq g Fm P : ℝ} (hg : g ≠ 0) (hFm : Fm = pp * sq * g) (hP : P = pp * sq) : g⁻¹ * Fm ≤ P := by
  subst hFm; subst hP; apply le_of_eq; field_simp

theorem fld_hφ {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g s : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g)
    (hs : s = Cs * (pp * sq * g)) (hprod : ρ * Cs * pp ≤ (N : ℝ)) :
    g⁻¹ * (Real.pi * ρ / 2 * s) ≤ (N : ℝ) ^ 3 := by
  subst hs
  have hg := h.g0.ne'
  have e : g⁻¹ * (Real.pi * ρ / 2 * (Cs * (pp * sq * g))) = Real.pi * ρ / 2 * (Cs * (pp * sq)) := by field_simp
  rw [e]
  exact lz_hphi h.hN h.rho0 h.Cs0 h.pp0 h.sq0 (by have := h.sqN; linarith) hprod

theorem fld_P_le {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g) :
    0 ≤ pp * sq ∧ pp * sq ≤ (N : ℝ) ^ 5 := by
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) h.hN
  have h1 : pp ≤ N := by have := h.ppN; linarith
  have h2 : sq ≤ N := by have := h.sqN; linarith
  refine ⟨mul_nonneg h.pp0 h.sq0.le, ?_⟩
  calc pp * sq ≤ N * N := mul_le_mul h1 h2 h.sq0.le (by linarith)
    _ = N ^ 2 := by ring
    _ ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)

theorem fld_hS {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g P : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g)
    (hP : P = pp * sq) : g * (4 * (N : ℝ) ^ 4 + P) ≤ 1 / 100 := by
  subst hP; exact lz_hS (pp * sq) (fld_P_le h).1 (fld_P_le h).2 h

theorem fld_hcurv {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g P p : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g)
    (hP : P = pp * sq) (hp : 2 ≤ p) : EC * g * (4 * (N : ℝ) ^ 4 + P) ^ 2 ≤ p / 2 := by
  subst hP
  have := lz_hcurv (pp * sq) (fld_P_le h).1 (fld_P_le h).2 h
  linarith

theorem fld_hεh {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g sB εh : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g)
    (hsB : sB = 4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g)))
    (hεh : εh = (16 * EC + 2 * EC * (Real.pi * ρ / 2)) * g * (4 * ((r : ℝ) + 8) * (Cs * (pp * sq))) ^ 2) :
    g⁻¹ * ((16 * EC + 2 * EC * (Real.pi * ρ / 2)) * sB ^ 2) ≤ εh := by
  subst hsB; subst hεh
  have hg := h.g0.ne'
  apply le_of_eq; field_simp

theorem fld_hBh {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g Fm sB Bh : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g)
    (hsq : sq = Real.sqrt N) (hFm : Fm = pp * sq * g) (hsB : sB = 4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g)))
    (hBh : Bh = pp + 1) :
    (g⁻¹ * Fm + g⁻¹ * ((16 * EC + 2 * EC * (Real.pi * ρ / 2) + 2 * EC * (Real.pi * ρ / 2)) * sB ^ 2)) /
      Real.sqrt N ≤ Bh := by
  subst hBh
  have hg := h.g0.ne'
  have hs0 : 0 < sq := h.sq0
  rw [← hsq]
  have hC2 := lz_hBh (16 * EC + 2 * EC * (Real.pi * ρ / 2) + 2 * EC * (Real.pi * ρ / 2))
    (by have := h.EC0; have := h.rho0; positivity) (lz_C2 h) h
  have e : g⁻¹ * Fm + g⁻¹ * ((16 * EC + 2 * EC * (Real.pi * ρ / 2) + 2 * EC * (Real.pi * ρ / 2)) * sB ^ 2) =
      pp * sq + (16 * EC + 2 * EC * (Real.pi * ρ / 2) + 2 * EC * (Real.pi * ρ / 2)) * g *
        (4 * ((r : ℝ) + 8) * (Cs * (pp * sq))) ^ 2 := by
    subst hFm; subst hsB; field_simp
  rw [e, div_le_iff₀ hs0]
  have hs1 : 1 ≤ sq := by
    rw [hsq]; apply Real.one_le_sqrt.mpr; exact le_trans (by norm_num) h.hN
  nlinarith [h.pp0]

theorem fld_hTS {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g t : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g)
    (ht : t = 4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g))) : TSmall R N κ Mm t EC ρ := by
  have hT0 : 0 ≤ 4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g)) := by
    have := h.Cs0; have := h.pp0; have := h.sq0; have := h.g0; have := h.rr0; positivity
  subst ht
  have := lz_TS (4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g))) hT0 (lz_sBle h) h
  unfold TSmall
  rw [Cube7.card_Bx]; push_cast
  exact this

theorem fld_hXK {N R r W ϱ : ℕ} {ρ EC κ Mm pp Cs sq g Fm : ℝ} (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g)
    (hFm : Fm = pp * sq * g) :
    (3 * ((N : ℝ) ^ 3 * (2 * (r : ℝ) + 1) ^ 3)) *
      (CzR ρ κ N * (Mm * (3 * ((Cube7.Bx R).card : ℝ) *
        (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * Fm)) *
        (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * Fm))))) ≤ ((N : ℝ) ^ 60) ^ 2 := by
  have hg := h.g0.ne'
  have e : g⁻¹ * Fm = pp * sq := by subst hFm; field_simp
  rw [e, Cube7.card_Bx]
  have := lz_hXK h
  unfold CzR
  push_cast
  calc _ = (3 * ((N : ℝ) ^ 3 * (2 * (r : ℝ) + 1) ^ 3)) * ((36 * (8 * Real.pi * ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3)) * (Mm * (3 * (2 * (R : ℝ) + 1) ^ 3 * (((N : ℝ) ^ 3 * (2 * ((r : ℝ) + 2) + 1) ^ 3) * 3 * (pp * sq)) * (((N : ℝ) ^ 3 * (2 * ((r : ℝ) + 2) + 1) ^ 3) * 3 * (pp * sq))))) := by ring
    _ ≤ _ := this
    _ = _ := by ring


end NumSat
end UVLean
