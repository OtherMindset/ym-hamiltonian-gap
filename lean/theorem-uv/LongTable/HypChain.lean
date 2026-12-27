/- Theorem 8a: `HypH` and the levels along the chain, for any start datum (fixed `a`). -/
import LongTable.Chain8a
import LongTable.HypNum

open MeasureTheory Set Filter Topology UVLean.Poly

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section M
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

theorem hyp_chain (P : ℝ → ℝ) (hP : IsPolylog P) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ → ∀ (K : ℕ) (ch : Choice2 Lg), StepAt Lg K ch P a →
      (∀ i, 1 ≤ i → i ≤ Params.kk a → 1 ≤ ch.E.p i a) →
      ∀ (x1 : Datum Lg) (c1 : ℝ), InLevel Lg ch.E a 1 x1 →
        x1.η ≤ (Params.N1 a : ℝ) ^ 702 * Real.sqrt a →
        ∀ i, i + 1 ≤ Params.kk a →
          InLevel Lg ch.E a (i + 1) (iterD Lg ch a x1 c1 i).1 ∧
          (i + 1 < Params.kk a → HypH Lg a (Params.NN a) (iterD Lg ch a x1 c1 i).1) := by
  obtain ⟨a1, ha1, hnum⟩ := Params.hyp_numeric P hP kmax
  obtain ⟨a2, ha2, hsl⟩ := Params.slack_num
  refine ⟨min a1 a2, by positivity, fun a ha ha0 K ch hS hp1 x1 c1 hx1 hη1 => ?_⟩
  have haa1 : a < a1 := lt_of_lt_of_le ha0 (min_le_left _ _)
  have haa2 : a < a2 := lt_of_lt_of_le ha0 (min_le_right _ _)
  obtain ⟨ha1', hN16, hNle, hPN, hWm, hN1q⟩ := hnum a ha haa1
  set N : ℝ := (Params.NN a : ℝ) with hNdef
  set Pp : ℝ := |P a| with hPp
  set W : ℝ := 2 ^ 702 + 2 * Pp with hW
  set q : ℝ := a ^ ((46 : ℝ) / 100) with hq
  set τ : ℝ := a ^ ((eps : ℝ) / 5) with hτ
  have hPp0 : 0 ≤ Pp := abs_nonneg _
  have hW1 : 1 ≤ W := by
    have : (1 : ℝ) ≤ 2 ^ 702 := one_le_pow₀ (by norm_num)
    rw [hW]; exact le_add_of_le_of_nonneg this (by positivity)
  have hq0 : 0 ≤ q := Real.rpow_nonneg ha.le _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one ha.le ha1'.le (by norm_num [eps, n1])
  have hkk : Params.kk a ≤ kmax := Params.kk_le_kmax ha ha1'
  -- the invariant
  have key : ∀ i, i + 1 ≤ Params.kk a →
      InLevel Lg ch.E a (i + 1) (iterD Lg ch a x1 c1 i).1 ∧
      (iterD Lg ch a x1 c1 i).1.η ≤ W ^ (2 ^ (i + 1)) * q + N ^ 701 * Params.gg a (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨by simpa [iterD] using hx1, ?_⟩
      have h1 : x1.η ≤ 2 ^ 702 * q := hη1.trans hN1q
      have h2 : (2 : ℝ) ^ 702 * q ≤ W ^ (2 ^ (0 + 1)) * q := by
        apply mul_le_mul_of_nonneg_right _ hq0
        have : (2 : ℝ) ^ 702 ≤ W := by rw [hW]; linarith
        calc (2 : ℝ) ^ 702 ≤ W := this
          _ = W ^ 1 := (pow_one W).symm
          _ ≤ W ^ (2 ^ (0 + 1)) := pow_le_pow_right₀ hW1 (by norm_num)
      have h3 : 0 ≤ N ^ 701 * Params.gg a (0 + 1) := by
        have : 0 ≤ Params.gg a (0 + 1) := Real.sqrt_nonneg _
        positivity
      simp only [iterD]
      linarith
    | succ i ih =>
      intro hi
      obtain ⟨hIn, hbd⟩ := ih (by omega)
      set x := (iterD Lg ch a x1 c1 i).1 with hx
      have hlt : i + 1 < Params.kk a := by omega
      have hgeq : x.g = Params.gg a (i + 1) := hIn.2.2.2
      have hg0 : 0 ≤ Params.gg a (i + 1) := Real.sqrt_nonneg _
      have hpx : x.p = ch.E.p (i + 1) a := hIn.2.2.1
      have hη0 : 0 ≤ x.η := by
        apply Datum.eta_nonneg
        rw [hpx, hgeq]
        exact mul_nonneg (by linarith [hp1 (i + 1) (by omega) (by omega)]) hg0
      have hggle := Params.gg_le ha ha1' (i := i + 1) (by omega) (by omega)
      have hWm0 : 0 ≤ W ^ (2 ^ (i + 1)) := by positivity
      have hslack := hsl a ha haa2 N (Params.gg a (i + 1)) (W ^ (2 ^ (i + 1))) hN16 hNle hg0 hggle hWm0
        (hWm (i + 1) (by omega))
      have hH : HypH Lg a (Params.NN a) x := by
        unfold HypH Stmt.thetaOf
        rw [if_pos rfl, hgeq]
        refine le_trans ?_ hslack
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hbd' : x.η ≤ W ^ (2 ^ (i + 1)) * a ^ ((46 : ℝ) / 100) + N ^ 701 * Params.gg a (i + 1) := hbd
        linarith
      obtain ⟨hnxt, hηstep, _⟩ := hS (i + 1) (by omega) hlt x hIn hH
      refine ⟨hnxt, ?_⟩
      have hstep : (iterD Lg ch a x1 c1 (i + 1)).1.η ≤ Pp * x.η + N ^ 700 * Params.gg a (i + 1) + N ^ 700 * x.η ^ 2 := by
        have e : (iterD Lg ch a x1 c1 (i + 1)).1 = ch.nxt a (i + 1) x := rfl
        rw [e]
        have h1 : P a * x.η ≤ Pp * x.η := mul_le_mul_of_nonneg_right (le_abs_self _) hη0
        have := hηstep
        rw [hgeq] at this
        linarith
      have := EtaChain.eta_step (n := i + 1) (A := W ^ (2 ^ (i + 1)) * q) hN16 hPp0 hPN
        (by rw [hW]; exact le_add_of_nonneg_left (by positivity)) hW1 hq0 hτ1 hg0 hη0 rfl
        hslack hbd hstep
      rw [Params.gg_succ a ha (i + 1) (by omega)]
      exact this
  refine fun i hi => ⟨(key i hi).1, fun hlt => ?_⟩
  obtain ⟨hIn, hbd⟩ := key i hi
  set x := (iterD Lg ch a x1 c1 i).1 with hx
  have hgeq : x.g = Params.gg a (i + 1) := hIn.2.2.2
  have hg0 : 0 ≤ Params.gg a (i + 1) := Real.sqrt_nonneg _
  have hggle := Params.gg_le ha ha1' (i := i + 1) (by omega) (by omega)
  have hWm0 : 0 ≤ W ^ (2 ^ (i + 1)) := by positivity
  have hslack := hsl a ha haa2 N (Params.gg a (i + 1)) (W ^ (2 ^ (i + 1))) hN16 hNle hg0 hggle hWm0
    (hWm (i + 1) (by omega))
  unfold HypH Stmt.thetaOf
  rw [if_pos rfl, hgeq]
  refine le_trans ?_ hslack
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hbd' : x.η ≤ W ^ (2 ^ (i + 1)) * a ^ ((46 : ℝ) / 100) + N ^ 701 * Params.gg a (i + 1) := hbd
  linarith

end M
end Stmt2
end UVLean
