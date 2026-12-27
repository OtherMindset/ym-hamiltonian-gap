/- Job A (reply 13), corollary for module 8: `SL` with `S(a)` sub-steps, both theories. -/
import LongTable.SLUnif
import LongTable.Assembly
import Mathlib.Analysis.SpecialFunctions.Log.Base

open MeasureTheory Set

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `S(a) = 2^{⌈C_S log₂(2/a)⌉}` (module 7b). -/
noncomputable def Sfun (CS : ℕ) (a : ℝ) : ℕ := 2 ^ ⌈(CS : ℝ) * Real.logb 2 (2 / a)⌉₊

theorem Sfun_ge (CS : ℕ) {a : ℝ} (ha : 0 < a) : (2 / a) ^ CS ≤ (Sfun CS a : ℝ) := by
  have hy : 0 < 2 / a := by positivity
  have h1 : (2 / a) ^ CS = (2 : ℝ) ^ ((CS : ℝ) * Real.logb 2 (2 / a)) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hy, Real.rpow_natCast]
  rw [h1]
  unfold Sfun
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

theorem arith_chain {C x r s W A u : ℝ} (K : ℕ) (hC : 0 ≤ C) (hx0 : 0 ≤ x) (hx : x ≤ W * u ^ 4)
    (hr0 : 0 ≤ r) (hr : r ≤ A) (hs : u ^ (K + 7) ≤ s) (hu : 1 ≤ u) (hQ : C * W * A ≤ u ^ 3)
    (hW : 0 ≤ W) (hA : 0 ≤ A) : C * x * r / s ≤ (u ^ K)⁻¹ := by
  have hu0 : 0 < u := by linarith
  have hpos : 0 < u ^ (K + 7) := by positivity
  have hs0 : 0 < s := lt_of_lt_of_le hpos hs
  rw [div_le_iff₀ hs0]
  have h1 : C * x * r ≤ C * (W * u ^ 4) * A := by
    have : x * r ≤ (W * u ^ 4) * A := mul_le_mul hx hr hr0 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this hC]
  have h2 : C * (W * u ^ 4) * A = (C * W * A) * u ^ 4 := by ring
  have h3 : (C * W * A) * u ^ 4 ≤ u ^ 3 * u ^ 4 := mul_le_mul_of_nonneg_right hQ (by positivity)
  have e : u ^ 7 = (u ^ K)⁻¹ * u ^ (K + 7) := by
    have : (u ^ K) ≠ 0 := by positivity
    rw [pow_add]; field_simp
  calc C * x * r ≤ u ^ 3 * u ^ 4 := h1.trans (h2 ▸ h3)
    _ = u ^ 7 := by ring
    _ = (u ^ K)⁻¹ * u ^ (K + 7) := e
    _ ≤ (u ^ K)⁻¹ * s := mul_le_mul_of_nonneg_left hs (by positivity)


/-- The data of the corollary: `τ_j = τ₀ / 2^j`, `τ₀ = c/√λ₀`. -/
noncomputable def tau (c l0 : ℝ) (j : ℕ) : ℝ := c / Real.sqrt l0 / 2 ^ j

/-- The statement `SL` of module 8, for the gauge datum `D` and exponent `K` (`C_S = 2K+14`). -/
def SLmod8 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (D : Gauge G) (K : ℕ) : Prop :=
  ∀ (L₀ M₀ : ℕ), 0 < L₀ → 0 < M₀ → ∀ c : ℝ, 0 < c → ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ →
        (∀ p : ℕ, p = j ∨ p = j + 1 →
          ∀ (_ : NeZero (2 ^ p * L₀)),
          |Real.log (Zn D (lam l0 p) (M₀ * c / Real.sqrt l0) (2 ^ p * L₀)
              (2 ^ p * M₀ * Sfun (2 * K + 14) (tau c l0 j)))
            - Real.log (Zfun D (lam l0 p) (2 ^ p * L₀) (M₀ * c / Real.sqrt l0))| ≤ (tau c l0 j) ^ K) 

set_option maxHeartbeats 1000000 in
/-- **`SL` for module 8** (reply 13, Job A), from the uniform Lemma SL.
Hypothesis: the uniform form of Lemma SL for `D` (proved for `U1`, `SU2` below).
Both theories use the same `S(a)`, `a = τ_j`. -/
theorem SL_module8 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (D : Gauge G)
    (hSL : ∀ T₁ T₂ : ℝ, 0 < T₁ → T₁ ≤ T₂ → ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Icc T₁ T₂, ∀ (L : ℕ) [NeZero L]
      (lam : ℝ), 0 ≤ lam → ∀ m : ℕ, 2 ≤ m → 2 * T₂ ≤ m →
      |Real.log (Zn D lam T L m) - Real.log (Zfun D lam L T)| ≤
        C * lam * (L : ℝ) ^ 2 * Real.sqrt (1 + lam * T / m) / Real.sqrt m)
    (K : ℕ) :
    SLmod8 D K := by
  unfold SLmod8
  intro L₀ M₀ hL hM c hc
  have hL' : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL
  have hM' : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM
  have hMc : 0 < (M₀ : ℝ) * c := by positivity
  obtain ⟨C, hC0, hC⟩ := hSL ((M₀ : ℝ) * c / 2) ((M₀ : ℝ) * c) (by positivity) (by linarith)
  set W : ℝ := 64 * c ^ 4 * (L₀ : ℝ) ^ 2 with hW
  set A : ℝ := Real.sqrt (1 + 2 * c ^ 2) with hA
  have hW0 : 0 ≤ W := by positivity
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  set Q : ℝ := C * W * A with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨1 / (Q + 2 * c + 2), by positivity, ?_⟩
  intro l0 hl j hτ p hp hNZ
  obtain ⟨hl1, hl4⟩ := hl
  have hs1 : 1 ≤ Real.sqrt l0 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hl1
  have hs2 : Real.sqrt l0 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hl4
  have hsl : Real.sqrt l0 * Real.sqrt l0 = l0 := Real.mul_self_sqrt (by linarith)
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  set τ : ℝ := tau c l0 j with hτdef
  have hτ0 : 0 < τ := by
    rw [hτdef]; unfold tau; positivity
  have hτ1 : τ * 2 ^ j = c / Real.sqrt l0 := by
    rw [hτdef]; unfold tau; field_simp
  set u : ℝ := τ⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hτ0
  have huτ : u * τ = 1 := inv_mul_cancel₀ hτ0.ne'
  have hu_big : Q + 2 * c + 2 ≤ u := by
    have : τ < 1 / (Q + 2 * c + 2) := hτ
    rw [hu, ← one_div]
    have hpos : 0 < Q + 2 * c + 2 := by positivity
    rw [lt_div_iff₀ hpos] at this
    rw [le_div_iff₀ hτ0]; linarith
  have hu1 : 1 ≤ u := by linarith
  -- size of 2^j and 2^p
  have h2jle : (2 : ℝ) ^ j ≤ c * u := by
    have : (2 : ℝ) ^ j = c / Real.sqrt l0 * u := by
      have : (2 : ℝ) ^ j = (τ * 2 ^ j) * u := by
        calc (2 : ℝ) ^ j = (u * τ) * 2 ^ j := by rw [huτ, one_mul]
          _ = _ := by ring
      rw [this, hτ1]
    rw [this]
    have : c / Real.sqrt l0 ≤ c := div_le_self hc.le hs1
    nlinarith
  have h2p : (2 : ℝ) ^ p ≤ 2 * (c * u) := by
    rcases hp with rfl | rfl
    · nlinarith [h2jle, hc, hu0, mul_pos hc hu0]
    · rw [pow_succ]; nlinarith [h2jle]
  have h2p1 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  -- S
  have hS : (2 * u) ^ (2 * K + 14) ≤ (Sfun (2 * K + 14) τ : ℝ) := by
    have := Sfun_ge (2 * K + 14) hτ0
    have e : 2 / τ = 2 * u := by rw [hu]; field_simp
    rw [e] at this
    push_cast at this
    exact this
  set S : ℝ := (Sfun (2 * K + 14) τ : ℝ) with hSdef
  have hSu : 2 * u ≤ S := by
    refine le_trans ?_ hS
    exact le_self_pow₀ (by linarith) (by omega)
  have hS0 : 0 < S := by linarith
  have hmS : S ≤ 2 ^ p * M₀ * S := by
    have : (1 : ℝ) ≤ 2 ^ p * M₀ := by nlinarith
    nlinarith
  -- the instance of the SL
  have hT : (M₀ : ℝ) * c / Real.sqrt l0 ∈ Icc ((M₀ : ℝ) * c / 2) ((M₀ : ℝ) * c) := by
    constructor
    · exact div_le_div_of_nonneg_left hMc.le (by linarith) hs2
    · exact div_le_self hMc.le hs1
  have hmc2 : 2 * ((M₀ : ℝ) * c) ≤ ((2 ^ p * M₀ * Sfun (2 * K + 14) τ : ℕ) : ℝ) := by
    push_cast
    rw [← hSdef]
    have h1 : 2 * c ≤ S := by linarith
    have h2 : (2 * c) * M₀ ≤ S * M₀ := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : S * M₀ ≤ 2 ^ p * M₀ * S := by
      have := mul_le_mul_of_nonneg_right h2p1 (show 0 ≤ (M₀ : ℝ) * S by positivity)
      linarith
    linarith
  have hm2 : 2 ≤ 2 ^ p * M₀ * Sfun (2 * K + 14) τ := by
    have : (2 : ℝ) ≤ ((2 ^ p * M₀ * Sfun (2 * K + 14) τ : ℕ) : ℝ) := by
      push_cast; rw [← hSdef]; linarith
    exact_mod_cast this
  have hlam0 : 0 ≤ lam l0 p := by unfold lam; positivity
  have hmain := hC _ hT (2 ^ p * L₀) (lam l0 p) hlam0 _ hm2 hmc2
  refine hmain.trans ?_
  have hτK : τ ^ K = (u ^ K)⁻¹ := by rw [hu, inv_pow, inv_inv]
  rw [hτK]
  set m : ℝ := ((2 ^ p * M₀ * Sfun (2 * K + 14) τ : ℕ) : ℝ) with hm
  have hmeq : m = 2 ^ p * M₀ * S := by rw [hm]; push_cast; rfl
  have hm_pos : 0 < m := by rw [hmeq]; positivity
  have hLcast : (((2 ^ p * L₀ : ℕ)) : ℝ) = 2 ^ p * L₀ := by push_cast; rfl
  have hlam : lam l0 p = (2 ^ p) ^ 2 * l0 := by unfold lam; rw [← pow_mul, mul_comm p 2, pow_mul]; norm_num
  have e1 : C * lam l0 p * (((2 ^ p * L₀ : ℕ)) : ℝ) ^ 2 * Real.sqrt (1 + lam l0 p * ((M₀ : ℝ) * c / Real.sqrt l0) / m) /
      Real.sqrt m = C * (lam l0 p * (((2 ^ p * L₀ : ℕ)) : ℝ) ^ 2) * Real.sqrt (1 + lam l0 p * ((M₀ : ℝ) * c / Real.sqrt l0) / m) /
      Real.sqrt m := by ring
  rw [e1]
  refine arith_chain K hC0 (mul_nonneg hlam0 (sq_nonneg _)) ?_ (Real.sqrt_nonneg _) ?_ ?_ hu1 ?_ hW0 hA0
  · -- x ≤ W u^4
    rw [hLcast, hlam]
    have h4 : (2 : ℝ) ^ p ≤ 2 * (c * u) := h2p
    have : ((2 : ℝ) ^ p) ^ 4 ≤ (2 * (c * u)) ^ 4 := pow_le_pow_left₀ (by positivity) h4 4
    calc ((2 : ℝ) ^ p) ^ 2 * l0 * (2 ^ p * L₀) ^ 2 = ((2 : ℝ) ^ p) ^ 4 * l0 * (L₀ : ℝ) ^ 2 := by ring
      _ ≤ (2 * (c * u)) ^ 4 * 4 * (L₀ : ℝ) ^ 2 := by
          have : ((2 : ℝ) ^ p) ^ 4 * l0 ≤ (2 * (c * u)) ^ 4 * 4 :=
            mul_le_mul this hl4 (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = W * u ^ 4 := by rw [hW]; ring
  · -- sqrt(1 + X) ≤ A
    rw [hA]
    apply Real.sqrt_le_sqrt
    have hX : lam l0 p * ((M₀ : ℝ) * c / Real.sqrt l0) / m ≤ 2 * c ^ 2 := by
      have hnum : lam l0 p * ((M₀ : ℝ) * c / Real.sqrt l0) = (2 ^ p) ^ 2 * M₀ * c * Real.sqrt l0 := by
        rw [hlam]
        have : l0 / Real.sqrt l0 = Real.sqrt l0 := by
          rw [div_eq_iff (by linarith)]; exact hsl.symm
        calc ((2 : ℝ) ^ p) ^ 2 * l0 * (M₀ * c / Real.sqrt l0)
            = ((2 : ℝ) ^ p) ^ 2 * M₀ * c * (l0 / Real.sqrt l0) := by ring
          _ = _ := by rw [this]
      rw [hnum, hmeq, div_le_iff₀ (by positivity)]
      have h5 : (2 : ℝ) ^ p * (c * Real.sqrt l0) ≤ 2 * (c * u) * (c * 2) :=
        mul_le_mul h2p (mul_le_mul_of_nonneg_left hs2 hc.le) (by positivity) (by positivity)
      have h6 : 2 * (c * u) * (c * 2) ≤ 2 * c ^ 2 * S := by
        have := mul_le_mul_of_nonneg_left hSu (sq_nonneg c)
        have e : 2 * (c * u) * (c * 2) = 2 * (c ^ 2 * (2 * u)) := by ring
        rw [e]; linarith
      calc ((2 : ℝ) ^ p) ^ 2 * M₀ * c * Real.sqrt l0
          = (2 : ℝ) ^ p * M₀ * ((2 : ℝ) ^ p * (c * Real.sqrt l0)) := by ring
        _ ≤ (2 : ℝ) ^ p * M₀ * (2 * c ^ 2 * S) :=
            mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity)
        _ = 2 * c ^ 2 * (2 ^ p * M₀ * S) := by ring
    linarith
  · -- u^(K+7) ≤ sqrt m
    rw [Real.le_sqrt (pow_nonneg hu0.le _)]
    have h7 : (u ^ (K + 7)) ^ 2 ≤ S := by
      refine le_trans ?_ hS
      have : (2 * u) ^ (2 * K + 14) = ((2 * u) ^ (K + 7)) ^ 2 := by rw [← pow_mul]; congr 1; ring
      rw [this]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [mul_pow]
      have : (1 : ℝ) ≤ 2 ^ (K + 7) := one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_left (pow_nonneg hu0.le _) this
    rw [hmeq]
    refine h7.trans (hmS)
    exact hm_pos.le
  · -- C W A ≤ u^3
    have : u ≤ u ^ 3 := le_self_pow₀ hu1 (by norm_num)
    show Q ≤ u ^ 3
    linarith


theorem SL_module8_U1 (K : ℕ) : SLmod8 U1 K := SL_module8 U1
  (fun T₁ T₂ h1 h12 => by
    obtain ⟨C, hC0, hC⟩ := SL_U1_unif h1 h12
    exact ⟨C, hC0, fun T hT L _ lam hl m hm _ => hC T hT L lam hl m hm⟩) K

theorem SL_module8_SU2 (K : ℕ) : SLmod8 SU2 K := SL_module8 SU2 (fun T₁ T₂ h1 h12 => SL_SU2_unif h1 h12) K

end UVLean

#print axioms UVLean.SL_generic_unif
#print axioms UVLean.SL_module8_U1
#print axioms UVLean.SL_module8_SU2
