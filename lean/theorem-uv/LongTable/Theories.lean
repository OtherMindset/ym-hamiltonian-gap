/- Job B (reply 13): `ν₀(everything) = Z_m` in the two theories, and its distance to `Zfun` (with Job A). -/
import LongTable.Chain2
import LongTable.Chain3
import LongTable.SLModule8
import LongTable.Zpos

open MeasureTheory Set

namespace UVLean
namespace Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

/-- `nu0_univ` for arbitrary `N_t ≥ 1` and `S ≥ 1`. -/
theorem nu0_univ_gen (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam T : ℝ)
    (hT : 0 < T) (Nt S : ℕ) [NeZero Nt] (hS : 0 < S) [NeZero (Nt * S)]
    (hτ : 0 < T / ((Nt * S : ℕ) : ℝ)) :
    nu0 (L := L) D hK hP lam hτ (S - 1) Nt Set.univ = ENNReal.ofReal (Zm D lam T L (Nt * S)) := by
  obtain ⟨n, rfl⟩ : ∃ n, Nt = n + 1 := ⟨Nt - 1, by have := NeZero.ne Nt; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, S = j + 1 := ⟨S - 1, by omega⟩
  have e : j + 1 - 1 = j := by omega
  simp only [e]
  exact nu0_univ D hK hP hC lam T hT n j hτ

/-- The data of theory I (`p = j`) and theory II (`p = j + 1`): torus `(2^p L₀, 2^p L₀, 2^p M₀)`,
`λ = λ_p`, `T = M₀ c/√λ₀`, `S = S(τ_j)`, the same `S` in both. -/
theorem nu0_theory (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
    (K L₀ M₀ : ℕ) (hL : 0 < L₀) (hM : 0 < M₀) (c l0 : ℝ) (hc : 0 < c) (hl : 1 ≤ l0) (j p : ℕ)
    (hτ : 0 < tau c l0 j) :
    haveI : NeZero (2 ^ p * L₀) := ⟨by positivity⟩
    haveI : NeZero (2 ^ p * M₀) := ⟨by positivity⟩
    haveI : NeZero (2 ^ p * M₀ * Sfun (2 * K + 14) (tau c l0 j)) := ⟨by
      have : 0 < Sfun (2 * K + 14) (tau c l0 j) := by unfold Sfun; positivity
      positivity⟩
    ∀ hτ' : 0 < (M₀ * c / Real.sqrt l0) / (((2 ^ p * M₀ * Sfun (2 * K + 14) (tau c l0 j) : ℕ)) : ℝ),
      nu0 (L := 2 ^ p * L₀) D hK hP (lam l0 p) hτ' (Sfun (2 * K + 14) (tau c l0 j) - 1) (2 ^ p * M₀) Set.univ =
        ENNReal.ofReal (Zm D (lam l0 p) (M₀ * c / Real.sqrt l0) (2 ^ p * L₀)
          (2 ^ p * M₀ * Sfun (2 * K + 14) (tau c l0 j))) := by
  intro hτ'
  have hS : 0 < Sfun (2 * K + 14) (tau c l0 j) := by unfold Sfun; positivity
  have hs : 0 < Real.sqrt l0 := Real.sqrt_pos.2 (by linarith)
  have i1 : NeZero (2 ^ p * L₀) := ⟨by positivity⟩
  have i2 : NeZero (2 ^ p * M₀) := ⟨by positivity⟩
  have i3 : NeZero (2 ^ p * M₀ * Sfun (2 * K + 14) (tau c l0 j)) := ⟨by positivity⟩
  exact nu0_univ_gen (L := 2 ^ p * L₀) D hK hP hC _ _ (by positivity) (2 ^ p * M₀) _ hS hτ'


/-- **`ν₀(everything)` against `Z`, both theories**: with `SL` (Job A) for `D` and `K`, for all `L₀, M₀, c`
there is `a₀ > 0` such that for `λ₀ ∈ [1,4]` and `τ_j < a₀`, for `p = j` (theory I) and `p = j + 1`
(theory II), `|log ν₀(everything) − log Z| ≤ τ_j^K`. -/
theorem nu0_log_close (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (K : ℕ)
    (hSL : SLmod8 D K) (L₀ M₀ : ℕ) (hL : 0 < L₀) (hM : 0 < M₀) (c : ℝ) (hc : 0 < c) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ → ∀ p : ℕ, (p = j ∨ p = j + 1) →
      ∀ (hτ' : 0 < (M₀ * c / Real.sqrt l0) / (((2 ^ p * M₀ * Sfun (2 * K + 14) (tau c l0 j) : ℕ)) : ℝ)),
        haveI : NeZero (2 ^ p * L₀) := ⟨by positivity⟩
        haveI : NeZero (2 ^ p * M₀) := ⟨by positivity⟩
        |Real.log ((nu0 (L := 2 ^ p * L₀) D hK hP (lam l0 p) hτ' (Sfun (2 * K + 14) (tau c l0 j) - 1)
              (2 ^ p * M₀) Set.univ).toReal) -
          Real.log (Zfun D (lam l0 p) (2 ^ p * L₀) (M₀ * c / Real.sqrt l0))| ≤ (tau c l0 j) ^ K := by
  obtain ⟨a₀, ha₀, h⟩ := hSL L₀ M₀ hL hM c hc
  refine ⟨a₀, ha₀, fun l0 hl j hτ p hp hτ' => ?_⟩
  have hl1 : 1 ≤ l0 := hl.1
  have hτ0 : 0 < tau c l0 j := by
    unfold tau; have : 0 < Real.sqrt l0 := Real.sqrt_pos.2 (by linarith)
    positivity
  have i1 : NeZero (2 ^ p * L₀) := ⟨by positivity⟩
  have i2 : NeZero (2 ^ p * M₀) := ⟨by positivity⟩
  have hS : 0 < Sfun (2 * K + 14) (tau c l0 j) := by unfold Sfun; positivity
  have i3 : NeZero (2 ^ p * M₀ * Sfun (2 * K + 14) (tau c l0 j)) := ⟨by positivity⟩
  have hs : 0 < Real.sqrt l0 := Real.sqrt_pos.2 (by linarith)
  have hT : 0 < (M₀ : ℝ) * c / Real.sqrt l0 := by positivity
  have hmain := nu0_theory D hK hP hC K L₀ M₀ hL hM c l0 hc hl1 j p hτ0 hτ'
  rw [hmain, ENNReal.toReal_ofReal (Zm_pos D hK hP _ _ hT _).le]
  have := h l0 hl j hτ p hp i1
  rw [Zn_eq] at this
  exact this

end
end Chain
end UVLean

#print axioms UVLean.Chain.nu0_log_close
