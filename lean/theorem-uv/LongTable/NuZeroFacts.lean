/- Theorem 8a: `ν₀(everything)` of both theories: positivity, exact value, closeness to `Z`. -/
import LongTable.ZetaChain

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section M
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem nuZero_univ_eq (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K L₀ M₀ : ℕ) (c l0 : ℝ) (j : ℕ)
    (θ : Bool) {tl : Chain.Tail} (hd : Chain.Head tl) (hH : HeadFor c l0 L₀ M₀ j θ hd)
    [NeZero (2 ^ (j + θ.toNat) * L₀)] [NeZero (2 ^ (j + θ.toNat) * M₀)]
    (h : 0 < (M₀ * c / Real.sqrt l0) / (((2 ^ (j + θ.toNat) * M₀ * Sfun (2 * K + 14) (tau c l0 j) : ℕ)) : ℝ)) :
    nuZero D hK hP K L₀ M₀ c l0 j θ hd Set.univ =
      Chain.nu0 (L := 2 ^ (j + θ.toNat) * L₀) D hK hP (lam l0 (j + θ.toNat)) h
        (Sfun (2 * K + 14) (tau c l0 j) - 1) (2 ^ (j + θ.toNat) * M₀) Set.univ := by
  have aux : ∀ (L Nt : ℕ) [NeZero L] [NeZero Nt], L = 2 ^ (j + θ.toNat) * L₀ → Nt = 2 ^ (j + θ.toNat) * M₀ →
      ∀ (h' : 0 < (M₀ * c / Real.sqrt l0) / (((Nt * Sfun (2 * K + 14) (tau c l0 j) : ℕ)) : ℝ)),
      (Chain.nu0 (L := L) D hK hP (lam l0 (j + θ.toNat)) h' (Sfun (2 * K + 14) (tau c l0 j) - 1) Nt Set.univ) =
      Chain.nu0 (L := 2 ^ (j + θ.toNat) * L₀) D hK hP (lam l0 (j + θ.toNat)) h
        (Sfun (2 * K + 14) (tau c l0 j) - 1) (2 ^ (j + θ.toNat) * M₀) Set.univ := by
    intro L Nt _ _ hL hNt h'
    subst hL hNt
    rfl
  have h' : 0 < (M₀ * c / Real.sqrt l0) / (((hd.Nt * Sfun (2 * K + 14) (tau c l0 j) : ℕ)) : ℝ) := by
    rw [hH.Nt_eq]; exact h
  unfold nuZero
  rw [dif_pos h']
  exact aux hd.L hd.Nt hH.L_eq hH.Nt_eq h'

theorem nuZero_facts (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (K : ℕ)
    (hSL : SLmod8 D K) (L₀ M₀ : ℕ) (hL : 0 < L₀) (hM : 0 < M₀) (c : ℝ) (hc : 0 < c) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ → ∀ (θ : Bool) (tl : Chain.Tail)
      (hd : Chain.Head tl), HeadFor c l0 L₀ M₀ j θ hd →
      0 < (nuZero D hK hP K L₀ M₀ c l0 j θ hd Set.univ).toReal ∧
      nuZero D hK hP K L₀ M₀ c l0 j θ hd Set.univ =
        ENNReal.ofReal (nuZero D hK hP K L₀ M₀ c l0 j θ hd Set.univ).toReal ∧
      |Real.log (nuZero D hK hP K L₀ M₀ c l0 j θ hd Set.univ).toReal -
        Real.log (Zfun D (lam l0 (j + θ.toNat)) (2 ^ (j + θ.toNat) * L₀) (M₀ * c / Real.sqrt l0))| ≤
        (tau c l0 j) ^ K := by
  obtain ⟨a₀, ha₀, hclose⟩ := Chain.nu0_log_close D hK hP hC K hSL L₀ M₀ hL hM c hc
  refine ⟨a₀, ha₀, fun l0 hl j hτ θ tl hd hH => ?_⟩
  have hl1 : 1 ≤ l0 := hl.1
  have hτ0 : 0 < tau c l0 j := by
    unfold tau; have : 0 < Real.sqrt l0 := Real.sqrt_pos.2 (by linarith)
    positivity
  have hS : 0 < Sfun (2 * K + 14) (tau c l0 j) := by unfold Sfun; positivity
  have hs : 0 < Real.sqrt l0 := Real.sqrt_pos.2 (by linarith)
  have hT : 0 < (M₀ : ℝ) * c / Real.sqrt l0 := by positivity
  have hτ' : 0 < (M₀ * c / Real.sqrt l0) / (((2 ^ (j + θ.toNat) * M₀ * Sfun (2 * K + 14) (tau c l0 j) : ℕ)) : ℝ) := by
    positivity
  have hp : (j + θ.toNat = j ∨ j + θ.toNat = j + 1) := by cases θ <;> simp
  have i1 : NeZero (2 ^ (j + θ.toNat) * L₀) := ⟨by positivity⟩
  have i2 : NeZero (2 ^ (j + θ.toNat) * M₀) := ⟨by positivity⟩
  have i3 : NeZero (2 ^ (j + θ.toNat) * M₀ * Sfun (2 * K + 14) (tau c l0 j)) := ⟨by positivity⟩
  have e := nuZero_univ_eq D hK hP K L₀ M₀ c l0 j θ hd hH hτ'
  have hmain := Chain.nu0_theory D hK hP hC K L₀ M₀ hL hM c l0 hc hl1 j (j + θ.toNat) hτ0 hτ'
  have hZ := Zm_pos D hK hP (L := 2 ^ (j + θ.toNat) * L₀) (lam l0 (j + θ.toNat)) _ hT
    (2 ^ (j + θ.toNat) * M₀ * Sfun (2 * K + 14) (tau c l0 j))
  have hval : nuZero D hK hP K L₀ M₀ c l0 j θ hd Set.univ = ENNReal.ofReal
      (Zm D (lam l0 (j + θ.toNat)) (M₀ * c / Real.sqrt l0) (2 ^ (j + θ.toNat) * L₀)
        (2 ^ (j + θ.toNat) * M₀ * Sfun (2 * K + 14) (tau c l0 j))) := by
    rw [e]; exact hmain
  have hcl := hclose l0 hl j hτ (j + θ.toNat) hp hτ'
  rw [← e] at hcl
  refine ⟨?_, ?_, ?_⟩
  · rw [hval, ENNReal.toReal_ofReal hZ.le]; exact hZ
  · rw [hval, ENNReal.toReal_ofReal hZ.le]
  · exact hcl

end M
end Stmt2
end UVLean
