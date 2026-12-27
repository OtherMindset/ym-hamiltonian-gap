/- Section 7, job F (part 28): Lemma 7.3 (a), final statement.  No `sorry`. -/
import LongTable.S7f27

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem dl_eq_Kn (τ σ : Fin 3 → ZP → ℝ) (i j : Fin 3) :
    (dl (-eZ j) (τ i) - dl (eZ i) (σ j)) = Kn τ σ i j := by
  funext d
  simp only [Pi.sub_apply, dl, Kn, sub_eq_add_neg]
  ring

/-- Lemma 7.3 (a): a kernel `n` of range `R` with `⟨dA, n dA'⟩ = 0` for all finitely supported
`A, A'` is a null kernel `Kn τ σ`, with `τ = tauA n`, `σ = sigA n` of range `R + 2`,
bounded by `17 (2R+5)^4 N`. -/
theorem lemma73a {R : ℕ} {n : Fin 3 → Fin 3 → ZP → ℝ} (hn : ∀ i j, Sp R (n i j))
    (hform : ∀ (S : ℕ) (A A' : Fin 3 → ZP → ℝ), (∀ k, Sp S (A k)) → (∀ k, Sp S (A' k)) →
      form n (curlf A) (curlf A') = 0)
    {N : ℝ} (hN : 0 ≤ N) (hb : ∀ i j, Bd N (n i j)) :
    (∀ i j, n i j = Kn (tauA n) (sigA n) i j) ∧
    (∀ i, Sp (R + 2) (tauA n i)) ∧ (∀ j, Sp (R + 2) (sigA n j)) ∧
    (∀ i, Bd (17 * (2 * ((R + 2 : ℕ) : ℝ) + 1) ^ 4 * N) (tauA n i)) ∧
    (∀ j, Bd (17 * (2 * ((R + 2 : ℕ) : ℝ) + 1) ^ 4 * N) (sigA n j)) := by
  have hQ : ∀ k l, Qm n k l = 0 := Qm_zero_of_form hn hform
  obtain ⟨h1, h2, h3, -, -⟩ := lemma73a_core hn hQ
  obtain ⟨b1, b2⟩ := lemma73a_bd hn hQ hN hb
  refine ⟨fun i j => ?_, h2, fun j => sp_mono (by omega) (h3 j), b1, b2⟩
  rw [h1 i j, dl_eq_Kn]

/-- linearity of `n ↦ (τ, σ)` (sum) -/
theorem lemma73a_add {R : ℕ} {n n' : Fin 3 → Fin 3 → ZP → ℝ} (hn : ∀ i j, Sp R (n i j))
    (hn' : ∀ i j, Sp R (n' i j)) (hQ : ∀ k l, Qm n k l = 0) (hQ' : ∀ k l, Qm n' k l = 0) :
    (∀ i, tauA (fun i j => n i j + n' i j) i = tauA n i + tauA n' i) ∧
    (∀ j, sigA (fun i j => n i j + n' i j) j = sigA n j + sigA n' j) := by
  obtain ⟨-, -, -, hρ, hu⟩ := lemma73a_core hn hQ
  obtain ⟨-, -, -, hρ', hu'⟩ := lemma73a_core hn' hQ'
  exact ⟨fun i => tauA_add hn hn' hρ hρ' hu hu' i, fun j => sigA_add hn hn' hρ hρ' j⟩

/-- linearity of `n ↦ (τ, σ)` (scalar) -/
theorem lemma73a_smul {R : ℕ} {n : Fin 3 → Fin 3 → ZP → ℝ} (hn : ∀ i j, Sp R (n i j))
    (hQ : ∀ k l, Qm n k l = 0) (c : ℝ) :
    (∀ i, tauA (fun i j => c • n i j) i = c • tauA n i) ∧
    (∀ j, sigA (fun i j => c • n i j) j = c • sigA n j) := by
  obtain ⟨-, -, -, hρ, hu⟩ := lemma73a_core hn hQ
  exact ⟨fun i => tauA_smul hn hρ hu c i, fun j => sigA_smul hn hρ c j⟩

end SymF
end Lat3
end UVLean
