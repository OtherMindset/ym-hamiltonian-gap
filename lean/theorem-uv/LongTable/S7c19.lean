/- Section 7, job C (part 19): linearity of `E`, the class data of `ω₁`, and the equality of the actions.
   No `sorry`. -/
import LongTable.S7c18
import LongTable.S7c5

open Finset MeasureTheory

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- `E` is linear in `(τ, σ)` -/
theorem EZ_lin (Lg : LieData G) (R : ℕ) (a b : ℝ) (τ₁ σ₁ τ₂ σ₂ : Fin 3 → ZP → ℝ)
    (hτ₁ : ∀ i d, τ₁ i d ≠ 0 → d ∈ Bx R) (hσ₁ : ∀ j d, σ₁ j d ≠ 0 → d ∈ Bx R)
    (hτ₂ : ∀ i d, τ₂ i d ≠ 0 → d ∈ Bx R) (hσ₂ : ∀ j d, σ₂ j d ≠ 0 → d ∈ Bx R)
    (L : ZC G) (q : ZP) :
    EZ Lg (fun i d => a * τ₁ i d + b * τ₂ i d) (fun j d => a * σ₁ j d + b * σ₂ j d) L q =
      a * EZ Lg τ₁ σ₁ L q + b * EZ Lg τ₂ σ₂ L q := by
  have h1 : ∀ i d, a * τ₁ i d + b * τ₂ i d ≠ 0 → d ∈ Bx R := by
    intro i d h
    by_contra hd
    apply h
    have e1 : τ₁ i d = 0 := by by_contra h'; exact hd (hτ₁ i d h')
    have e2 : τ₂ i d = 0 := by by_contra h'; exact hd (hτ₂ i d h')
    rw [e1, e2]; ring
  have h2 : ∀ j d, a * σ₁ j d + b * σ₂ j d ≠ 0 → d ∈ Bx R := by
    intro j d h
    by_contra hd
    apply h
    have e1 : σ₁ j d = 0 := by by_contra h'; exact hd (hσ₁ j d h')
    have e2 : σ₂ j d = 0 := by by_contra h'; exact hd (hσ₂ j d h')
    rw [e1, e2]; ring
  unfold EZ
  rw [EP_box _ _ R _ q h1 h2, EP_box τ₁ σ₁ R _ q hτ₁ hσ₁, EP_box τ₂ σ₂ R _ q hτ₂ hσ₂]
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem Ec_lin (Lg : LieData G) (R W : ℕ) (a b : ℝ) (τ₁ σ₁ τ₂ σ₂ : Fin 3 → ZP → ℝ)
    (hτ₁ : ∀ i d, τ₁ i d ≠ 0 → d ∈ Bx R) (hσ₁ : ∀ j d, σ₁ j d ≠ 0 → d ∈ Bx R)
    (hτ₂ : ∀ i d, τ₂ i d ≠ 0 → d ∈ Bx R) (hσ₂ : ∀ j d, σ₂ j d ≠ 0 → d ∈ Bx R)
    (q : ZP) (c : CubeLink W → G) :
    Ec Lg (fun i d => a * τ₁ i d + b * τ₂ i d) (fun j d => a * σ₁ j d + b * σ₂ j d) W q c =
      a * Ec Lg τ₁ σ₁ W q c + b * Ec Lg τ₂ σ₂ W q c :=
  EZ_lin Lg R a b τ₁ σ₁ τ₂ σ₂ hτ₁ hσ₁ hτ₂ hσ₂ _ q

end Cube7
end Lat3
end UVLean
