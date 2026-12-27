/- Section 7, job C (part 22): `Lemma C` (absorb), in one statement.  No `sorry`. -/
import LongTable.S7c21

open Finset MeasureTheory

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- Lemma C.  Class data `(m, ω)` with `κ, R, η, p, g`, `p g ≤ 1/100`, a null kernel
`n = nulK τ σ` with `τ, σ` supported in `[-R,R]³` and bounded by `ν`; if `m - n` satisfies
`KernelOK κ₁ (2R+8)`, there is `ω₁` with `(m - n, ω₁)` class data with `κ₁, 2R+8` and
`η₁ = η + (Kc/2) ν p³ g`, and `Φ` agrees on every `U ∈ Dgood p g`, on every torus.
`ω₁` is the explicit function `omega1`. -/
theorem lemmaC (Lg : LieData G) (E : LieEst Lg) (E2 : LieEst2 Lg) (κ κ₁ : ℝ) (R : ℕ) (η p g ν : ℝ)
    (hp0 : 0 ≤ p) (hg0 : 0 < g) (hpg : p * g ≤ 1 / 100) (hν : 0 ≤ ν)
    (x : ClassData Lg κ R η p g)
    (τ σ : Fin 3 → ZP → ℝ) (hτ : ∀ i d, τ i d ≠ 0 → d ∈ Bx R) (hσ : ∀ j d, σ j d ≠ 0 → d ∈ Bx R)
    (hτν : ∀ i d, |τ i d| ≤ ν) (hσν : ∀ j d, |σ j d| ≤ ν)
    (hm₁ : KernelOK κ₁ (2 * R + 8) (fun I J d => x.m I J d - nulK τ σ I J d)) :
    ∃ x₁ : ClassData Lg κ₁ (2 * R + 8) (η + Kc E.C R (2 * R + 8) / 2 * ν * p ^ 3 * g) p g,
      x₁.m = (fun I J d => x.m I J d - nulK τ σ I J d) ∧
      x₁.ω = omega1 Lg (show R ≤ 2 * R + 8 by omega) p g x.ω τ σ (fun _ => ((R : ℤ) + 3)) ∧
      ∀ (n : Tor) [∀ i, NeZero (n i)] (U : Conf n G), U ∈ Dgood Lg n p g →
        Phi Lg g x₁.m x₁.ω U = Phi Lg g x.m x.ω U := by
  obtain ⟨x₁, h1, h2⟩ := classC Lg E E2 κ κ₁ R η p g ν hp0 hg0 hpg hν x τ σ hτ hσ hτν hσν hm₁
  refine ⟨x₁, h1, h2, fun n _ U hU => ?_⟩
  rw [h1, h2]
  exact Phi_eq Lg E E2 κ R η p g ν hp0 hg0 x τ σ hτ hσ U hU

/-- the case `n = 0`: change of range `R → 2R+8` -/
theorem lemmaC_range (Lg : LieData G) (E : LieEst Lg) (E2 : LieEst2 Lg) (κ κ₁ : ℝ) (R : ℕ)
    (η p g : ℝ) (hp0 : 0 ≤ p) (hg0 : 0 < g) (hpg : p * g ≤ 1 / 100)
    (x : ClassData Lg κ R η p g) (hm₁ : KernelOK κ₁ (2 * R + 8) x.m) :
    ∃ x₁ : ClassData Lg κ₁ (2 * R + 8) (η + Kc E.C R (2 * R + 8) / 2 * 0 * p ^ 3 * g) p g,
      x₁.m = x.m ∧
      ∀ (n : Tor) [∀ i, NeZero (n i)] (U : Conf n G), U ∈ Dgood Lg n p g →
        Phi Lg g x₁.m x₁.ω U = Phi Lg g x.m x.ω U := by
  have hz : (fun I J d => x.m I J d - nulK (fun _ _ => (0:ℝ)) (fun _ _ => (0:ℝ)) I J d) = x.m := by
    funext I J d; simp [nulK, Kn]
  obtain ⟨x₁, h1, -, h3⟩ := lemmaC Lg E E2 κ κ₁ R η p g 0 hp0 hg0 hpg le_rfl x
    (fun _ _ => 0) (fun _ _ => 0) (by simp) (by simp) (by simp) (by simp) (by rw [hz]; exact hm₁)
  exact ⟨x₁, by rw [h1, hz], h3⟩

end Cube7
end Lat3
end UVLean
