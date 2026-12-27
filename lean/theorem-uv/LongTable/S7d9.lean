/- Section 7, job D (part 9): Lemma 7.6 on a torus.  No `sorry`. -/
import LongTable.S7d8

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cov

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]

/-- Lemma 7.6 (covariant positivity) for `T = Ad (Tst U)`, as a finite sum over `d ∈ [-R,R]³`. -/
theorem lemma76 (Lg : LieData G) (E : LieEst Lg) (n : Tor) [∀ i, NeZero (n i)] (κ : ℝ) (R W : ℕ)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (hm : KernelOK κ R m) (hW1 : 1 ≤ W)
    (hW : 24 * κ ^ 2 * R * cR R ≤ W) (hn : ∀ i, W + R + 1 ≤ n i) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : 6 * R * W * E.C * s ≤ (8 * κ ^ 2 * cR R)⁻¹) (U : Conf n G)
    (hpl : ∀ z I, Lg.dist1 (hol U z I) ≤ s) (φ : Site n → Fin 3 → Lg.𝔤) :
    3 / (4 * κ) * sq φ ≤ qT R m (fun z d => Lg.Ad (Tst U z d)) φ ∧
      qT R m (fun z d => Lg.Ad (Tst U z d)) φ ≤ (κ + 1 / (4 * κ)) * sq φ := by
  obtain ⟨h, hh⟩ := frames Lg E n R W hW1 hn s _ hs0 hs U hpl
  exact cov_pos n κ R W m hm hW1 hW hn (fun z d => Lg.Ad (Tst U z d)) h hh φ

/-- the same, with the finsum over `d` of the action `Φ` -/
theorem lemma76_finsum (Lg : LieData G) (E : LieEst Lg) (n : Tor) [∀ i, NeZero (n i)] (κ : ℝ) (R W : ℕ)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (hm : KernelOK κ R m) (hW1 : 1 ≤ W)
    (hW : 24 * κ ^ 2 * R * cR R ≤ W) (hn : ∀ i, W + R + 1 ≤ n i) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : 6 * R * W * E.C * s ≤ (8 * κ ^ 2 * cR R)⁻¹) (U : Conf n G)
    (hpl : ∀ z I, Lg.dist1 (hol U z I) ≤ s) :
    3 / (4 * κ) * (∑ z : Site n, ∑ I : Fin 3, ‖Fch Lg U z I‖ ^ 2) ≤
      ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d : ZP,
        m I J d * inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) ∧
    ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d : ZP,
        m I J d * inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) ≤
      (κ + 1 / (4 * κ)) * (∑ z : Site n, ∑ I : Fin 3, ‖Fch Lg U z I‖ ^ 2) := by
  have e : ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d : ZP,
        m I J d * inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) =
      qT R m (fun z d => Lg.Ad (Tst U z d)) (fun z I => Fch Lg U z I) := by
    unfold qT
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl
      (fun J _ => ?_)))
    rw [finsum_eq_sum_of_support_subset _ (s := Bx R)]
    intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    by_contra h
    exact hd (by rw [kernel_support_bx hm I J d h]; simp)
  rw [e]
  exact lemma76 Lg E n κ R W m hm hW1 hW hn s hs0 hs U hpl (fun z I => Fch Lg U z I)

end Cov
end Lat3
end UVLean
