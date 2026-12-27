/- Theorem 8a: eventual bounds from `EnvOK`, and small facts. -/
import LongTable.T2Bound

open MeasureTheory Set Filter Topology UVLean.Poly

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem env_bounds {E : Env} (hE : EnvOK E) {t : ℝ} (ht : 0 < t) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ → ∀ i, i ≤ kmax →
      |(E.R i a : ℝ)| ≤ a ^ (-t) ∧ |E.p i a| ≤ a ^ (-t) ∧ 1 ≤ E.p i a := by
  have h : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (kmax + 1),
      |(E.R i a : ℝ)| ≤ a ^ (-t) ∧ |E.p i a| ≤ a ^ (-t) ∧ 1 ≤ E.p i a := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hik : i ≤ kmax := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨_, hR, hp, hev⟩ := hE i hik
    filter_upwards [polylog_le hR ht, polylog_le hp ht, hev] with a h1 h2 h3
    exact ⟨h1, h2, h3.2⟩
  obtain ⟨a₀, ha₀, h'⟩ := exists_a0 h
  exact ⟨a₀, ha₀, fun a ha ha' i hi => h' a ha ha' i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))⟩

section M
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

theorem near_nonneg {x y : Datum Lg} {ζ : ℝ} (h : x.near Lg y ζ) : 0 ≤ ζ := by
  obtain ⟨_, h1, _⟩ := h
  exact (abs_nonneg _).trans (h1 0 0 0)

end M
end Stmt2
end UVLean
