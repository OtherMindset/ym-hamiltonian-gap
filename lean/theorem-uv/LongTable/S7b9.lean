/- Section 7, job B (part 9): Lemma 7.1 collected.  No `sorry`. -/
import LongTable.S7b8
import LongTable.S7b6

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

noncomputable section
attribute [local instance] Classical.propDecidable

theorem mQ_add (W : ℕ) (Q Q' : Pos × Fin 3 → Pos × Fin 3 → ℝ) (u v : Pos × Fin 3) :
    mQ W (fun e e' => Q e e' + Q' e e') u v = mQ W Q u v + mQ W Q' u v := by
  unfold mQ Qbil
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e' _ => ?_)
  ring

theorem mQ_smul (W : ℕ) (Q : Pos × Fin 3 → Pos × Fin 3 → ℝ) (c : ℝ) (u v : Pos × Fin 3) :
    mQ W (fun e e' => c * Q e e') u v = c * mQ W Q u v := by
  unfold mQ Qbil
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e' _ => ?_)
  ring

/-- **Lemma 7.1** (linear `Rad` operator).  On the cube `{0..W}³` of `ℕ³`, let `Q` be a
symmetric matrix on the links of the cube such that the form `q(A) = Σ A Q A` is invariant under
`A ↦ A + dψ`, and `0 ≤ q(A) ≤ K ‖dA‖²` for every `A` supported on the cube.  Then
`q(A) = Σ_{u,v} (dA)(u) m(u,v) (dA)(v)` over the plaquettes `u,v` of the cube, with
`m = Radᵀ Q Rad` linear in `Q` (`mQ_add`, `mQ_smul`) and `|m(u,v)| ≤ (W+1)⁴ · 4K`. -/
theorem lemma71 (W : ℕ) (Q : Pos × Fin 3 → Pos × Fin 3 → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hsym : ∀ e e', Q e e' = Q e' e)
    (hinv : ∀ (A : RF) (ψ : ℕ → ℕ → ℕ → ℝ),
      Qbil W Q (fun a b c μ => A a b c μ + dpsi ψ a b c μ) (fun a b c μ => A a b c μ + dpsi ψ a b c μ) =
        Qbil W Q A A)
    (hq : ∀ A : RF, (∀ x, x ∉ CL W → ev A x = 0) →
      0 ≤ Qbil W Q A A ∧ Qbil W Q A A ≤ K * nrm2 W A) :
    (∀ A : RF, Qbil W Q A A =
      ∑ u ∈ CP W, ∑ v ∈ CP W, ev (fun a b c I => dR A a b c I) u * mQ W Q u v *
        ev (fun a b c I => dR A a b c I) v) ∧
    (∀ u v, |mQ W Q u v| ≤ ((W : ℝ) + 1) ^ 4 * (4 * K)) := by
  refine ⟨fun A => ?_, fun u v => ?_⟩
  · rw [form_Rad W Q hinv A, form_m]
  · refine mQ_bound W Q (4 * K) (by positivity) ?_ u v
    intro e he e' he'
    exact entry_le W Q K hK hsym hq e e' he he'

end
end Cube7
end Lat3
end UVLean
