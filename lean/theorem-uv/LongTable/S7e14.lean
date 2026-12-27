/- Section 7, job E (part 14): step 1 of Lemma 7.2 — the transverse symbol inequality for all real `k`.  No `sorry`. -/
import LongTable.S7e13

open Finset UVLean.Lat3.Cube7 ComplexConjugate Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

theorem transverse_all (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K1 : ℝ) (M₀ : ℕ)
    (hyp : TorusHyp m₀ R K1 M₀) (k : Fin 3 → ℝ) (a : V3) :
    nsq (cross (dl k) a) / K1 ≤ (bil (mhat m₀ R k) (cross (dl k) a) (cross (dl k) a)).re := by
  have hcl : IsClosed {k : Fin 3 → ℝ | 0 ≤ (bil (mhat m₀ R k) (cross (dl k) a) (cross (dl k) a)).re
      - nsq (cross (dl k) a) / K1} :=
    isClosed_le continuous_const (cont_form m₀ R K1 a)
  obtain ⟨u, M, p, hM, hu, hlim⟩ := approx_kk k M₀
  have : k ∈ {k : Fin 3 → ℝ | 0 ≤ (bil (mhat m₀ R k) (cross (dl k) a) (cross (dl k) a)).re
      - nsq (cross (dl k) a) / K1} := by
    refine hcl.mem_of_tendsto hlim (Eventually.of_forall (fun j => ?_))
    haveI : NeZero (M j) := ⟨(hM j).2.ne'⟩
    simp only [Set.mem_setOf_eq]
    rw [hu j]
    have := planewave_ineq m₀ R K1 M₀ hyp (M j) (hM j).1 (p j) a
    linarith
  simpa [sub_nonneg] using this

theorem hT0_of_hyp (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K1 : ℝ) (M₀ : ℕ)
    (hyp : TorusHyp m₀ R K1 M₀) :
    ∀ (k : Fin 3 → ℝ) (w : V3), 0 < nsq (dl k) → dotv (dl k) w = 0 →
      nsq w / K1 ≤ (bil (mhat m₀ R k) w w).re := by
  intro k w hs hw
  obtain ⟨a, ha⟩ := exists_cross (dl k) w hs hw
  have := transverse_all m₀ R K1 M₀ hyp k a
  rwa [ha] at this

end SymE
end Lat3
end UVLean
