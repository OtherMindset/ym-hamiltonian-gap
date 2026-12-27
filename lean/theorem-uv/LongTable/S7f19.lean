/- Section 7, job F (part 19): Lemma 7.3 (b) without bounds.  No `sorry`. -/
import LongTable.S7f18

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem hHs_of_sym {H : Fin 3 → Fin 3 → ZP → ℝ}
    (hsym : ∀ i j d, H i j d = H j i (-d))
    (hHD : ∀ i, dl (-eZ 0) (H i 0) + dl (-eZ 1) (H i 1) + dl (-eZ 2) (H i 2) = 0) (j : Fin 3) :
    dl (eZ 0) (H 0 j) + dl (eZ 1) (H 1 j) + dl (eZ 2) (H 2 j) = 0 := by
  funext x
  have e := congrFun (hHD j) (-x)
  simp only [Pi.add_apply, Pi.zero_apply] at e ⊢
  have key : ∀ i : Fin 3, dl (eZ i) (H i j) x = dl (-eZ i) (H j i) (-x) := by
    intro i
    show H i j (x + eZ i) - H i j x = H j i (-x + -eZ i) - H j i (-x)
    rw [hsym i j (x + eZ i), hsym i j x]
    congr 2
    · congr 1; abel
  rw [key 0, key 1, key 2]
  exact e

theorem lemma73b_core {R : ℕ} {H : Fin 3 → Fin 3 → ZP → ℝ} (hH : ∀ i j, Sp R (H i j))
    (hsym : ∀ i j d, H i j d = H j i (-d))
    (hHD : ∀ i, dl (-eZ 0) (H i 0) + dl (-eZ 1) (H i 1) + dl (-eZ 2) (H i 2) = 0)
    {ε : ℝ} (hε : 0 ≤ ε) {M₀ : ℕ} (hyp : TorusB H R ε M₀) :
    AlgFacts R H := by
  have hHs := hHs_of_sym hsym hHD
  have hm := mom_zero H R ε hε M₀ hsym hyp
  obtain ⟨E0, E1, E2, hsa, hsb, hsc⟩ := K2N (H 0 0) (H 0 1) (H 0 2) (hH 0 0) (hH 0 1) (hH 0 2)
    (hHD 0)
  have htot : tot (MmB H 0 0) = 0 := by
    have h1 : MmB H 0 0 = -(K2a (-1) (H 0 1)) := rfl
    rw [h1]
    unfold tot
    show ∑ᶠ d, -(K2a (-1) (H 0 1) d) = 0
    rw [finsum_neg_distrib]
    have h2 := tot_K2a (hH 0 1) hsa
    unfold tot at h2
    rw [h2, mom2_eq_sum (hH 0 1), hm]; simp
  exact lemma73b_alg hH hHD hHs htot

end SymF
end Lat3
end UVLean
