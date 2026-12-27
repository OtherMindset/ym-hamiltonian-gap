/- Section 7, job F (part 26): Lemma 7.3 (b), existence with bounds.  No `sorry`. -/
import LongTable.S7f25

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem lemma73b_exists {R : ℕ} {H : Fin 3 → Fin 3 → ZP → ℝ} (hH : ∀ i j, Sp R (H i j))
    (hsym : ∀ i j d, H i j d = H j i (-d))
    (hHD : ∀ i, dl (-eZ 0) (H i 0) + dl (-eZ 1) (H i 1) + dl (-eZ 2) (H i 2) = 0)
    {ε : ℝ} (hε : 0 ≤ ε) {M₀ : ℕ} (hyp : TorusB H R ε M₀) :
    (∀ i j d, nsym (n0B H) i j d = nsym (n0B H) j i (-d)) ∧
    (∀ i j, Sp (R + 2) (nsym (n0B H) i j)) ∧
    (∀ i j, Bd (3200 * (2 * ((R + 2 : ℕ) : ℝ) + 1) ^ 9 * ε) (nsym (n0B H) i j)) ∧
    (∀ (S : ℕ) (A : Fin 3 → ZP → ℝ), (∀ k, Sp S (A k)) →
      form H A A = form (nsym (n0B H)) (curlf A) (curlf A)) := by
  have hf := lemma73b_core hH hsym hHD hε hyp
  refine ⟨nsym_symm _, nsym_sp hf.n0, ?_, ?_⟩
  · have hb : ∀ i j, Bd (32 * ε) (H i j) := by
      intro i j d
      by_cases hd : d ∈ Bx R
      · exact H_bound H R ε hε M₀ hsym hyp i j d hd
      · rw [hH i j d hd]; simp; positivity
    have hn := n0B_bd hH hf (by positivity : (0:ℝ) ≤ 32 * ε) hb
    intro i j
    have := nsym_bd (R := R) (n := n0B H) (fun i j => by
      have := hn i j
      exact this) i j
    refine bd_mono (le_of_eq (by ring)) this
  · intro S A hA
    rw [form_nsym hf.n0 (curlf_sp hA), form_curl hf.n0 hA hA]
    unfold form
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [← hf.eq k l]

end SymF
end Lat3
end UVLean
