/- Reply 14: more facts on the parameters `r₁, r, k`. -/
import LongTable.Params

open Set

namespace UVLean
namespace Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- the total block exponent `r₁ + (k-1) r` is `≤ max((1-ε)ℓ, n₁ℓ+1)`. -/
theorem block_exp_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ((r1 a : ℝ) + ((kk a - 1 : ℕ) : ℝ) * rr a) ≤ max ((1 - (eps : ℝ)) * ell a) ((n1 : ℝ) * ell a + 1) := by
  obtain ⟨⟨hk1, hk2⟩, hmin⟩ := kk_spec ha ha1
  have hℓ := ell_pos ha ha1
  refine (block_count hℓ (r₁ := r1 a) (r := rr a) (k := kk a) ?_ ?_ ?_ hk1 ?_).2
  · exact Nat.le_ceil _
  · exact Nat.ceil_lt_add_one (by
      have : (0 : ℝ) ≤ n1 := by norm_num [n1]
      positivity)
  · exact Nat.le_ceil _
  · intro h2
    by_contra hcon
    push_neg at hcon
    have := hmin (kk a - 1) (by omega) (by
      exact hcon)
    omega

end Params
end UVLean
