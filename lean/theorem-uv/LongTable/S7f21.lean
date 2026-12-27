/- Section 7, job F (part 21): `Σ|curl A|² ≤ 16 Σ|A|²`, the bilinear form on tori and the
   single-link bound.  No `sorry`. -/
import LongTable.S7f20

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem sum_shZ {M : ℕ} [NeZero M] (d : ZP) (g : SymE.TZ M → ℝ) : ∑ z, g (SymE.shZ d z) = ∑ z, g z := by
  have := Fintype.sum_equiv (Equiv.addRight (fun l : Fin 3 => ((d l : ℤ) : ZMod M)))
    (fun z => g (z + fun l : Fin 3 => ((d l : ℤ) : ZMod M))) g (fun z => rfl)
  rw [← this]
  rfl

theorem sum_fin3_shift (k : Fin 3) (g : Fin 3 → ℝ) : ∑ I : Fin 3, g (I + k) = ∑ I : Fin 3, g I :=
  Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ => rfl)

theorem curl_sq_le {M : ℕ} [NeZero M] (A : SymE.TZ M → Fin 3 → ℝ) :
    ∑ z, ∑ I, (SymE.curlM A z I) ^ 2 ≤ 16 * ∑ z, ∑ J, (A z J) ^ 2 := by
  have key : ∀ z I, (SymE.curlM A z I) ^ 2 ≤ 4 * ((A (SymE.shZ (SymE.ev (I + 1)) z) (I + 2)) ^ 2
      + (A z (I + 2)) ^ 2 + (A (SymE.shZ (SymE.ev (I + 2)) z) (I + 1)) ^ 2 + (A z (I + 1)) ^ 2) := by
    intro z I
    unfold SymE.curlM
    nlinarith [sq_nonneg (A (SymE.shZ (SymE.ev (I + 1)) z) (I + 2) + A z (I + 2)),
      sq_nonneg (A (SymE.shZ (SymE.ev (I + 2)) z) (I + 1) + A z (I + 1)),
      sq_nonneg (A (SymE.shZ (SymE.ev (I + 1)) z) (I + 2) - A z (I + 2)
        - (A (SymE.shZ (SymE.ev (I + 2)) z) (I + 1) - A z (I + 1))),
      sq_nonneg (A (SymE.shZ (SymE.ev (I + 1)) z) (I + 2) + A z (I + 2)
        + (A (SymE.shZ (SymE.ev (I + 2)) z) (I + 1) + A z (I + 1))),
      sq_nonneg (A (SymE.shZ (SymE.ev (I + 1)) z) (I + 2) - A z (I + 2)
        + (A (SymE.shZ (SymE.ev (I + 2)) z) (I + 1) - A z (I + 1)))]
  calc ∑ z, ∑ I, (SymE.curlM A z I) ^ 2
      ≤ ∑ z, ∑ I, 4 * ((A (SymE.shZ (SymE.ev (I + 1)) z) (I + 2)) ^ 2
      + (A z (I + 2)) ^ 2 + (A (SymE.shZ (SymE.ev (I + 2)) z) (I + 1)) ^ 2 + (A z (I + 1)) ^ 2) :=
        Finset.sum_le_sum (fun z _ => Finset.sum_le_sum (fun I _ => key z I))
    _ = 16 * ∑ z, ∑ J, (A z J) ^ 2 := by
        have e1 : ∀ k : Fin 3, ∑ z : SymE.TZ M, ∑ I : Fin 3, (A z (I + k)) ^ 2
            = ∑ z : SymE.TZ M, ∑ J : Fin 3, (A z J) ^ 2 := fun k =>
          Finset.sum_congr rfl (fun z _ => sum_fin3_shift k (fun J => (A z J) ^ 2))
        have e2 : ∀ (k m : Fin 3), ∑ z : SymE.TZ M, ∑ I : Fin 3,
            (A (SymE.shZ (SymE.ev (I + m)) z) (I + k)) ^ 2 = ∑ z : SymE.TZ M, ∑ J : Fin 3, (A z J) ^ 2 := by
          intro k m
          rw [Finset.sum_comm]
          calc ∑ I : Fin 3, ∑ z : SymE.TZ M, (A (SymE.shZ (SymE.ev (I + m)) z) (I + k)) ^ 2
              = ∑ I : Fin 3, ∑ z : SymE.TZ M, (A z (I + k)) ^ 2 :=
                Finset.sum_congr rfl (fun I _ => sum_shZ (SymE.ev (I + m)) (fun z => (A z (I + k)) ^ 2))
            _ = ∑ z : SymE.TZ M, ∑ I : Fin 3, (A z (I + k)) ^ 2 := Finset.sum_comm
            _ = _ := e1 k
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [e2 2 1, e1 2, e2 1 2, e1 1]
        ring

end SymF
end Lat3
end UVLean
