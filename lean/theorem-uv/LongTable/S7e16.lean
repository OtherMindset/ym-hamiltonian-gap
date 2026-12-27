/- Section 7, job E (part 16): the Fourier transform on `(ℤ/M)³` and the bilinear Parseval identity.  No `sorry`. -/
import LongTable.S7e15

open Finset UVLean.Lat3.Cube7 ComplexConjugate Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

/-- Fourier coefficient `Σ_z f(z) conj(χ_p(z))` -/
noncomputable def fh (M : ℕ) [NeZero M] (f : TZ M → ℝ) (p : TZ M) : ℂ :=
  ∑ z, (f z : ℂ) * conj (psi M (lift p) z)

theorem psi_shift_expand (M : ℕ) [NeZero M] (q : Fin 3 → ℤ) (d : ZP) (z : TZ M) :
    psi M q z * ex (ph (kk M q) d) = psi M q (shZ d z) := (psi_shift M q d z).symm

theorem fourier_bilin (M : ℕ) [NeZero M] (f g : TZ M → ℝ) (d : ZP) :
    (M : ℂ) ^ 3 * ((∑ z, f z * g (shZ d z) : ℝ) : ℂ)
      = ∑ p : TZ M, conj (fh M f p) * fh M g p * ex (ph (kk M (lift p)) d) := by
  have h1 : ∀ p : TZ M, conj (fh M f p) * fh M g p * ex (ph (kk M (lift p)) d)
      = ∑ z, ∑ y, (f z : ℂ) * (g y : ℂ) * (psi M (lift p) (shZ d z) * conj (psi M (lift p) y)) := by
    intro p
    unfold fh
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [map_mul, Complex.conj_ofReal, Complex.conj_conj, ← psi_shift_expand]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ z : TZ M, ∑ p : TZ M, ∑ y, (f z : ℂ) * (g y : ℂ) * (psi M (lift p) (shZ d z) * conj (psi M (lift p) y))
      = (M : ℂ) ^ 3 * ((f z * g (shZ d z) : ℝ) : ℂ) := by
    intro z
    rw [Finset.sum_comm]
    have : ∀ y : TZ M, ∑ p : TZ M, (f z : ℂ) * (g y : ℂ) * (psi M (lift p) (shZ d z) * conj (psi M (lift p) y))
        = (f z : ℂ) * (g y : ℂ) * (if shZ d z = y then (M : ℂ) ^ 3 else 0) := by
      intro y
      rw [← Finset.mul_sum, orth_psi]
    simp only [this]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast; ring
  rw [Finset.sum_congr rfl (fun z _ => h2 z), ← Finset.mul_sum]
  push_cast; rfl

end SymE
end Lat3
end UVLean
