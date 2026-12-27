/- Section 7, job E (part 17): Plancherel for the kernel form on `(ℤ/M)³`.  No `sorry`. -/
import LongTable.S7e16

open Finset UVLean.Lat3.Cube7 ComplexConjugate Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

/-- the kernel form on the torus -/
def TF {M : ℕ} [NeZero M] (m : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (F : TZ M → Fin 3 → ℝ) : ℝ :=
  ∑ z, ∑ I, ∑ J, ∑ d ∈ Bx R, m I J d * F z I * F (shZ d z) J

/-- the Fourier coefficient of a vector field -/
noncomputable def Fv (M : ℕ) [NeZero M] (F : TZ M → Fin 3 → ℝ) (p : TZ M) : V3 :=
  fun I => fh M (fun z => F z I) p

theorem plancherel (M : ℕ) [NeZero M] (m : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (F : TZ M → Fin 3 → ℝ) :
    (M : ℝ) ^ 3 * TF m R F
      = ∑ p : TZ M, (bil (mhat m R (kk M (lift p))) (Fv M F p) (Fv M F p)).re := by
  obtain ⟨S, hS⟩ : ∃ S : Fin 3 → Fin 3 → ZP → ℝ, ∀ I J d, S I J d = ∑ z, F z I * F (shZ d z) J :=
    ⟨_, fun _ _ _ => rfl⟩
  have reorder : TF m R F = ∑ I, ∑ J, ∑ d ∈ Bx R, m I J d * S I J d := by
    unfold TF
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => by ring)
  have hIJd : ∀ I J d, (M : ℂ) ^ 3 * (S I J d : ℂ)
      = ∑ p : TZ M, conj (Fv M F p I) * Fv M F p J * ex (ph (kk M (lift p)) d) := by
    intro I J d
    rw [hS]
    exact fourier_bilin M (fun z => F z I) (fun z => F z J) d
  have key : (((M : ℝ) ^ 3 * TF m R F : ℝ) : ℂ)
      = ∑ p : TZ M, bil (mhat m R (kk M (lift p))) (Fv M F p) (Fv M F p) := by
    rw [reorder]
    push_cast
    have e1 : (M : ℂ) ^ 3 * ∑ I, ∑ J, ∑ d ∈ Bx R, (m I J d : ℂ) * (S I J d : ℂ)
        = ∑ I, ∑ J, ∑ d ∈ Bx R, (m I J d : ℂ) * ((M : ℂ) ^ 3 * (S I J d : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    rw [e1]
    simp only [hIJd]
    unfold bil mhat
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun d _ => by ring))
  have hre := congrArg Complex.re key
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  exact hre

theorem shZ_zero {M : ℕ} (z : TZ M) : shZ (0 : ZP) z = z := by
  funext l; simp [shZ]

theorem parseval (M : ℕ) [NeZero M] (F : TZ M → Fin 3 → ℝ) :
    (M : ℝ) ^ 3 * ∑ z, ∑ I, (F z I) ^ 2 = ∑ p : TZ M, nsq (Fv M F p) := by
  have h : ∀ I : Fin 3, (M : ℝ) ^ 3 * ∑ z, (F z I) ^ 2 = ∑ p : TZ M, ‖Fv M F p I‖ ^ 2 := by
    intro I
    have := fourier_bilin M (fun z => F z I) (fun z => F z I) 0
    have e0 : ∀ k : Fin 3 → ℝ, ex (ph k 0) = 1 := by intro k; simp [ph, ex]
    simp only [shZ_zero, e0, mul_one] at this
    have h2 : ∀ p : TZ M, conj (fh M (fun z => F z I) p) * fh M (fun z => F z I) p
        = ((‖Fv M F p I‖ ^ 2 : ℝ) : ℂ) := by
      intro p
      rw [Complex.conj_mul']; push_cast; rfl
    simp only [h2] at this
    have h3 := congrArg Complex.re this
    simp only [Complex.re_sum, Complex.ofReal_re] at h3
    have : ((M : ℂ) ^ 3 * ((∑ z, F z I * F z I : ℝ) : ℂ)).re = (M : ℝ) ^ 3 * ∑ z, (F z I) ^ 2 := by
      have : ((M : ℂ) ^ 3) = (((M : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
      congr 1
      exact Finset.sum_congr rfl (fun z _ => by ring)
    rw [← this]; exact h3
  calc (M : ℝ) ^ 3 * ∑ z, ∑ I, (F z I) ^ 2 = ∑ I, (M : ℝ) ^ 3 * ∑ z, (F z I) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ I, ∑ p : TZ M, ‖Fv M F p I‖ ^ 2 := Finset.sum_congr rfl (fun I _ => h I)
    _ = _ := by rw [Finset.sum_comm]; rfl

end SymE
end Lat3
end UVLean
