/- Section 7, job E (part 21): the kernel form and the norm on `ℤ³` equal those of the pushforward.  No `sorry`. -/
import LongTable.S7e20

open Finset UVLean.Lat3.Cube7 ComplexConjugate Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

theorem kernelForm_box (m : Fin 3 → Fin 3 → ZP → ℝ) (R B : ℕ)
    (hr : ∀ I J d, d ∉ Bx R → m I J d = 0) (φ : ZP × Fin 3 →₀ ℝ)
    (hB : ∀ u ∈ φ.support, u.1 ∈ Bx B) :
    kernelForm m φ = ∑ z ∈ Bx B, ∑ I, ∑ J, ∑ d ∈ Bx R, m I J d * φ (z, I) * φ (z + d, J) := by
  unfold kernelForm
  have h1 : ∀ z I J, (∑ᶠ d : ZP, m I J d * φ (z, I) * φ (z + d, J))
      = ∑ d ∈ Bx R, m I J d * φ (z, I) * φ (z + d, J) := by
    intro z I J
    refine finsum_eq_sum_of_support_subset _ ?_
    intro d hd
    by_contra hnot
    apply hd
    simp [hr I J d hnot]
  simp only [h1]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro z hz
  by_contra hnot
  apply hz
  have : ∀ I, φ (z, I) = 0 := by
    intro I
    by_contra hne
    exact hnot (hB _ (Finsupp.mem_support_iff.2 hne))
  simp [this]

theorem TF_fM (M : ℕ) [NeZero M] (B R : ℕ) (hM : 2 * B + R < M) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (φ : ZP × Fin 3 →₀ ℝ) (hB : ∀ u ∈ φ.support, u.1 ∈ Bx B) :
    TF m R (fM M B φ) = ∑ z ∈ Bx B, ∑ I, ∑ J, ∑ d ∈ Bx R, m I J d * φ (z, I) * φ (z + d, J) := by
  unfold TF
  have h1 : ∑ z : TZ M, ∑ I, ∑ J, ∑ d ∈ Bx R, m I J d * fM M B φ z I * fM M B φ (shZ d z) J
      = ∑ I, ∑ J, ∑ d ∈ Bx R, m I J d * ∑ z, fM M B φ z I * fM M B φ (shZ d z) J := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => by ring)
  rw [h1]
  have h2 : ∀ I J, ∀ d ∈ Bx R, m I J d * ∑ z, fM M B φ z I * fM M B φ (shZ d z) J
      = ∑ y ∈ Bx B, m I J d * φ (y, I) * φ (y + d, J) := by
    intro I J d hd
    rw [pair_torus M B R hM φ hB d hd I J, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  have h3 : ∀ I J, ∑ d ∈ Bx R, m I J d * ∑ z, fM M B φ z I * fM M B φ (shZ d z) J
      = ∑ d ∈ Bx R, ∑ y ∈ Bx B, m I J d * φ (y, I) * φ (y + d, J) :=
    fun I J => Finset.sum_congr rfl (fun d hd => h2 I J d hd)
  simp only [h3]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [Finset.sum_comm]

theorem sq_box (φ : ZP × Fin 3 →₀ ℝ) (B : ℕ) (hB : ∀ u ∈ φ.support, u.1 ∈ Bx B) :
    sqNorm φ = ∑ y ∈ Bx B, ∑ I, (φ (y, I)) ^ 2 := by
  unfold sqNorm Finsupp.sum
  rw [← Finset.sum_product']
  refine Finset.sum_subset ?_ ?_
  · intro u hu
    rw [Finset.mem_product]
    exact ⟨hB u hu, Finset.mem_univ _⟩
  · intro u _ hu
    have : φ u = 0 := by simpa using hu
    simp [this]

theorem sq_torus (M : ℕ) [NeZero M] (B : ℕ) (φ : ZP × Fin 3 →₀ ℝ) (hB : ∀ u ∈ φ.support, u.1 ∈ Bx B)
    (hM : 2 * B + 0 < M) :
    ∑ z : TZ M, ∑ I, (fM M B φ z I) ^ 2 = sqNorm φ := by
  rw [sq_box φ B hB, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  have h := sum_fM M B φ I (fun z => fM M B φ z I)
  simp only [sq]
  rw [h]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  have := fM_cs M B 0 hM φ hB y 0 hy (zero_mem_Bx 0) I
  simp only [add_zero] at this
  rw [this]

end SymE
end Lat3
end UVLean
