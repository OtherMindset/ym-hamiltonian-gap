/- Section 7, job E (part 18): the kernel `D_i* D_j` and its symbol.  No `sorry`. -/
import LongTable.S7e17
import LongTable.S7d2

open Finset UVLean.Lat3.Cube7 ComplexConjugate Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

/-- the kernel of `D_i* D_j`, i.e. of `φ ↦ Σ_x (Σ_i D_iφ_i)²`:
`dd I J d = [d = e_J - e_I] - [d = -e_I] - [d = e_J] + [d = 0]` -/
noncomputable def ddk (I J : Fin 3) (d : ZP) : ℝ :=
  (if d = ev J - ev I then 1 else 0) - (if d = -ev I then 1 else 0)
    - (if d = ev J then 1 else 0) + (if d = 0 then 1 else 0)

theorem ev_mem_Bx (R : ℕ) (hR : 1 ≤ R) (j : Fin 3) : ev j ∈ Bx R := by
  rw [mem_Bx]; intro k; unfold ev; simp only [Pi.single_apply]; split_ifs <;> omega

theorem neg_ev_mem_Bx (R : ℕ) (hR : 1 ≤ R) (j : Fin 3) : -ev j ∈ Bx R := by
  rw [mem_Bx]; intro k; unfold ev; simp only [Pi.neg_apply, Pi.single_apply]; split_ifs <;> omega

theorem diff_ev_mem_Bx (R : ℕ) (hR : 1 ≤ R) (i j : Fin 3) : ev j - ev i ∈ Bx R := by
  rw [mem_Bx]; intro k; unfold ev; simp only [Pi.sub_apply, Pi.single_apply]; split_ifs <;> omega

theorem zero_mem_Bx (R : ℕ) : (0 : ZP) ∈ Bx R := by
  rw [mem_Bx]; intro k; simp

theorem ddk_symm (I J : Fin 3) (d : ZP) : ddk I J d = ddk J I (-d) := by
  unfold ddk
  have h1 : (-d = ev I - ev J) ↔ (d = ev J - ev I) := by
    constructor <;> intro h
    · have := congrArg Neg.neg h; simp at this; rw [this]
    · rw [h]; abel
  have h2 : (-d = -ev J) ↔ (d = ev J) := by simp
  have h3 : (-d = ev I) ↔ (d = -ev I) := by
    constructor <;> intro h
    · have := congrArg Neg.neg h; simpa using this
    · rw [h]; simp
  have h4 : (-d = 0) ↔ (d = 0) := by simp
  simp only [h1, h2, h3, h4]
  ring

theorem ddk_support (I J : Fin 3) (d : ZP) (h : ddk I J d ≠ 0) :
    d = ev J - ev I ∨ d = -ev I ∨ d = ev J ∨ d = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, b, c, e⟩ := hcon
  apply h
  unfold ddk
  simp [a, b, c, e]

theorem mhat_ddk (R : ℕ) (hR : 1 ≤ R) (k : Fin 3 → ℝ) (I J : Fin 3) :
    mhat (fun I J d => (ddk I J d)) R k I J = conj (dl k I) * dl k J := by
  unfold mhat ddk
  simp only [Complex.ofReal_sub, Complex.ofReal_add, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs : ∀ (a : ZP), a ∈ Bx R → ∑ d ∈ Bx R, (((if d = a then (1:ℝ) else 0 : ℝ)) : ℂ) * ex (ph k d) = ex (ph k a) := by
    intro a ha
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Bx R) a, if_pos ha]
  rw [hs _ (diff_ev_mem_Bx R hR I J), hs _ (neg_ev_mem_Bx R hR I), hs _ (ev_mem_Bx R hR J),
    hs _ (zero_mem_Bx R)]
  have e0 : ph k 0 = 0 := by simp [ph]
  have eJ : ph k (ev J) = k J := by unfold ph ev; simp [Pi.single_apply]
  have eI : ph k (-ev I) = - k I := by rw [ph_neg]; unfold ph ev; simp [Pi.single_apply]
  have eIJ : ph k (ev J - ev I) = k J - k I := by
    have : ev J - ev I = ev J + -ev I := by abel
    have h2 : ph k (ev J + -ev I) = ph k (ev J) + ph k (-ev I) := by
      unfold ph; simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
    rw [this, h2, eJ, eI]; ring
  rw [eIJ, eI, eJ, e0]
  unfold dl
  simp only [map_sub, map_one]
  have h1 : conj (ex (k I)) = ex (-k I) := by
    exact (ex_neg _).symm
  rw [h1]
  have h2 : ex (k J - k I) = ex (k J) * ex (-k I) := by
    rw [← ex_add]; ring_nf
  have h0 : ex 0 = 1 := by simp [ex]
  rw [h2, h0]
  ring

end SymE
end Lat3
end UVLean
