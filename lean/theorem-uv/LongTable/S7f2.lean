/- Section 7, job F (part 2): line sums. No `sorry`. -/
import LongTable.S7f1

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem coord (x : ZP) (t : ℤ) (i j : Fin 3) :
    (x + t • eZ i) j = x j + (if j = i then t else 0) := by
  simp [eZ, Pi.single_apply]

/-- the sum of `f` along the line through `x` in direction `i` -/
noncomputable def lsum (i : Fin 3) (f : ZP → ℝ) (x : ZP) : ℝ := ∑ᶠ t : ℤ, f (x + t • eZ i)

/-- the parameters of the line that can meet the box -/
def lineI (R : ℕ) (i : Fin 3) (x : ZP) : Finset ℤ := Finset.Icc (-(R : ℤ) - x i) (R - x i)

theorem card_lineI (R : ℕ) (i : Fin 3) (x : ZP) : (lineI R i x).card = 2 * R + 1 := by
  simp [lineI]; omega

theorem line_supp {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i : Fin 3) (x : ZP) (t : ℤ)
    (ht : t ∉ lineI R i x) : f (x + t • eZ i) = 0 := by
  apply hf
  intro h
  apply ht
  rw [mem_Bx] at h
  have := h i
  rw [coord] at this
  simp only [ite_true] at this
  simp only [lineI, mem_Icc]
  omega

theorem lsum_eq {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i : Fin 3) (x : ZP) :
    lsum i f x = ∑ t ∈ lineI R i x, f (x + t • eZ i) := by
  unfold lsum
  apply finsum_eq_sum_of_support_subset
  intro t ht
  by_contra h
  exact ht (line_supp hf i x t h)

theorem line_fin {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i : Fin 3) (x : ZP) :
    (Function.support fun t : ℤ => f (x + t • eZ i)).Finite := by
  apply (lineI R i x).finite_toSet.subset
  intro t ht
  by_contra h
  exact ht (line_supp hf i x t h)

theorem lsum_bd {R : ℕ} {B : ℝ} {f : ZP → ℝ} (hf : Sp R f) (hb : Bd B f) (i : Fin 3) (x : ZP) :
    |lsum i f x| ≤ (2 * R + 1) * B := by
  rw [lsum_eq hf]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B (fun t _ => hb _)).trans ?_
  rw [card_lineI]; simp

theorem lsum_shift (i : Fin 3) (f : ZP → ℝ) (x : ZP) (s : ℤ) :
    lsum i f (x + s • eZ i) = lsum i f x := by
  unfold lsum
  have := finsum_comp_equiv (Equiv.addRight s) (f := fun t : ℤ => f (x + t • eZ i))
  simp only [Equiv.coe_addRight] at this
  rw [← this]
  congr 1
  funext t
  congr 1
  rw [add_smul]; abel

theorem lsum_add {R : ℕ} {f g : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) (i : Fin 3) (x : ZP) :
    lsum i (f + g) x = lsum i f x + lsum i g x := by
  unfold lsum
  exact finsum_add_distrib (line_fin hf i x) (line_fin hg i x)

theorem lsum_sub {R : ℕ} {f g : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) (i : Fin 3) (x : ZP) :
    lsum i (f - g) x = lsum i f x - lsum i g x := by
  unfold lsum
  have : (fun t : ℤ => (f - g) (x + t • eZ i)) = fun t => f (x + t • eZ i) + (-g) (x + t • eZ i) := by
    funext t; simp [sub_eq_add_neg]
  simp only [Pi.sub_apply]
  rw [show (fun t : ℤ => f (x + t • eZ i) - g (x + t • eZ i)) =
      fun t => f (x + t • eZ i) + -g (x + t • eZ i) from by funext t; ring]
  rw [finsum_add_distrib (line_fin hf i x)]
  · rw [finsum_neg_distrib]; ring
  · exact (line_fin hg i x).subset (by intro t ht; simpa using ht)

theorem lsum_smul {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (c : ℝ) (i : Fin 3) (x : ZP) :
    lsum i (c • f) x = c * lsum i f x := by
  unfold lsum
  simp only [Pi.smul_apply, smul_eq_mul]
  exact (mul_finsum' (fun t : ℤ => f (x + t • eZ i)) c (line_fin hf i x)).symm

/-- the line sum of a difference -/
theorem lsum_dl {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i : Fin 3) (u x : ZP) :
    lsum i (dl u f) x = lsum i f (x + u) - lsum i f x := by
  unfold lsum dl
  have e1 : (fun t : ℤ => f (x + t • eZ i + u) - f (x + t • eZ i)) =
      fun t => f ((x + u) + t • eZ i) - f (x + t • eZ i) := by
    funext t; congr 2; abel
  rw [e1, finsum_sub_distrib (line_fin hf i (x + u)) (line_fin hf i x)]

/-- the line sum of a difference along the same line vanishes -/
theorem lsum_dl_self {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i : Fin 3) (ε : ℤ) (x : ZP) :
    lsum i (dl (ε • eZ i) f) x = 0 := by
  rw [lsum_dl hf, lsum_shift]; ring

/-- a difference commutes with the line sum -/
theorem lsum_dl_other {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i : Fin 3) (u : ZP) (x : ZP) :
    lsum i (dl u f) x = dl u (lsum i f) x := lsum_dl hf i u x

end SymF
end Lat3
end UVLean
