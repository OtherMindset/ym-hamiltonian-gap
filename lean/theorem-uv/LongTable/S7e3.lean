/- Section 7, job E (part 3): the symbol `m̂(k)` of a finite-range kernel.  No `sorry`. -/
import LongTable.S7e2

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

/-- `k · d` -/
noncomputable def ph (k : Fin 3 → ℝ) (d : ZP) : ℝ := ∑ l, k l * (d l : ℝ)

/-- the symbol `m̂_{IJ}(k) = Σ_d m_{IJ}(d) e^{i k·d}` -/
noncomputable def mhat (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (k : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℂ :=
  fun I J => ∑ d ∈ Bx R, (m₀ I J d : ℂ) * ex (ph k d)

theorem sum_Bx_neg (R : ℕ) (f : ZP → ℝ) : ∑ d ∈ Bx R, f (-d) = ∑ d ∈ Bx R, f d := by
  refine Finset.sum_nbij' (fun d => -d) (fun d => -d) ?_ ?_ ?_ ?_ ?_
  · intro d hd; rw [mem_Bx] at *; intro k; have := hd k; simp only [Pi.neg_apply]; omega
  · intro d hd; rw [mem_Bx] at *; intro k; have := hd k; simp only [Pi.neg_apply]; omega
  · intro d _; simp
  · intro d _; simp
  · intro d _; rfl

theorem sum_Bx_neg_c (R : ℕ) (f : ZP → ℂ) : ∑ d ∈ Bx R, f (-d) = ∑ d ∈ Bx R, f d := by
  refine Finset.sum_nbij' (fun d => -d) (fun d => -d) ?_ ?_ ?_ ?_ ?_
  · intro d hd; rw [mem_Bx] at *; intro k; have := hd k; simp only [Pi.neg_apply]; omega
  · intro d hd; rw [mem_Bx] at *; intro k; have := hd k; simp only [Pi.neg_apply]; omega
  · intro d _; simp
  · intro d _; simp
  · intro d _; rfl

theorem ph_neg (k : Fin 3 → ℝ) (d : ZP) : ph k (-d) = - ph k d := by
  unfold ph; simp [Finset.sum_neg_distrib]

/-- Hermitian symmetry of the symbol -/
theorem mhat_herm (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ)
    (hsymm : ∀ I J d, m₀ I J d = m₀ J I (-d)) (k : Fin 3 → ℝ) (I J : Fin 3) :
    conj (mhat m₀ R k I J) = mhat m₀ R k J I := by
  unfold mhat
  rw [map_sum]
  rw [← sum_Bx_neg_c R (fun d => (m₀ J I d : ℂ) * ex (ph k d))]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [map_mul, Complex.conj_ofReal, ← ex_neg, ← ph_neg, hsymm I J d]

/-- the entries of the symbol are bounded by `Σ_d |m(d)|` -/
theorem mhat_entry (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (k : Fin 3 → ℝ) (I J : Fin 3) :
    ‖mhat m₀ R k I J‖ ≤ ∑ d ∈ Bx R, |m₀ I J d| := by
  unfold mhat
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => ?_))
  rw [norm_mul, ex_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Schur bound for the symbol -/
theorem mhat_bil (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K' : ℝ)
    (hsymm : ∀ I J d, m₀ I J d = m₀ J I (-d))
    (hK : ∀ I, ∑ J, ∑ d ∈ Bx R, (1 + (n1 d : ℝ)) * |m₀ I J d| ≤ K') (k : Fin 3 → ℝ) (v w : V3) :
    ‖bil (mhat m₀ R k) v w‖ ≤ K' * Real.sqrt (nsq v) * Real.sqrt (nsq w) := by
  have hrow : ∀ I, ∑ J, ∑ d ∈ Bx R, |m₀ I J d| ≤ K' := by
    intro I
    refine le_trans (Finset.sum_le_sum (fun J _ => Finset.sum_le_sum (fun d _ => ?_))) (hK I)
    have : (0 : ℝ) ≤ n1 d := Nat.cast_nonneg _
    nlinarith [abs_nonneg (m₀ I J d)]
  refine schur _ (fun I J => ∑ d ∈ Bx R, |m₀ I J d|) (mhat_entry m₀ R k)
    (fun I J => Finset.sum_nonneg (fun d _ => abs_nonneg _)) K' hrow ?_ v w
  intro J
  have : ∀ I, ∑ d ∈ Bx R, |m₀ I J d| = ∑ d ∈ Bx R, |m₀ J I d| := by
    intro I
    rw [← sum_Bx_neg R (fun d => |m₀ J I d|)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [hsymm I J d]
  simp only [this]
  exact hrow J

theorem ph_sub_le (k k' : Fin 3 → ℝ) (d : ZP) :
    |ph k d - ph k' d| ≤ Real.sqrt (∑ l, (k l - k' l) ^ 2) * (n1 d : ℝ) := by
  have e : ph k d - ph k' d = ∑ l, (k l - k' l) * (d l : ℝ) := by
    unfold ph; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun l _ => by ring)
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hρ : ∀ l, |k l - k' l| ≤ Real.sqrt (∑ l, (k l - k' l) ^ 2) := by
    intro l
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    exact Finset.single_le_sum (f := fun l => (k l - k' l) ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l)
  calc ∑ l, |(k l - k' l) * (d l : ℝ)| ≤ ∑ l, Real.sqrt (∑ l, (k l - k' l) ^ 2) * |(d l : ℝ)| := by
        refine Finset.sum_le_sum (fun l _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hρ l) (abs_nonneg _)
    _ = Real.sqrt (∑ l, (k l - k' l) ^ 2) * (n1 d : ℝ) := by
        rw [← Finset.mul_sum]
        congr 1
        unfold n1
        push_cast
        simp only [Fin.sum_univ_three]
        have h : ∀ z : ℤ, |(z : ℝ)| = ((z.natAbs : ℕ) : ℝ) := by
          intro z; rw [← Int.cast_abs, Nat.cast_natAbs, Int.cast_abs]
        rw [h, h, h]

end SymE
end Lat3
end UVLean
