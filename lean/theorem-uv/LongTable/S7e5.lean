/- Section 7, job E (part 5): Lipschitz bound of the symbol, rank-one form.  No `sorry`. -/
import LongTable.S7e4

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

theorem bil_sub (A B : Fin 3 → Fin 3 → ℂ) (v w : V3) :
    bil (fun i j => A i j - B i j) v w = bil A v w - bil B v w := by
  unfold bil
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem bil_add (A B : Fin 3 → Fin 3 → ℂ) (v w : V3) :
    bil (fun i j => A i j + B i j) v w = bil A v w + bil B v w := by
  unfold bil
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- the rank-one form `C |δ·v|²` -/
noncomputable def rk1 (C : ℝ) (δ : V3) : Fin 3 → Fin 3 → ℂ := fun i j => (C : ℂ) * conj (δ i) * δ j

theorem bil_rk1 (C : ℝ) (δ v : V3) : bil (rk1 C δ) v v = ((C * ‖dotv δ v‖ ^ 2 : ℝ) : ℂ) := by
  have h : conj (dotv δ v) * dotv δ v = ((‖dotv δ v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  have e : bil (rk1 C δ) v v = (C : ℂ) * (conj (dotv δ v) * dotv δ v) := by
    unfold bil rk1 dotv
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul]; ring
  rw [e, h]; push_cast; ring

theorem mhat_sub_entry (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (k k' : Fin 3 → ℝ) (I J : Fin 3) :
    ‖mhat m₀ R k I J - mhat m₀ R k' I J‖
      ≤ Real.sqrt (∑ l, (k l - k' l) ^ 2) * ∑ d ∈ Bx R, |m₀ I J d| * (n1 d : ℝ) := by
  unfold mhat
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => ?_))
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := ex_sub_ex (ph k d) (ph k' d)
  have h2 := ph_sub_le k k' d
  calc |m₀ I J d| * ‖ex (ph k d) - ex (ph k' d)‖ ≤ |m₀ I J d| * (Real.sqrt (∑ l, (k l - k' l) ^ 2) * (n1 d : ℝ)) :=
        mul_le_mul_of_nonneg_left (h.trans h2) (abs_nonneg _)
    _ = _ := by ring

theorem mhat_lip (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K' : ℝ)
    (hsymm : ∀ I J d, m₀ I J d = m₀ J I (-d))
    (hK : ∀ I, ∑ J, ∑ d ∈ Bx R, (1 + (n1 d : ℝ)) * |m₀ I J d| ≤ K') (k k' : Fin 3 → ℝ) (v : V3) :
    ‖bil (mhat m₀ R k) v v - bil (mhat m₀ R k') v v‖
      ≤ K' * Real.sqrt (∑ l, (k l - k' l) ^ 2) * nsq v := by
  set ρ := Real.sqrt (∑ l, (k l - k' l) ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hrow : ∀ I, ∑ J, ∑ d ∈ Bx R, |m₀ I J d| * (n1 d : ℝ) ≤ K' := by
    intro I
    refine le_trans (Finset.sum_le_sum (fun J _ => Finset.sum_le_sum (fun d _ => ?_))) (hK I)
    nlinarith [abs_nonneg (m₀ I J d)]
  rw [← bil_sub]
  have := schur (fun I J => mhat m₀ R k I J - mhat m₀ R k' I J)
    (fun I J => ρ * ∑ d ∈ Bx R, |m₀ I J d| * (n1 d : ℝ)) (mhat_sub_entry m₀ R k k')
    (fun I J => mul_nonneg hρ0 (Finset.sum_nonneg (fun d _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))))
    (ρ * K')
    (by
      intro I
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow I) hρ0)
    (by
      intro J
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hρ0
      have : ∀ I, ∑ d ∈ Bx R, |m₀ I J d| * (n1 d : ℝ) = ∑ d ∈ Bx R, |m₀ J I d| * (n1 d : ℝ) := by
        intro I
        rw [← sum_Bx_neg R (fun d => |m₀ J I d| * (n1 d : ℝ))]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [hsymm I J d]
        congr 2
        unfold n1; simp
      simp only [this]
      exact hrow J) v v
  have hs : Real.sqrt (nsq v) * Real.sqrt (nsq v) = nsq v := Real.mul_self_sqrt (nsq_nonneg v)
  calc _ ≤ _ := this
    _ = K' * ρ * nsq v := by rw [mul_assoc (ρ * K'), hs]; ring

end SymE
end Lat3
end UVLean
