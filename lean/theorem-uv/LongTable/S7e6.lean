/- Section 7, job E (part 6): the vector `δ(k)` and the choice of a direction orthogonal to `Re v`, `Im v`.  No `sorry`. -/
import LongTable.S7e5

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

/-- `δ_l(k) = e^{i k_l} - 1` -/
noncomputable def dl (k : Fin 3 → ℝ) : V3 := fun l => ex (k l) - 1

theorem exists_unit_perp (a b : Fin 3 → ℝ) :
    ∃ n : Fin 3 → ℝ, ∑ l, n l ^ 2 = 1 ∧ ∑ l, n l * a l = 0 ∧ ∑ l, n l * b l = 0 := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun n => ![∑ l, n l * a l, ∑ l, n l * b l]
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x; ext i; fin_cases i <;> simp [mul_assoc, Finset.mul_sum] }
  have hker : LinearMap.ker f ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    simp
  obtain ⟨n0, hn0, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have h0 := LinearMap.mem_ker.1 hn0
  have h1 : ∑ l, n0 l * a l = 0 := by
    have := congrFun h0 0; simpa [f] using this
  have h2 : ∑ l, n0 l * b l = 0 := by
    have := congrFun h0 1; simpa [f] using this
  have hS : 0 < ∑ l, n0 l ^ 2 := by
    by_contra hcon
    have hz : ∑ l, n0 l ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (Finset.sum_nonneg (fun l _ => sq_nonneg _))
    have : ∀ l, n0 l = 0 := fun l => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (n0 l))).1 hz l (Finset.mem_univ l)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact hne (funext this)
  set S := ∑ l, n0 l ^ 2 with hSdef
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
  have hpos : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
  refine ⟨fun l => n0 l / Real.sqrt S, ?_, ?_, ?_⟩
  · simp only [div_pow, ← Finset.sum_div, hsq]; exact div_self hS.ne'
  · simp only [div_mul_eq_mul_div, ← Finset.sum_div, h1, zero_div]
  · simp only [div_mul_eq_mul_div, ← Finset.sum_div, h2, zero_div]

theorem dl_lower (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 12) (n : Fin 3 → ℝ) (hn : ∑ l, n l ^ 2 = 1) :
    (98 / 100) * t ^ 2 ≤ nsq (dl (fun l => t * n l)) := by
  unfold nsq dl
  have hl : ∀ l, (98 / 100) * (t * n l) ^ 2 ≤ ‖ex (t * n l) - 1‖ ^ 2 := by
    intro l
    have hnl : |n l| ≤ 1 := by
      have : n l ^ 2 ≤ 1 := by
        rw [← hn]
        exact Finset.single_le_sum (f := fun l => n l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l)
      nlinarith [abs_nonneg (n l), sq_abs (n l)]
    have h1 : |t * n l| ≤ 1 / 12 := by
      rw [abs_mul, abs_of_nonneg ht0]
      calc t * |n l| ≤ t * 1 := mul_le_mul_of_nonneg_left hnl ht0
        _ ≤ 1 / 12 := by linarith
    have h2 := ex_sub_one_ge' (t * n l) h1
    have h3 : (99 / 100 * |t * n l|) ^ 2 ≤ ‖ex (t * n l) - 1‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have h4 : (99 / 100 * |t * n l|) ^ 2 = (9801 / 10000) * (t * n l) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    nlinarith [sq_nonneg (t * n l)]
  calc (98 / 100) * t ^ 2 = ∑ l, (98 / 100) * (t * n l) ^ 2 := by
        simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hn]; ring
    _ ≤ _ := Finset.sum_le_sum (fun l _ => hl l)

theorem dot_small (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 12) (n : Fin 3 → ℝ) (hn : ∑ l, n l ^ 2 = 1)
    (v : V3) (hre : ∑ l, n l * (v l).re = 0) (him : ∑ l, n l * (v l).im = 0) :
    ‖dotv (dl (fun l => t * n l)) v‖ ≤ (52 / 100) * t ^ 2 * Real.sqrt (nsq v) := by
  have hv : ∀ l, ‖v l‖ ≤ Real.sqrt (nsq v) := by
    intro l
    rw [← Real.sqrt_sq (norm_nonneg (v l))]
    refine Real.sqrt_le_sqrt ?_
    exact Finset.single_le_sum (f := fun l => ‖v l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l)
  have hnl : ∀ l, n l ^ 2 ≤ 1 := by
    intro l
    rw [← hn]
    exact Finset.single_le_sum (f := fun l => n l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l)
  have hphase : ∀ l, |t * n l| ≤ 1 / 12 := by
    intro l
    have : |n l| ≤ 1 := by nlinarith [abs_nonneg (n l), sq_abs (n l), hnl l]
    rw [abs_mul, abs_of_nonneg ht0]
    calc t * |n l| ≤ t * 1 := mul_le_mul_of_nonneg_left this ht0
      _ ≤ 1 / 12 := by linarith
  have hperp : ∑ l, ((t * n l : ℝ) : ℂ) * v l = 0 := by
    have : ∑ l, ((t * n l : ℝ) : ℂ) * v l = (t : ℂ) * (((∑ l, n l * (v l).re : ℝ) : ℂ) + ((∑ l, n l * (v l).im : ℝ) : ℂ) * Complex.I) := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      conv_lhs => rw [← Complex.re_add_im (v l)]
      ring
    rw [this, hre, him]; simp
  have hsplit : dotv (dl (fun l => t * n l)) v
      = ∑ l, (ex (t * n l) - 1 - Complex.I * ((t * n l : ℝ) : ℂ)) * v l := by
    unfold dotv dl
    have : ∑ l, (ex (t * n l) - 1 - Complex.I * ((t * n l : ℝ) : ℂ)) * v l
        = ∑ l, (ex (t * n l) - 1) * v l - Complex.I * ∑ l, ((t * n l : ℝ) : ℂ) * v l := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    rw [this, hperp]; simp
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l, ‖(ex (t * n l) - 1 - Complex.I * ((t * n l : ℝ) : ℂ)) * v l‖
      ≤ ∑ l, ((52 / 100) * t ^ 2 * n l ^ 2) * Real.sqrt (nsq v) := by
        refine Finset.sum_le_sum (fun l _ => ?_)
        rw [norm_mul]
        have := ex_sub_one_sub_le (t * n l) (hphase l)
        have e : (t * n l) ^ 2 = t ^ 2 * n l ^ 2 := by ring
        rw [e] at this
        calc _ ≤ ((52 / 100) * (t ^ 2 * n l ^ 2)) * Real.sqrt (nsq v) :=
              mul_le_mul this (hv l) (norm_nonneg _) (by positivity)
          _ = _ := by ring
    _ = (52 / 100) * t ^ 2 * Real.sqrt (nsq v) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hn]; ring

end SymE
end Lat3
end UVLean
