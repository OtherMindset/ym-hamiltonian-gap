/- Section 7, job E (part 1): vectors in `ℂ³`, the Schur test, the symbol `m̂(k)`.  No `sorry`. -/
import LongTable.S7c6
import LongTable.S7c11
import LongTable.S7d3

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

abbrev V3 := Fin 3 → ℂ

/-- squared Euclidean norm on `ℂ³` -/
noncomputable def nsq (v : V3) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem nsq_nonneg (v : V3) : 0 ≤ nsq v := Finset.sum_nonneg (fun i _ => by positivity)

theorem nsq_eq_zero (v : V3) : nsq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h i (Finset.mem_univ i)
    simpa using this
  · rintro rfl; simp [nsq]

/-- the sesquilinear form `v* A w` -/
noncomputable def bil (A : Fin 3 → Fin 3 → ℂ) (v w : V3) : ℂ := ∑ i, ∑ j, conj (v i) * A i j * w j

theorem bil_zero_left (A : Fin 3 → Fin 3 → ℂ) (w : V3) : bil A 0 w = 0 := by simp [bil]
theorem bil_zero_right (A : Fin 3 → Fin 3 → ℂ) (v : V3) : bil A v 0 = 0 := by simp [bil]

/-- Schur's test, with a free scale `t` -/
theorem schur_t (A : Fin 3 → Fin 3 → ℂ) (μ : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, ‖A i j‖ ≤ μ i j)
    (hμ0 : ∀ i j, 0 ≤ μ i j) (c : ℝ) (hr : ∀ i, ∑ j, μ i j ≤ c) (hc : ∀ j, ∑ i, μ i j ≤ c)
    (v w : V3) (t : ℝ) (ht : 0 < t) :
    ‖bil A v w‖ ≤ c * (t * nsq v + nsq w / t) / 2 := by
  unfold bil
  have h1 : ‖∑ i, ∑ j, conj (v i) * A i j * w j‖ ≤ ∑ i, ∑ j, ‖v i‖ * μ i j * ‖w j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA i j) (norm_nonneg _)) (norm_nonneg _)
  refine h1.trans ?_
  have h2 : ∀ i j, ‖v i‖ * μ i j * ‖w j‖ ≤ μ i j * (t * ‖v i‖ ^ 2 + ‖w j‖ ^ 2 / t) / 2 := by
    intro i j
    have : ‖v i‖ * ‖w j‖ ≤ (t * ‖v i‖ ^ 2 + ‖w j‖ ^ 2 / t) / 2 := by
      have h := sq_nonneg (t * ‖v i‖ - ‖w j‖)
      have : (t * ‖v i‖ - ‖w j‖) ^ 2 / t = t * ‖v i‖ ^ 2 - 2 * ‖v i‖ * ‖w j‖ + ‖w j‖ ^ 2 / t := by
        field_simp; ring
      have h' : 0 ≤ (t * ‖v i‖ - ‖w j‖) ^ 2 / t := div_nonneg h ht.le
      linarith
    calc ‖v i‖ * μ i j * ‖w j‖ = μ i j * (‖v i‖ * ‖w j‖) := by ring
      _ ≤ μ i j * ((t * ‖v i‖ ^ 2 + ‖w j‖ ^ 2 / t) / 2) := mul_le_mul_of_nonneg_left this (hμ0 i j)
      _ = _ := by ring
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h2 i j))).trans ?_
  have e1 : ∑ i, ∑ j, μ i j * (t * ‖v i‖ ^ 2 + ‖w j‖ ^ 2 / t) / 2 =
      ∑ i, (t * ‖v i‖ ^ 2 / 2) * ∑ j, μ i j + ∑ j, (‖w j‖ ^ 2 / t / 2) * ∑ i, μ i j := by
    have a1 : ∀ i j, μ i j * (t * ‖v i‖ ^ 2 + ‖w j‖ ^ 2 / t) / 2 =
        (t * ‖v i‖ ^ 2 / 2) * μ i j + (‖w j‖ ^ 2 / t / 2) * μ i j := by intro i j; ring
    simp only [a1, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
  rw [e1]
  have b1 : ∑ i, (t * ‖v i‖ ^ 2 / 2) * ∑ j, μ i j ≤ ∑ i, (t * ‖v i‖ ^ 2 / 2) * c :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hr i) (by positivity))
  have b2 : ∑ j, (‖w j‖ ^ 2 / t / 2) * ∑ i, μ i j ≤ ∑ j, (‖w j‖ ^ 2 / t / 2) * c :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hc j) (by positivity))
  have e2 : ∑ i, (t * ‖v i‖ ^ 2 / 2) * c = c * t * nsq v / 2 := by
    unfold nsq; rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have e3 : ∑ j, (‖w j‖ ^ 2 / t / 2) * c = c * nsq w / t / 2 := by
    unfold nsq; rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [e2] at b1; rw [e3] at b2
  calc _ ≤ c * t * nsq v / 2 + c * nsq w / t / 2 := add_le_add b1 b2
    _ = _ := by ring

/-- Schur's test -/
theorem schur (A : Fin 3 → Fin 3 → ℂ) (μ : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, ‖A i j‖ ≤ μ i j)
    (hμ0 : ∀ i j, 0 ≤ μ i j) (c : ℝ) (hr : ∀ i, ∑ j, μ i j ≤ c) (hc : ∀ j, ∑ i, μ i j ≤ c)
    (v w : V3) : ‖bil A v w‖ ≤ c * Real.sqrt (nsq v) * Real.sqrt (nsq w) := by
  have hc0 : 0 ≤ c := le_trans (Finset.sum_nonneg (fun j _ => hμ0 0 j)) (hr 0)
  by_cases hv : nsq v = 0
  · rw [(nsq_eq_zero v).1 hv, bil_zero_left]; simp [nsq]
  by_cases hw : nsq w = 0
  · rw [(nsq_eq_zero w).1 hw, bil_zero_right]; simp [nsq]
  have hv' : 0 < nsq v := lt_of_le_of_ne (nsq_nonneg v) (Ne.symm hv)
  have hw' : 0 < nsq w := lt_of_le_of_ne (nsq_nonneg w) (Ne.symm hw)
  have hsv := Real.sqrt_pos.2 hv'
  have hsw := Real.sqrt_pos.2 hw'
  have := schur_t A μ hA hμ0 c hr hc v w (Real.sqrt (nsq w) / Real.sqrt (nsq v)) (div_pos hsw hsv)
  have e1 : (Real.sqrt (nsq w) / Real.sqrt (nsq v)) * nsq v = Real.sqrt (nsq w) * Real.sqrt (nsq v) := by
    have := Real.mul_self_sqrt hv'.le
    field_simp; nlinarith [this]
  have e2 : nsq w / (Real.sqrt (nsq w) / Real.sqrt (nsq v)) = Real.sqrt (nsq w) * Real.sqrt (nsq v) := by
    have := Real.mul_self_sqrt hw'.le
    field_simp; nlinarith [this]
  rw [e1, e2] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end SymE
end Lat3
end UVLean
