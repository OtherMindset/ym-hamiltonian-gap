/- Section 7, job E (part 13): density — the transverse symbol inequality for all real `k`.  No `sorry`. -/
import LongTable.S7e12

open Finset UVLean.Lat3.Cube7 ComplexConjugate Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

theorem cont_ex : Continuous ex := by
  unfold ex
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

theorem cont_ph (d : ZP) : Continuous (fun k : Fin 3 → ℝ => ph k d) :=
  continuous_finset_sum _ (fun l _ => (continuous_apply l).mul continuous_const)

theorem cont_mhat (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (I J : Fin 3) :
    Continuous (fun k : Fin 3 → ℝ => mhat m₀ R k I J) :=
  continuous_finset_sum _ (fun d _ => continuous_const.mul (cont_ex.comp (cont_ph d)))

theorem cont_dl (l : Fin 3) : Continuous (fun k : Fin 3 → ℝ => dl k l) := by
  unfold dl
  exact (cont_ex.comp (continuous_apply l)).sub continuous_const

theorem cont_cross (a : V3) (i : Fin 3) : Continuous (fun k : Fin 3 → ℝ => cross (dl k) a i) := by
  unfold cross
  exact ((cont_dl _).mul continuous_const).sub ((cont_dl _).mul continuous_const)

theorem cont_form (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K1 : ℝ) (a : V3) :
    Continuous (fun k : Fin 3 → ℝ =>
      (bil (mhat m₀ R k) (cross (dl k) a) (cross (dl k) a)).re
        - nsq (cross (dl k) a) / K1) := by
  refine Continuous.sub ?_ ?_
  · refine Complex.continuous_re.comp ?_
    unfold bil
    refine continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ => ?_))
    exact ((Complex.continuous_conj.comp (cont_cross a i)).mul (cont_mhat m₀ R i j)).mul (cont_cross a j)
  · refine Continuous.div_const ?_ _
    unfold nsq
    exact continuous_finset_sum _ (fun i _ => (continuous_norm.comp (cont_cross a i)).pow 2)

theorem approx_one (x : ℝ) (N : ℕ) (hN : 0 < N) :
    x - 2 * Real.pi / (N : ℝ) ≤ 2 * Real.pi * (⌊x * N / (2 * Real.pi)⌋ : ℝ) / N ∧
      2 * Real.pi * (⌊x * N / (2 * Real.pi)⌋ : ℝ) / N ≤ x := by
  have hp := Real.pi_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := Int.lt_floor_add_one (x * N / (2 * Real.pi))
  have h2 := Int.floor_le (x * N / (2 * Real.pi))
  have e : x * N / (2 * Real.pi) * (2 * Real.pi) = x * N := by field_simp
  constructor
  · have := mul_lt_mul_of_pos_right h1 (by positivity : 0 < 2 * Real.pi)
    rw [add_mul, e] at this
    have h3 : x * N - 2 * Real.pi < 2 * Real.pi * (⌊x * N / (2 * Real.pi)⌋ : ℝ) := by nlinarith
    rw [show x - 2 * Real.pi / (N : ℝ) = (x * N - 2 * Real.pi) / N by field_simp]
    exact div_le_div_of_nonneg_right h3.le hN'.le
  · rw [div_le_iff₀ hN']
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * Real.pi)
    rw [e] at this
    nlinarith

/-- approximation of a real vector by momenta of tori of side `≥ M₀` -/
theorem approx_kk (k : Fin 3 → ℝ) (M₀ : ℕ) :
    ∃ (u : ℕ → Fin 3 → ℝ) (M : ℕ → ℕ) (p : ℕ → Fin 3 → ℤ), (∀ j, M₀ ≤ M j ∧ 0 < M j) ∧
      (∀ j, u j = kk (M j) (p j)) ∧ Tendsto u atTop (𝓝 k) := by
  refine ⟨fun j => kk (M₀ + j + 1) (fun l => ⌊k l * (M₀ + j + 1 : ℕ) / (2 * Real.pi)⌋),
    fun j => M₀ + j + 1, fun j l => ⌊k l * (M₀ + j + 1 : ℕ) / (2 * Real.pi)⌋, ?_, fun j => rfl, ?_⟩
  · intro j; exact ⟨by show M₀ ≤ M₀ + j + 1; omega, by show 0 < M₀ + j + 1; omega⟩
  · rw [tendsto_pi_nhds]
    intro l
    have hp := Real.pi_pos
    have hlow : Tendsto (fun j : ℕ => k l - 2 * Real.pi / ((M₀ + j + 1 : ℕ) : ℝ)) atTop (𝓝 (k l)) := by
      have h0 : Tendsto (fun j : ℕ => 2 * Real.pi / ((M₀ + j + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        refine Tendsto.div_atTop tendsto_const_nhds ?_
        refine tendsto_natCast_atTop_atTop.comp ?_
        exact tendsto_atTop_mono (fun j => (by show j ≤ M₀ + j + 1; omega)) tendsto_id
      simpa using (tendsto_const_nhds (x := k l)).sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun j => ?_) (fun j => ?_)
    · have := (approx_one (k l) (M₀ + j + 1) (by omega)).1
      simpa [kk, mul_comm, mul_assoc, mul_left_comm] using this
    · have := (approx_one (k l) (M₀ + j + 1) (by omega)).2
      simpa [kk, mul_comm, mul_assoc, mul_left_comm] using this

end SymE
end Lat3
end UVLean
