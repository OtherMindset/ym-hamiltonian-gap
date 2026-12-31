/- Session C, job C8c: the hypotheses of `onelevel_small` can all hold. No `sorry`. -/
import LongTable.Rp32

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt UVLean.Stmt2

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- **Non-vacuity of `onelevel_small`.** For `0 < c ≤ 1`, `d ≥ 1` and every small `a` there are a torus,
a finite measure `ν`, a datum and a threshold satisfying all its hypotheses (with `g = a³`, `κ̂ = 1`,
`c' = 0`). -/
theorem onelevel_small_hyps_hold (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (d K : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ (mc : Fin 3 → ℕ) (_ : ∀ i, NeZero (mc i)) (n : Lat3.Tor)
      (_ : ∀ i, NeZero (n i)) (ν : Measure (Lat3.Conf n G)) (_ : IsFiniteMeasure ν) (x : Datum Lg) (q : ℝ),
      (∀ i, n i = 2 * mc i) ∧ (cells n : ℝ) ≤ (a ^ 4)⁻¹ ∧ a ^ (-c) ≤ n 0 ∧
      x.κ ≤ Real.log (1 / a) ^ d ∧ (x.R : ℝ) ≤ Real.log (1 / a) ^ d ∧ (1 : ℝ) ≤ Real.log (1 / a) ^ d ∧
      a ^ 3 ≤ 1 ∧ 0 ≤ q ∧ 4 * ((K : ℝ) + 8) * 1 * Real.log (1 / a) ≤ q ^ 2 ∧
      x.g = a ^ 3 ∧ 0 ≤ x.p ∧ x.η ≤ 1 ∧
      (∀ A : Set (Lat3.Conf n G), MeasurableSet A → ν A ≤ ∫⁻ U in A, ENNReal.ofReal
          ({U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4}.indicator
            (fun U => Real.exp (-0 * cells n + cells n
              - (1 / (1 * (a ^ 3) ^ 2)) * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2)) U) ∂(Lat3.eta n G)) ∧
      (∀ A : Set (Lat3.Conf n G), MeasurableSet A → A ⊆ Lat3.Dgood Lg n q (a ^ 3) →
          ENNReal.ofReal (Real.exp (-1)) * ∫⁻ U in A, ENNReal.ofReal
            (Real.exp (-0 * cells n - x.act Lg n U)) ∂(Lat3.eta n G) ≤ ν A) := by
  have E3 : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 / 64 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have E4 : ∀ᶠ a : ℝ in 𝓝[>] 0, (2 : ℝ) ≤ Real.log (1 / a) := by
    have h2 : Tendsto (fun a : ℝ => -Real.log a) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    filter_upwards [h2.eventually_ge_atTop 2] with a ha
    rw [one_div, Real.log_inv]; exact ha
  filter_upwards [E3, E4, self_mem_nhdsWithin] with a e3 e4 (a_pos : 0 < a)
  have a1 : a ≤ 1 := by linarith
  set y : ℝ := a ^ (-c) with hy
  have y0 : 0 < y := Real.rpow_pos_of_pos a_pos _
  have y1 : 1 ≤ y := Real.one_le_rpow_of_pos_of_le_one_of_nonpos a_pos a1 (by linarith)
  have yi : y ≤ a⁻¹ := by
    have := Real.rpow_le_rpow_of_exponent_ge a_pos a1 (neg_le_neg hc1)
    rwa [Real.rpow_neg_one] at this
  set m : ℕ := ⌈y⌉₊ with hm
  have m0 : 0 < m := Nat.ceil_pos.2 y0
  haveI : NeZero m := ⟨m0.ne'⟩
  haveI : NeZero (2 * m) := ⟨by omega⟩
  set n : Lat3.Tor := fun _ => 2 * m with hn
  haveI : ∀ i : Fin 3, NeZero (n i) := fun _ => inferInstanceAs (NeZero (2 * m))
  set q : ℝ := Real.sqrt (4 * ((K : ℝ) + 8) * Real.log (1 / a)) with hq
  have l0 : 0 ≤ Real.log (1 / a) := by linarith
  have q2 : q ^ 2 = 4 * ((K : ℝ) + 8) * Real.log (1 / a) := Real.sq_sqrt (mul_nonneg (by positivity) l0)
  have lp : (2 : ℝ) ≤ Real.log (1 / a) ^ d :=
    e4.trans (le_self_pow₀ (by linarith) (by omega))
  refine ⟨fun _ => m, fun _ => inferInstance, n, inferInstance, witness Lg n 0 0 (a ^ 3),
    witness_finite Lg n 0 0 (a ^ 3), witDatum Lg 0 (a ^ 3), q, fun _ => rfl, ?_, ?_, lp, ?_, by linarith,
    pow_le_one₀ a_pos.le a1, Real.sqrt_nonneg _, ?_, rfl, le_rfl, zero_le_one, ?_, ?_⟩
  · have mle : (m : ℝ) ≤ y + 1 := (Nat.ceil_lt_add_one y0.le).le
    have h1 : ((2 * m : ℕ) : ℝ) ≤ 4 * a⁻¹ := by
      push_cast; linarith
    have e : (cells n : ℝ) = ((2 * m : ℕ) : ℝ) ^ 3 := by
      simp only [cells, hn]; push_cast; ring
    rw [e]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3).trans ?_
    have e2 : (a ^ 4)⁻¹ = a⁻¹ ^ 3 * a⁻¹ := by rw [← inv_pow, pow_succ]
    have h64 : (64 : ℝ) ≤ a⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ a_pos]; linarith
    rw [e2, mul_pow, mul_comm (a⁻¹ ^ 3)]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (4 : ℝ) ^ 3 = 64).trans_le h64)
      (pow_nonneg (inv_nonneg.2 a_pos.le) _)
  · have h1 : y ≤ (m : ℝ) := Nat.le_ceil _
    show y ≤ ((2 * m : ℕ) : ℝ)
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  · show ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]; exact pow_nonneg l0 _
  · rw [q2, mul_one]
  · exact (witness_bounds Lg n 0 0 (a ^ 3) q).1
  · exact (witness_bounds Lg n 0 0 (a ^ 3) q).2

end UVLean.Rp
