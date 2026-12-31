/- Session C, job C8b: the hypotheses of `onelevel_bound` can all hold. No `sorry`. -/
import LongTable.Rp30

open MeasureTheory Set
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt UVLean.Stmt2

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- The datum `m = 2 · identity`, `ω = 0`, `η = 0`, `p = 0`; its action is `(1/g²) Σ_P ‖F_P‖²`. -/
noncomputable def witDatum (R : ℕ) (g : ℝ) : Datum Lg :=
  { κ := 2, R := R, η := 0, p := 0, g := g,
    d := Lat3.idData Lg (c := 2) R le_rfl (by norm_num) (by norm_num) le_rfl }

theorem witDatum_act (R : ℕ) (g : ℝ) (n : Lat3.Tor) [∀ i, NeZero (n i)] (U : Lat3.Conf n G) :
    (witDatum Lg R g).act Lg n U = (1 / g ^ 2) * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2 := by
  have h1 : ∀ z : Lat3.Site n, ∀ I J : Fin 3,
      ∑ᶠ d : Fin 3 → ℤ, Lat3.idKernel 2 I J d * inner ℝ (Lat3.Fch Lg U z I)
        (Lg.Ad (Lat3.Tst U z d) (Lat3.Fch Lg U (z + Lat3.dsp n d) J)) =
        if I = J then 2 * ‖Lat3.Fch Lg U z I‖ ^ 2 else 0 := by
    intro z I J
    rw [finsum_eq_single _ 0]
    · by_cases h : I = J
      · subst h
        simp [Lat3.idKernel, Lat3.Tst_zero, Lat3.dsp_zero]
      · simp [Lat3.idKernel, h]
    · intro d hd; simp [Lat3.idKernel, hd]
  show Lat3.Phi Lg g (Lat3.idKernel 2) (fun _ : Lat3.CubeLink R → G => (0 : ℝ)) U = _
  unfold Lat3.Phi
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Lat3.omegaAt, Finset.sum_const_zero,
    add_zero, ← Finset.mul_sum]
  ring

/-- The witness measure: density `e^{-c'# - act}` on the chart. -/
noncomputable def witness (n : Lat3.Tor) [∀ i, NeZero (n i)] (R : ℕ) (c' g : ℝ) :
    Measure (Lat3.Conf n G) :=
  (Lat3.eta n G).withDensity
    ({U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4}.indicator
      (fun U => ENNReal.ofReal (Real.exp (-c' * cells n - (witDatum Lg R g).act Lg n U))))

theorem witness_finite (n : Lat3.Tor) [∀ i, NeZero (n i)] (R : ℕ) (c' g : ℝ) :
    IsFiniteMeasure (witness Lg n R c' g) := by
  haveI : IsProbabilityMeasure (Lat3.eta n G) := by unfold Lat3.eta; infer_instance
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top
    (b := ENNReal.ofReal (Real.exp (-c' * cells n))) ENNReal.ofReal_ne_top ?_)
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (-c' * cells n)))
    fun U => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have le : ∀ V, ENNReal.ofReal (Real.exp (-c' * cells n - (witDatum Lg R g).act Lg n V))
      ≤ ENNReal.ofReal (Real.exp (-c' * cells n)) := fun V => by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [witDatum_act]
    have : 0 ≤ (1 / g ^ 2) * ∑ z, ∑ I, ‖Lat3.Fch Lg V z I‖ ^ 2 := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun I _ => sq_nonneg _)
    linarith
  exact indicator_le' (fun V _ => le V) (fun _ _ => zero_le) U

/-- The witness measure satisfies (Up) with `κ̂ = 1` and (Lo), for every `q`. -/
theorem witness_bounds (n : Lat3.Tor) [∀ i, NeZero (n i)] (R : ℕ) (c' g q : ℝ) :
    (∀ A : Set (Lat3.Conf n G), MeasurableSet A → witness Lg n R c' g A ≤ ∫⁻ U in A, ENNReal.ofReal
        ({U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4}.indicator
          (fun U => Real.exp (-c' * cells n + cells n
            - (1 / (1 * g ^ 2)) * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2)) U) ∂(Lat3.eta n G)) ∧
    (∀ A : Set (Lat3.Conf n G), MeasurableSet A → A ⊆ Lat3.Dgood Lg n q g →
        ENNReal.ofReal (Real.exp (-1)) * ∫⁻ U in A, ENNReal.ofReal
          (Real.exp (-c' * cells n - (witDatum Lg R g).act Lg n U)) ∂(Lat3.eta n G)
          ≤ witness Lg n R c' g A) := by
  refine ⟨fun A hA => ?_, fun A hA hD => ?_⟩
  · rw [witness, withDensity_apply _ hA]
    refine lintegral_mono fun U => ?_
    by_cases hU : U ∈ {U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4}
    · rw [indicator_of_mem hU, indicator_of_mem hU, witDatum_act, one_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have : (0 : ℝ) ≤ cells n := Nat.cast_nonneg _
      linarith
    · rw [indicator_of_notMem hU]
      exact zero_le
  · rw [witness, withDensity_apply _ hA]
    have e : ∫⁻ U in A, ({U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4}.indicator
          (fun U => ENNReal.ofReal (Real.exp (-c' * cells n - (witDatum Lg R g).act Lg n U)))) U
          ∂(Lat3.eta n G)
        = ∫⁻ U in A, ENNReal.ofReal (Real.exp (-c' * cells n - (witDatum Lg R g).act Lg n U))
          ∂(Lat3.eta n G) := by
      refine setLIntegral_congr_fun hA fun U hU => ?_
      have : U ∈ {U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4} :=
        fun z I => (hD hU z I).1
      rw [indicator_of_mem this]
    rw [e]
    refine (mul_le_mul_left (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by norm_num))) _).trans_eq
      (one_mul _)

/-- **Non-vacuity of 8b.** For every torus, `c'`, `0 < g`, `q` there are a finite measure `ν` and a datum
satisfying all the hypotheses of `onelevel_bound` on (Up) and (Lo), with `κ̂ = 1`. -/
theorem onelevel_inputs_hold (n : Lat3.Tor) [∀ i, NeZero (n i)] (R : ℕ) (c' g q : ℝ) :
    ∃ (ν : Measure (Lat3.Conf n G)) (_ : IsFiniteMeasure ν) (x : Datum Lg),
      x.g = g ∧ 0 ≤ x.p ∧ x.η ≤ 1 ∧
      (∀ A : Set (Lat3.Conf n G), MeasurableSet A → ν A ≤ ∫⁻ U in A, ENNReal.ofReal
          ({U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4}.indicator
            (fun U => Real.exp (-c' * cells n + cells n
              - (1 / (1 * g ^ 2)) * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2)) U) ∂(Lat3.eta n G)) ∧
      (∀ A : Set (Lat3.Conf n G), MeasurableSet A → A ⊆ Lat3.Dgood Lg n q g →
          ENNReal.ofReal (Real.exp (-1)) * ∫⁻ U in A, ENNReal.ofReal
            (Real.exp (-c' * cells n - x.act Lg n U)) ∂(Lat3.eta n G) ≤ ν A) :=
  ⟨witness Lg n R c' g, witness_finite Lg n R c' g, witDatum Lg R g, rfl, le_rfl, zero_le_one,
    witness_bounds Lg n R c' g q⟩

end UVLean.Rp
