/- Lemma M: marginalisation of a slab kernel, generic, no group.
   `lift R` is a kernel on `X × Z` that uses the next slab only through its start slice; `marg ν R` integrates the
   middle variable out.  `tr (pw (lift R) n) = tr (pw (marg R) n)`. -/
import LongTable.KernelAlgebra

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
variable {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
  (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Z) [IsFiniteMeasure ν]

/-- The lifted slab kernel on `X × Z`: `ev (a, b) = R (a, b.1)`. -/
def lift (R : C((X × Z) × X, ℝ)) : Ker (μ.prod ν) :=
  Ker.ofC ⟨fun p => R (p.1, p.2.1), R.continuous.comp (by fun_prop)⟩

/-- The marginal kernel on `X`: `ev (U, V) = ∫ R ((U, z), V) dν(z)`. -/
def marg (R : C((X × Z) × X, ℝ)) : Ker μ :=
  Ker.ofC ⟨fun p => ∫ z, R ((p.1, z), p.2) ∂ν, by
    have := continuous_parametric_integral_of_continuous (μ := ν) (s := Set.univ)
      (f := fun (p : X × X) (z : Z) => R ((p.1, z), p.2))
      (R.continuous.comp (by fun_prop)) isCompact_univ
    simpa [Measure.restrict_univ] using this⟩

variable {μ ν}

theorem ev_lift (R : C((X × Z) × X, ℝ)) (p : (X × Z) × (X × Z)) :
    (lift μ ν R).ev p = R (p.1, p.2.1) := rfl

theorem ev_marg (R : C((X × Z) × X, ℝ)) (p : X × X) :
    (marg μ ν R).ev p = ∫ z, R ((p.1, z), p.2) ∂ν := rfl

theorem pw_lift_indep (R : C((X × Z) × X, ℝ)) (n : ℕ) (a : X × Z) (V : X) (z z' : Z) :
    (pw (lift μ ν R) n).ev (a, (V, z)) = (pw (lift μ ν R) n).ev (a, (V, z')) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    show (lift μ ν R * pw (lift μ ν R) n).ev (a, (V, z)) = (lift μ ν R * pw (lift μ ν R) n).ev (a, (V, z'))
    simp only [Ker.ev_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only []
    rw [ih w]

theorem int_pw_lift (R : C((X × Z) × X, ℝ)) (n : ℕ) (U : X) (b : X × Z) :
    ∫ z, (pw (lift μ ν R) n).ev ((U, z), b) ∂ν = (pw (marg μ ν R) n).ev (U, b.1) := by
  induction n generalizing U b with
  | zero => rfl
  | succ n ih =>
    show ∫ z, (lift μ ν R * pw (lift μ ν R) n).ev ((U, z), b) ∂ν
      = (marg μ ν R * pw (marg μ ν R) n).ev (U, b.1)
    simp only [Ker.ev_mul]
    -- RHS via the induction hypothesis
    have hR : ∀ U' : X, (pw (marg μ ν R) n).ev (U', b.1) = ∫ z', (pw (lift μ ν R) n).ev ((U', z'), b) ∂ν :=
      fun U' => (ih U' b).symm
    simp_rw [hR, ev_marg]
    -- LHS: unfold the product measure
    have hL : ∀ z : Z, ∫ w, (lift μ ν R).ev ((U, z), w) * (pw (lift μ ν R) n).ev (w, b) ∂(μ.prod ν)
        = ∫ U', ∫ z', R ((U, z), U') * (pw (lift μ ν R) n).ev ((U', z'), b) ∂ν ∂μ := by
      intro z
      simp only [ev_lift]
      rw [integral_prod]
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact (R.continuous.comp (continuous_const.prodMk continuous_fst)).mul
        ((pw (lift μ ν R) n).continuous_ev.comp (continuous_id.prodMk continuous_const))
    simp_rw [hL]
    -- swap z and U'
    have hs := integral_integral_swap (μ := ν) (ν := μ)
      (f := fun z U' => ∫ z', R ((U, z), U') * (pw (lift μ ν R) n).ev ((U', z'), b) ∂ν)
      (by
        have h1 : Continuous (fun q : Z × X => ∫ z', R ((U, q.1), q.2) * (pw (lift μ ν R) n).ev ((q.2, z'), b) ∂ν) := by
          have := continuous_parametric_integral_of_continuous (μ := ν) (s := Set.univ)
            (f := fun (q : Z × X) (z' : Z) => R ((U, q.1), q.2) * (pw (lift μ ν R) n).ev ((q.2, z'), b))
            (by
              have := R.continuous
              have := (pw (lift μ ν R) n).continuous_ev
              fun_prop) isCompact_univ
          simpa [Measure.restrict_univ] using this
        exact h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
    simp only []
    -- ∫_z ∫_{z'} R(z,U') P(U',z') = (∫_z R(z,U')) (∫_{z'} P(U',z'))
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only []
    rw [integral_const_mul]

theorem tr_pw_lift (R : C((X × Z) × X, ℝ)) (n : ℕ) (z0 : Z) :
    Ker.tr (μ.prod ν) (pw (lift μ ν R) n) = Ker.tr μ (pw (marg μ ν R) n) := by
  rw [Ker.tr_apply, Ker.tr_apply]
  have hc : Continuous (fun w : X × Z => (pw (lift μ ν R) n).ev (w, w)) :=
    (pw (lift μ ν R) n).continuous_ev.comp (continuous_id.prodMk continuous_id)
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only []
  have : ∀ z, (pw (lift μ ν R) n).ev ((U, z), (U, z)) = (pw (lift μ ν R) n).ev ((U, z), (U, z0)) :=
    fun z => pw_lift_indep R n (U, z) U z z0
  simp_rw [this]
  exact int_pw_lift R n U (U, z0)


theorem kmul_pw_gen {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} [IsFiniteMeasure m] (k : Ker m) (n : ℕ) :
    ∀ j : ℕ, Ker.kmul k n (pw k j) = pw k (n + j) := by
  induction n with
  | zero => intro j; simp [Ker.kmul]
  | succ n ih =>
    intro j
    show Ker.kmul k n (k * pw k j) = _
    have : k * pw k j = pw k (j + 1) := rfl
    rw [this, ih]; congr 1; omega

/-- **(M)** `∫ ∏_{i<n} R(w_i, (w_{i+1}).1) · R(w_n, (w_0).1) = tr (marg R)^{n+1}`. -/
theorem chain_marg (R : C((X × Z) × X, ℝ)) (n : ℕ) (z0 : Z) :
    ∫ w : Fin (n + 1) → X × Z,
        (∏ i : Fin n, R (w i.castSucc, (w i.succ).1)) * R (w (Fin.last n), (w 0).1)
      ∂(Measure.pi fun _ => μ.prod ν) = Ker.tr μ (pw (marg μ ν R) n) := by
  have h := Ker.Ichain_eq (lift μ ν R) n (lift μ ν R)
  have h2 : Ker.kmul (lift μ ν R) n (lift μ ν R) = pw (lift μ ν R) n := by
    have := kmul_pw_gen (lift μ ν R) n 0
    simpa [pw] using this
  rw [h2] at h
  unfold Ker.Ichain at h
  simp only [ev_lift] at h
  rw [h]
  exact tr_pw_lift R n z0

end
end UVLean
