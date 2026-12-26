/- Free-integral bounds for Lemma SL, step (iii): `a^{2L²} ≤ x_T(U,V) ≤ b^{2L²}` and the same for
`Z_free(T) = ∫ x_T(U,U) dU`. -/
import LongTable.ZGeneric

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

/-- The free integral `Z_free(T) = ∫ x_T(U, U) dU` (the value of `Z_m` at `λ = 0`). -/
noncomputable def Zfree (D : Gauge G) (T : ℝ) (L : ℕ) [NeZero L] : ℝ := ∫ U, xf D T U U ∂(μL L G)

/-- Extreme values of the heat kernel at a fixed time. -/
theorem exists_pmin_pmax (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) :
    (∃ a : ℝ, 0 < a ∧ ∀ g, a ≤ D.p t g) ∧ (∃ b : ℝ, 0 < b ∧ ∀ g, D.p t g ≤ b) := by
  have hc := cont_p_slice D hK ht
  obtain ⟨g0, -, hg0⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := G)) hc.continuousOn
  obtain ⟨g1, -, hg1⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := G)) hc.continuousOn
  exact ⟨⟨D.p t g0, hK.pos t ht g0, fun g => hg0 (mem_univ g)⟩,
    ⟨D.p t g1, hK.pos t ht g1, fun g => hg1 (mem_univ g)⟩⟩

theorem qf_ge (D : Gauge G) {t a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ g, a ≤ D.p t g) (U V : Link L → G) :
    a ^ (2 * L ^ 2) ≤ qf D t U V := by
  unfold qf
  have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Link L => a)
    (g := fun e : Link L => D.p t ((U e)⁻¹ * V e)) (fun _ _ => ha0) (fun e _ => ha _)
  simpa [Finset.prod_const, Finset.card_univ, card_link, mul_comm, pow_two, mul_assoc] using this

theorem qf_le (D : Gauge G) (hK : KernelFacts D) {t b : ℝ} (ht : 0 < t) (hb : ∀ g, D.p t g ≤ b)
    (U V : Link L → G) : qf D t U V ≤ b ^ (2 * L ^ 2) := by
  unfold qf
  have := Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Link L => b)
    (f := fun e : Link L => D.p t ((U e)⁻¹ * V e)) (fun e _ => (hK.pos t ht _).le) (fun e _ => hb _)
  simpa [Finset.prod_const, Finset.card_univ, card_link, mul_comm, pow_two, mul_assoc] using this

theorem xf_bounds (D : Gauge G) (hK : KernelFacts D) {t a b : ℝ} (ht : 0 < t) (ha0 : 0 ≤ a)
    (ha : ∀ g, a ≤ D.p t g) (hb : ∀ g, D.p t g ≤ b) (U V : Link L → G) :
    a ^ (2 * L ^ 2) ≤ xf D t U V ∧ xf D t U V ≤ b ^ (2 * L ^ 2) := by
  have hcont : Continuous (fun h : Sites L → G => qf D t U (gact h V)) :=
    (cont_qf (L := L) D hK ht).comp (continuous_const.prodMk (continuous_gact_pair.comp
      (continuous_id.prodMk continuous_const)))
  have hint : Integrable (fun h : Sites L → G => qf D t U (gact h V)) (νL L G) := by
    refine Integrable.mono' (integrable_const (b ^ (2 * L ^ 2))) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ qf D t U (gact h V) from Finset.prod_nonneg fun e _ => (hK.pos t ht _).le)]
    exact qf_le D hK ht hb _ _
  unfold xf
  constructor
  · have := integral_mono (integrable_const (a ^ (2 * L ^ 2))) hint (fun h => qf_ge D ha0 ha U (gact h V))
    simpa using this
  · have := integral_mono hint (integrable_const (b ^ (2 * L ^ 2))) (fun h => qf_le D hK ht hb U (gact h V))
    simpa using this

theorem Zfree_bounds (D : Gauge G) (hK : KernelFacts D) {t a b : ℝ} (ht : 0 < t) (ha0 : 0 ≤ a)
    (ha : ∀ g, a ≤ D.p t g) (hb : ∀ g, D.p t g ≤ b) :
    a ^ (2 * L ^ 2) ≤ Zfree D t L ∧ Zfree D t L ≤ b ^ (2 * L ^ 2) := by
  have hcont : Continuous (fun U : Link L → G => xf D t U U) :=
    (cont_xf (L := L) D hK ht).comp (continuous_id.prodMk continuous_id)
  have hb0 : 0 ≤ b ^ (2 * L ^ 2) := by
    have : 0 < b := lt_of_lt_of_le (hK.pos t ht 1) (hb 1)
    positivity
  have hint : Integrable (fun U : Link L → G => xf D t U U) (μL L G) := by
    refine Integrable.mono' (integrable_const (b ^ (2 * L ^ 2))) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)
    have := xf_bounds D hK ht ha0 ha hb U U
    rw [Real.norm_eq_abs, abs_of_nonneg ((pow_nonneg ha0 _).trans this.1)]
    exact this.2
  unfold Zfree
  constructor
  · have := integral_mono (integrable_const (a ^ (2 * L ^ 2))) hint (fun U => (xf_bounds D hK ht ha0 ha hb U U).1)
    simpa using this
  · have := integral_mono hint (integrable_const (b ^ (2 * L ^ 2))) (fun U => (xf_bounds D hK ht ha0 ha hb U U).2)
    simpa using this

end
end UVLean
