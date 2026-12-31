/- Reply 33, job K3: product of `withDensity` measures (helper for lemma P). No `sorry`. -/
import LongTable.S13e2

open MeasureTheory MeasureTheory.Measure

namespace UVLean

universe u

theorem pi_smul_withDensity {X : Type u} [MeasurableSpace X] (E : Type u) [Fintype E]
    (m : Measure X) [SigmaFinite m] (ρ : X → ENNReal) (hρ : Measurable ρ) (c : ENNReal)
    [SigmaFinite (c • m.withDensity ρ)] :
    Measure.pi (fun _ : E => c • m.withDensity ρ) =
      c ^ Fintype.card E • (Measure.pi (fun _ : E => m)).withDensity (fun z => ∏ e, ρ (z e)) := by
  refine (Measure.pi_eq (μ := fun _ : E => c • m.withDensity ρ) (fun s hs => ?_))
  have hm : ∀ e, Measurable ((s e).indicator ρ) := fun e => hρ.indicator (hs e)
  have h1 : (Measure.pi (fun _ : E => m)).withDensity (fun z => ∏ e, ρ (z e)) (Set.univ.pi s) =
      ∏ e, m.withDensity ρ (s e) := by
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have : ∀ z : E → X, (Set.univ.pi s).indicator (fun z => ∏ e, ρ (z e)) z = ∏ e, (s e).indicator ρ (z e) := by
      intro z
      by_cases hz : z ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hz]
        refine Finset.prod_congr rfl (fun e _ => ?_)
        rw [Set.indicator_of_mem (hz e (Set.mem_univ e))]
      · rw [Set.indicator_of_notMem hz]
        simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
        obtain ⟨e, he⟩ := hz
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
        rw [Set.indicator_of_notMem he]
    simp_rw [this]
    rw [lintegral_pi_prod_aux E (fun _ => m) (fun e => (s e).indicator ρ) hm]
    refine Finset.prod_congr rfl (fun e _ => ?_)
    rw [withDensity_apply _ (hs e), ← lintegral_indicator (hs e)]
  rw [Measure.smul_apply, h1, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end UVLean
