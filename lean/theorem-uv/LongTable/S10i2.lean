/- Reply 22, A5, part 2: change of variables for product measures. No `sorry`. -/
import LongTable.S10i1

open MeasureTheory
open scoped ENNReal

namespace UVLean

theorem pi_withDensity {X : Type} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν] (ι : Type) [Fintype ι]
    (d : X → ℝ≥0∞) (hd : Measurable d) [SigmaFinite (ν.withDensity d)] :
    Measure.pi (fun _ : ι => ν.withDensity d) =
      (Measure.pi (fun _ : ι => ν)).withDensity (fun x => ∏ i, d (x i)) := by
  refine Measure.pi_eq (fun s hs => ?_)
  have hm : Measurable (fun x : ι → X => ∏ i, d (x i)) :=
    Finset.measurable_prod _ fun i _ => hd.comp (measurable_pi_apply i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : ∀ x : ι → X, (Set.univ.pi s).indicator (fun x => ∏ i, d (x i)) x =
      ∏ i, (s i).indicator d (x i) := by
    intro x
    by_cases hx : ∀ i, x i ∈ s i
    · rw [Set.indicator_of_mem (by simpa using hx)]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i) d).symm
    · push_neg at hx
      obtain ⟨i, hi⟩ := hx
      rw [Set.indicator_of_notMem (by simpa using ⟨i, hi⟩)]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi d)).symm
  simp only [e]
  rw [lintegral_pi_prod ν ι (fun i => (s i).indicator d) (fun i => hd.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

theorem pi_CV {ι : Type} [Fintype ι] {X H : Type} [MeasurableSpace X] [MeasurableSpace H]
    (ν : Measure X) [SigmaFinite ν] (μ : Measure H) [SigmaFinite μ] (S : Set H) (hS : MeasurableSet S)
    (Ψ : X → H) (hΨ : Measurable Ψ) (d : X → ℝ≥0∞) (hd : Measurable d)
    [SigmaFinite (ν.withDensity d)] (h1 : μ.restrict S = (ν.withDensity d).map Ψ)
    (F : (ι → H) → ℝ≥0∞) (hF : Measurable F) (hsupp : ∀ h, F h ≠ 0 → ∀ i, h i ∈ S) :
    ∫⁻ h, F h ∂Measure.pi (fun _ : ι => μ) =
      ∫⁻ x, F (fun i => Ψ (x i)) * ∏ i, d (x i) ∂Measure.pi (fun _ : ι => ν) := by
  have hmΨ : ∀ i : ι, Measurable (fun x : X => Ψ x) := fun _ => hΨ
  have e1 : ∫⁻ h, F h ∂Measure.pi (fun _ : ι => μ) = ∫⁻ h, F h ∂(Measure.pi fun _ : ι => μ.restrict S) := by
    rw [← Measure.restrict_pi_pi (fun _ : ι => μ) (fun _ => S)]
    rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ => hS)]
    refine lintegral_congr fun h => ?_
    by_cases hh : ∀ i, h i ∈ S
    · rw [Set.indicator_of_mem (by simpa using hh)]
    · rw [Set.indicator_of_notMem (by simpa using hh)]
      by_contra hne
      exact hh (hsupp h hne)
  have hsf : SigmaFinite ((ν.withDensity d).map Ψ) := by rw [← h1]; infer_instance
  rw [e1, h1]
  have : ∀ _ : ι, SigmaFinite ((ν.withDensity d).map Ψ) := fun _ => hsf
  rw [← Measure.pi_map_pi (μ := fun _ : ι => ν.withDensity d) (f := fun _ => Ψ) (fun _ => hΨ.aemeasurable)]
  rw [lintegral_map (f := F) (g := fun (x : ι → X) i => Ψ (x i)) hF (measurable_pi_iff.2 fun i => hΨ.comp (measurable_pi_apply i))]
  rw [pi_withDensity ν ι d hd]
  rw [lintegral_withDensity_eq_lintegral_mul (Measure.pi fun _ : ι => ν)
    (f := fun x : ι → X => ∏ i, d (x i)) (Finset.measurable_prod _ fun i _ => hd.comp (measurable_pi_apply i))
    (g := fun x : ι → X => F fun i => Ψ (x i))
    (hF.comp (measurable_pi_iff.2 fun i => hΨ.comp (measurable_pi_apply i)))]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [mul_comm]

end UVLean
