/- Reply 22, A5, part 1: the lintegral of a product function over a product measure. No `sorry`. -/
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace UVLean

theorem lintegral_pi_prod {E : Type} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (ι : Type) [Fintype ι] (f : ι → E → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : ι => μ) = ∏ i, ∫⁻ x, f i x ∂μ := by
  revert f
  refine Fintype.induction_empty_option (P := fun (α : Type) [Fintype α] => ∀ f : α → E → ℝ≥0∞,
    (∀ i, Measurable (f i)) → ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : α => μ) = ∏ i, ∫⁻ x, f i x ∂μ)
    ?_ ?_ ?_ ι
  · intro α β _ e IH f hf
    letI : Fintype α := Fintype.ofEquiv β e.symm
    have hmp := measurePreserving_piCongrLeft (fun _ : β => μ) e
    have hemb := (MeasurableEquiv.piCongrLeft (fun _ : β => E) e).measurableEmbedding
    rw [← hmp.lintegral_comp_emb hemb]
    have := IH (fun i => f (e i)) (fun i => hf _)
    rw [← Equiv.prod_comp e (fun j => ∫⁻ x, f j x ∂μ)]
    rw [← this]
    refine lintegral_congr fun x => ?_
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  · intro f hf
    simp [Measure.pi_of_empty]
  · intro α _ IH f hf
    have h1 := Measure.pi_map_piOptionEquivProd (fun _ : Option α => μ)
    rw [← h1]
    rw [lintegral_map_equiv]
    simp only [Fintype.prod_option]
    have : ∀ p : (α → E) × E, f none ((MeasurableEquiv.piOptionEquivProd (fun _ : Option α => E)).symm p none) *
        ∏ i, f (some i) ((MeasurableEquiv.piOptionEquivProd (fun _ : Option α => E)).symm p (some i)) =
        (∏ i, f (some i) (p.1 i)) * f none p.2 := by
      intro p
      rw [mul_comm]
      rfl
    simp only [this]
    rw [lintegral_prod_mul (f := fun u : α → E => ∏ i, f (some i) (u i)) (g := f none)]
    · rw [IH (fun i => f (some i)) (fun i => hf _), mul_comm]
    · exact (Finset.measurable_prod _ fun i _ => (hf (some i)).comp (measurable_pi_apply i)).aemeasurable
    · exact (hf none).aemeasurable

end UVLean
