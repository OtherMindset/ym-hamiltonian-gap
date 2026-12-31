/- Reply 33, job K3: ENNReal Fubini for `Measure.pi` over a finite index type (helper for lemma P). No `sorry`. -/
import Mathlib

open MeasureTheory MeasureTheory.Measure

namespace UVLean

universe u

theorem lintegral_pi_prod_aux {X : Type u} [MeasurableSpace X] (ι : Type u) [Fintype ι] :
      ∀ (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)]
      (g : ι → X → ENNReal), (∀ i, Measurable (g i)) →
      ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, g i x ∂(μ i) := by
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)]
      (g : ι → X → ENNReal), (∀ i, Measurable (g i)) →
      ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, g i x ∂(μ i)) ?_ ?_ ?_ ι
  · intro α β _ e ih μ _ g hg
    letI : Fintype α := Fintype.ofEquiv β e.symm
    have ih' := @ih (fun a => μ (e a)) (fun a => inferInstance) (fun a => g (e a)) (fun a => hg _)
    have mp := measurePreserving_piCongrLeft (α := fun _ : β => X) (fun b => μ b) e
    have h1 : ∫⁻ x, ∏ b, g b (x b) ∂(Measure.pi μ) =
        ∫⁻ y, ∏ b, g b ((MeasurableEquiv.piCongrLeft (fun _ : β => X) e y) b) ∂(Measure.pi fun a => μ (e a)) :=
      (mp.lintegral_comp (f := fun x => ∏ b, g b (x b))
        (Finset.measurable_prod _ (fun b _ => (hg b).comp (measurable_pi_apply b)))).symm
    rw [h1]
    have h2 : ∀ y : α → X, ∏ b, g b ((MeasurableEquiv.piCongrLeft (fun _ : β => X) e y) b) = ∏ a, g (e a) (y a) := by
      intro y
      rw [← e.prod_comp]
      refine Finset.prod_congr rfl (fun a _ => ?_)
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp_rw [h2]
    rw [ih', ← e.prod_comp]
  · intro μ _ g hg
    simp
  · intro ι _ ih μ _ g hg
    rw [← pi_map_piOptionEquivProd (β := fun _ : Option ι => X) μ]
    rw [lintegral_map_equiv]
    have h3 : ∀ z : (ι → X) × X, ∏ i, g i ((MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => X)).symm z i) =
        (∏ i, g (some i) (z.1 i)) * g none z.2 := by
      intro z
      rw [Fintype.prod_option]
      have hn : (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => X)).symm z none = z.2 := rfl
      have hs : ∀ i, (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => X)).symm z (some i) = z.1 i := fun i => rfl
      simp only [hn, hs, mul_comm]
    simp_rw [h3]
    have hm : Measurable (fun x : ι → X => ∏ i, g (some i) (x i)) :=
      Finset.measurable_prod _ (fun b _ => (hg _).comp (measurable_pi_apply b))
    rw [lintegral_prod_mul (f := fun x : ι → X => ∏ i, g (some i) (x i)) (g := g none) hm.aemeasurable (hg none).aemeasurable,
      ih (fun i => μ (some i)) (fun i => g (some i)) (fun i => hg _), Fintype.prod_option, mul_comm]

end UVLean
