/- Reply 29, T4/T5: transport of the restricted Gaussian average along a bijection of the owned coordinates.
No `sorry`. -/
import LongTable.S12j1

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

theorem piCongr_apply' {β β' V : Type} [MeasurableSpace V] (e : β ≃ β') (z : β → V) (b : β') :
    (MeasurableEquiv.piCongrLeft (fun _ : β' => V) e z) b = z (e.symm b) := by
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

theorem integral_transport {β β' V : Type} [Fintype β] [Fintype β'] [MeasurableSpace V] (μ : Measure V) [SigmaFinite μ]
    (e : β ≃ β') (g : (β' → V) → ℝ) :
    ∫ z, g (fun b => z (e.symm b)) ∂(Measure.pi fun _ : β => μ) = ∫ y, g y ∂(Measure.pi fun _ : β' => μ) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : β' => V) e)
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
    measurePreserving_piCongrLeft (α := fun _ : β' => V) (fun _ => μ) e
  rw [← hmp.integral_comp' (f := MeasurableEquiv.piCongrLeft (fun _ : β' => V) e)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show g _ = g _
  congr 1
  funext b
  exact (piCongr_apply' e z b).symm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure]

theorem Eav_transfer {α₁ ι₁ α₂ ι₂ : Type} [Fintype α₁] [Fintype ι₁] [DecidableEq ι₁] [Fintype α₂] [Fintype ι₂]
    [DecidableEq ι₂] (own₁ : α₁ → ι₁) (own₂ : α₂ → ι₂)
    (a₁ : ∀ c, ({x // own₁ x = c} → V) → ℝ) (a₂ : ∀ c, ({x // own₂ x = c} → V) → ℝ)
    (A₁ : Finset ι₁) (A₂ : Finset ι₂)
    (e : {x // inAo own₁ A₁ x = true} ≃ {x // inAo own₂ A₂ x = true})
    (f₁ : (α₁ → V) → ℝ) (f₂ : (α₂ → V) → ℝ)
    (hf₁ : ∀ x x', (∀ e, own₁ e ∈ A₁ → x e = x' e) → f₁ x = f₁ x')
    (hf₂ : ∀ x x', (∀ e, own₂ e ∈ A₂ → x e = x' e) → f₂ x = f₂ x')
    (hZ₁ : 0 < Zg (Measure.pi fun _ : α₁ => μ) (sumFib own₁ a₁))
    (hZ₂ : 0 < Zg (Measure.pi fun _ : α₂ => μ) (sumFib own₂ a₂))
    (hfc : ∀ z, f₂ (extAo own₂ A₂ (fun b => z (e.symm b))) = f₁ (extAo own₁ A₁ z))
    (hw : ∀ z, wAo own₂ a₂ A₂ (fun b => z (e.symm b)) = wAo own₁ a₁ A₁ z) :
    Eav (Measure.pi fun _ : α₂ => μ) (sumFib own₂ a₂) f₂ = Eav (Measure.pi fun _ : α₁ => μ) (sumFib own₁ a₁) f₁ := by
  rw [Eav_restrict own₂ μ a₂ A₂ f₂ hf₂ hZ₂, Eav_restrict own₁ μ a₁ A₁ f₁ hf₁ hZ₁]
  rw [← integral_transport μ e (fun y => f₂ (extAo own₂ A₂ y) * Real.exp (-((1 / 2) * wAo own₂ a₂ A₂ y))),
    ← integral_transport μ e (fun y => Real.exp (-((1 / 2) * wAo own₂ a₂ A₂ y)))]
  simp only [hfc, hw]

end Gauss
end UVLean
