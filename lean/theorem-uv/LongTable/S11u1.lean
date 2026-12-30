/- Reply 26/27 independence by owner (job C4, job D): an integral over `α → V` of a product of functions,
each of which reads only the coordinates of one fibre of `own : α → ι`, is the product of the integrals
over the fibres. No `sorry`. -/
import Mathlib

open MeasureTheory

namespace UVLean
namespace Gauss

section sigma
variable {ι : Type} [Fintype ι] {F : ι → Type} [∀ c, Fintype (F c)] {V : Type} [MeasurableSpace V]
  (μ : Measure V) [SigmaFinite μ]

theorem sigma_pi_map :
    (Measure.pi (fun c => Measure.pi (fun _ : F c => μ))).map
      (MeasurableEquiv.piCurry (fun c (_ : F c) => V)).symm =
    Measure.pi (fun _ : (Σ c, F c) => μ) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have : (MeasurableEquiv.piCurry (fun c (_ : F c) => V)).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun c => Set.univ.pi (fun a => s ⟨c, a⟩)) := by
    ext y; simp [MeasurableEquiv.coe_piCurry_symm, Sigma.uncurry]
    exact Sigma.forall
  rw [this, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_sigma]

theorem integral_sigma_prod (φ : ∀ c, (F c → V) → ℝ) :
    ∫ y : (Σ c, F c) → V, ∏ c, φ c (fun a => y ⟨c, a⟩) ∂(Measure.pi fun _ => μ) =
      ∏ c, ∫ z : F c → V, φ c z ∂(Measure.pi fun _ => μ) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piCurry (fun c (_ : F c) => V)).symm
      (Measure.pi (fun c => Measure.pi (fun _ : F c => μ))) (Measure.pi (fun _ : (Σ c, F c) => μ)) :=
    ⟨(MeasurableEquiv.piCurry (fun c (_ : F c) => V)).symm.measurable, sigma_pi_map μ⟩
  rw [← hmp.integral_comp' (f := (MeasurableEquiv.piCurry (fun c (_ : F c) => V)).symm)]
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := ι) (E := fun c => F c → V) φ
    (μ := fun c => Measure.pi (fun _ : F c => μ))
  simpa [MeasurableEquiv.coe_piCurry_symm, Sigma.uncurry] using this

end sigma

section fibres
variable {α ι : Type} [Fintype α] [Fintype ι] (own : α → ι) {V : Type} [MeasurableSpace V]
  (μ : Measure V) [SigmaFinite μ]

/-- **independence by owner**: the integral over `α → V` of `∏_c φ_c(x restricted to the fibre c)` -/
theorem integral_fibre_prod [DecidableEq ι] (φ : ∀ c, ({a // own a = c} → V) → ℝ) :
    ∫ x : α → V, ∏ c, φ c (fun a => x a.1) ∂(Measure.pi fun _ => μ) =
      ∏ c, ∫ z : {a // own a = c} → V, φ c z ∂(Measure.pi fun _ => μ) := by
  let e : (Σ c, {a // own a = c}) ≃ α := Equiv.sigmaFiberEquiv own
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : α => V) e)
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
    measurePreserving_piCongrLeft (α := fun _ : α => V) (fun _ => μ) e
  rw [← hmp.integral_comp' (f := MeasurableEquiv.piCongrLeft (fun _ : α => V) e)]
  rw [← integral_sigma_prod μ φ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  refine Finset.prod_congr rfl fun c _ => ?_
  congr 1
  funext a
  have := Equiv.piCongrLeft_apply_apply (fun _ : α => V) e y ⟨c, a⟩
  simpa [MeasurableEquiv.coe_piCongrLeft, e, Equiv.sigmaFiberEquiv] using this

end fibres

end Gauss
end UVLean
