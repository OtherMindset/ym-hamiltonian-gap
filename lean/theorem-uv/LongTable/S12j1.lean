/- Reply 29, T4/T5: the Gaussian average of a function that depends only on the fibres over a set `A` of owners is
a ratio of integrals over the coordinates owned by `A`. No `sorry`. -/
import LongTable.S11u6
import LongTable.S11s3

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι] (own : α → ι)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure]
  (a : ∀ c, ({x // own x = c} → V) → ℝ) (A : Finset ι)

/-- the coordinates owned by `A` -/
def inAo (e : α) : Bool := decide (own e ∈ A)

/-- extension by zero from the coordinates owned by `A` -/
def extAo (z : {e // inAo own A e = true} → V) : α → V := fun e => if h : inAo own A e = true then z ⟨e, h⟩ else 0

/-- extension by zero from the coordinates not owned by `A` -/
def extBo (z : {e // inAo own A e = false} → V) : α → V := fun e => if h : inAo own A e = false then z ⟨e, h⟩ else 0

/-- `Σ_{c∈A} a_c` -/
def wAo (z : {e // inAo own A e = true} → V) : ℝ := ∑ c ∈ A, a c (fun e => extAo own A z e.1)

/-- `Σ_{c∉A} a_c` -/
def wBo (z : {e // inAo own A e = false} → V) : ℝ := ∑ c ∈ Aᶜ, a c (fun e => extBo own A z e.1)

theorem sumFib_split (x : α → V) :
    sumFib own a x = wAo own a A (fun e => x e.1) + wBo own a A (fun e => x e.1) := by
  unfold sumFib wAo wBo
  rw [← Finset.sum_add_sum_compl A]
  congr 1
  · refine Finset.sum_congr rfl fun c hc => ?_
    congr 1; funext e
    have : inAo own A e.1 = true := by simp [inAo, e.2, hc]
    simp [extAo, this]
  · refine Finset.sum_congr rfl fun c hc => ?_
    congr 1; funext e
    have : inAo own A e.1 = false := by simp [inAo, e.2, (Finset.mem_compl.1 hc)]
    simp [extBo, this]

theorem Eav_restrict (f : (α → V) → ℝ) (hf : ∀ x x', (∀ e, own e ∈ A → x e = x' e) → f x = f x')
    (hZ : 0 < Zg (Measure.pi fun _ : α => μ) (sumFib own a)) :
    Eav (Measure.pi fun _ : α => μ) (sumFib own a) f =
      (∫ z, f (extAo own A z) * Real.exp (-((1 / 2) * wAo own a A z)) ∂(Measure.pi fun _ : {e // inAo own A e = true} => μ)) /
        ∫ z, Real.exp (-((1 / 2) * wAo own a A z)) ∂(Measure.pi fun _ : {e // inAo own A e = true} => μ) := by
  classical
  have key : ∀ F : (α → V) → ℝ, (∀ x x', (∀ e, own e ∈ A → x e = x' e) → F x = F x') →
      ∫ x, F x * gw (sumFib own a) x ∂(Measure.pi fun _ : α => μ) =
        (∫ z, F (extAo own A z) * Real.exp (-((1 / 2) * wAo own a A z)) ∂(Measure.pi fun _ : {e // inAo own A e = true} => μ)) *
          ∫ z, Real.exp (-((1 / 2) * wBo own a A z)) ∂(Measure.pi fun _ : {e // inAo own A e = false} => μ) := by
    intro F hF
    have := integral_fibre_prod (fun e => inAo own A e) μ
      (fun c => Bool.rec (motive := fun c => ({e // inAo own A e = c} → V) → ℝ)
        (fun z => Real.exp (-((1 / 2) * wBo own a A z))) (fun z => F (extAo own A z) * Real.exp (-((1 / 2) * wAo own a A z))) c)
    simp only [Fintype.prod_bool] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    have hx : F x = F (extAo own A (fun e => x e.1)) := hF _ _ (fun e he => by
      have : inAo own A e = true := by simp [inAo, he]
      simp [extAo, this])
    rw [hx]
    unfold gw
    rw [sumFib_split own a A x]
    rw [show -(1 / 2 * (wAo own a A (fun e => x e.1) + wBo own a A (fun e => x e.1))) =
      -(1 / 2 * wAo own a A (fun e => x e.1)) + -(1 / 2 * wBo own a A (fun e => x e.1)) by ring, Real.exp_add]
    ring
  have hZ' : Zg (Measure.pi fun _ : α => μ) (sumFib own a) =
      (∫ z, Real.exp (-((1 / 2) * wAo own a A z)) ∂(Measure.pi fun _ : {e // inAo own A e = true} => μ)) *
        ∫ z, Real.exp (-((1 / 2) * wBo own a A z)) ∂(Measure.pi fun _ : {e // inAo own A e = false} => μ) := by
    have := key (fun _ => 1) (fun _ _ _ => rfl)
    simp only [one_mul] at this
    exact this
  have hJ : (∫ z, Real.exp (-((1 / 2) * wBo own a A z)) ∂(Measure.pi fun _ : {e // inAo own A e = false} => μ)) ≠ 0 := by
    intro h0
    rw [hZ', h0, mul_zero] at hZ
    exact lt_irrefl _ hZ
  unfold Eav
  have e1 : ∀ x, f x * (gw (sumFib own a) x / Zg (Measure.pi fun _ : α => μ) (sumFib own a)) =
      (f x * gw (sumFib own a) x) / Zg (Measure.pi fun _ : α => μ) (sumFib own a) := fun x => by ring
  simp only [e1]
  rw [integral_div, key f hf, hZ']
  exact mul_div_mul_right _ _ hJ

end Gauss
end UVLean
