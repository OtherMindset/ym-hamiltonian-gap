/- Section 7, job C (part 4): the exact index-shift identity.  No `sorry`. -/
import LongTable.S7c3

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {Λ : Type} [AddCommGroup Λ] [Fintype Λ]

theorem supp_mul_finite {f : ZP → ℝ} (hf : (Function.support f).Finite) (g : ZP → ℝ) :
    (Function.support fun d => f d * g d).Finite :=
  hf.subset (fun d hd => by
    intro h; apply hd; simp [h])

theorem supp_comp_add {f : ZP → ℝ} (hf : (Function.support f).Finite) (c : ZP) :
    (Function.support fun d => f (d + c)).Finite := by
  have : (Function.support fun d => f (d + c)) = (fun d => d + c) ⁻¹' (Function.support f) := by
    ext d; simp [Function.mem_support]
  rw [this]
  exact hf.preimage (fun a _ b _ h => by simpa using h)

theorem sum_finsum_reparam (δ : ZP →+ Λ) (F : Λ → ZP → ℝ)
    (hF : ∀ z, (Function.support (F z)).Finite) :
    ∑ z, ∑ᶠ d, F z d = ∑ q, ∑ᶠ d, F (q - δ d) d := by
  rw [sum_finsum_comm _ _ (fun z _ => hF z)]
  have h2 : ∀ d, ∑ z, F z d = ∑ q, F (q - δ d) d := fun d =>
    (Fintype.sum_equiv (Equiv.subRight (δ d)) _ _ (fun z => rfl)).symm
  rw [finsum_congr h2]
  rw [sum_finsum_comm]
  intro q _
  refine (Set.Finite.biUnion (Set.finite_univ : (Set.univ : Set Λ).Finite)
    (fun z _ => hF z)).subset ?_
  intro d hd
  simp only [Set.mem_iUnion, Function.mem_support]
  exact ⟨q - δ d, Set.mem_univ _, hd⟩

theorem supp_sub_finite (f g : ZP → ℝ) (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) : (Function.support fun d => f d - g d).Finite :=
  (hf.union hg).subset (Function.support_sub f g)

theorem finsum_sub_comp (f g : ZP → ℝ) (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    ∑ᶠ d, (f d - g d) = ∑ᶠ d, f d - ∑ᶠ d, g d := by
  have hg' : Function.HasFiniteSupport (fun d => - g d) := by
    unfold Function.HasFiniteSupport; simpa using hg
  have := finsum_add_distrib (f := f) (g := fun d => - g d) hf hg'
  simp only [← sub_eq_add_neg] at this
  rw [this, finsum_neg_distrib]; ring

/-- the exact shift identity behind Lemma C -/
theorem shift_identity (δ : ZP →+ Λ) (τ σ : Fin 3 → ZP → ℝ)
    (hτ : ∀ i, (Function.support (τ i)).Finite) (hσ : ∀ i, (Function.support (σ i)).Finite)
    (P : Λ → Fin 3 → Fin 3 → ZP → ℝ) :
    ∑ z, ∑ i, ∑ j, ∑ᶠ d, (τ i (d - eZ j) - τ i d - σ j (d + eZ i) + σ j d) * P z i j d
      = ∑ q, ((∑ i, ∑ j, ∑ᶠ d, τ i d * (P (q - δ d) i j (d + eZ j) - P (q - δ d) i j d))
          - ∑ j, ∑ i, ∑ᶠ d, σ j d * (P (q + δ (eZ i)) i j (d - eZ i) - P q i j d)) := by
  -- the four pieces, pointwise in `(z, i, j)`
  have hA : ∀ z i j, (Function.support fun d => τ i (d - eZ j) * P z i j d).Finite := fun z i j => by
    refine supp_mul_finite ?_ _
    simpa [sub_eq_add_neg] using supp_comp_add (hτ i) (- eZ j)
  have hB : ∀ z i j, (Function.support fun d => τ i d * P z i j d).Finite := fun z i j =>
    supp_mul_finite (hτ i) _
  have hC : ∀ z i j, (Function.support fun d => σ j (d + eZ i) * P z i j d).Finite := fun z i j =>
    supp_mul_finite (supp_comp_add (hσ j) (eZ i)) _
  have hD : ∀ z i j, (Function.support fun d => σ j d * P z i j d).Finite := fun z i j =>
    supp_mul_finite (hσ j) _
  have split : ∀ z i j, ∑ᶠ d, (τ i (d - eZ j) - τ i d - σ j (d + eZ i) + σ j d) * P z i j d =
      (∑ᶠ d, τ i (d - eZ j) * P z i j d) - (∑ᶠ d, τ i d * P z i j d)
        - (∑ᶠ d, σ j (d + eZ i) * P z i j d) + (∑ᶠ d, σ j d * P z i j d) := by
    intro z i j
    have e : ∀ d, (τ i (d - eZ j) - τ i d - σ j (d + eZ i) + σ j d) * P z i j d =
        ((τ i (d - eZ j) * P z i j d - τ i d * P z i j d) - σ j (d + eZ i) * P z i j d)
          + σ j d * P z i j d := fun d => by ring
    rw [finsum_congr e]
    have h1 := finsum_sub_comp _ _ (hA z i j) (hB z i j)
    have h2 := finsum_sub_comp _ _ (supp_sub_finite _ _ (hA z i j) (hB z i j)) (hC z i j)
    rw [finsum_add_distrib (supp_sub_finite _ _ (supp_sub_finite _ _ (hA z i j) (hB z i j)) (hC z i j))
      (hD z i j), h2, h1]
  have eA : ∀ i j, ∑ z, ∑ᶠ d, τ i (d - eZ j) * P z i j d =
      ∑ q, ∑ᶠ d, τ i d * P (q - δ d) i j (d + eZ j) := by
    intro i j
    have hz : ∀ z, ∑ᶠ d, τ i (d - eZ j) * P z i j d = ∑ᶠ d, τ i d * P z i j (d + eZ j) := fun z => by
      rw [← finsum_comp_equiv (Equiv.addRight (eZ j))]; simp
    rw [Finset.sum_congr rfl (fun z _ => hz z)]
    exact sum_finsum_reparam δ (fun z d => τ i d * P z i j (d + eZ j)) (fun z => supp_mul_finite (hτ i) _)
  have eB : ∀ i j, ∑ z, ∑ᶠ d, τ i d * P z i j d = ∑ q, ∑ᶠ d, τ i d * P (q - δ d) i j d := fun i j =>
    sum_finsum_reparam δ (fun z d => τ i d * P z i j d) (fun z => supp_mul_finite (hτ i) _)
  have eC : ∀ i j, ∑ z, ∑ᶠ d, σ j (d + eZ i) * P z i j d =
      ∑ q, ∑ᶠ d, σ j d * P (q + δ (eZ i)) i j (d - eZ i) := by
    intro i j
    have hz : ∀ z, ∑ᶠ d, σ j (d + eZ i) * P z i j d = ∑ᶠ d, σ j d * P z i j (d - eZ i) := fun z => by
      rw [← finsum_comp_equiv (Equiv.addRight (eZ i)) (f := fun d => σ j d * P z i j (d - eZ i))]; simp
    rw [Finset.sum_congr rfl (fun z _ => hz z)]
    exact (Fintype.sum_equiv (Equiv.addRight (δ (eZ i))) _ _ (fun q => rfl)).symm
  have eD : ∀ i j, ∑ z, ∑ᶠ d, σ j d * P z i j d = ∑ q, ∑ᶠ d, σ j d * P q i j d := fun i j => rfl
  rw [Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
    (fun j _ => split z i j)))]
  have hτsub : ∀ q i j, ∑ᶠ d, τ i d * (P (q - δ d) i j (d + eZ j) - P (q - δ d) i j d)
      = ∑ᶠ d, τ i d * P (q - δ d) i j (d + eZ j) - ∑ᶠ d, τ i d * P (q - δ d) i j d := by
    intro q i j
    simp only [mul_sub]
    exact finsum_sub_comp _ _ (supp_mul_finite (hτ i) _) (supp_mul_finite (hτ i) _)
  have hσsub : ∀ q i j, ∑ᶠ d, σ j d * (P (q + δ (eZ i)) i j (d - eZ i) - P q i j d)
      = ∑ᶠ d, σ j d * P (q + δ (eZ i)) i j (d - eZ i) - ∑ᶠ d, σ j d * P q i j d := by
    intro q i j
    simp only [mul_sub]
    exact finsum_sub_comp _ _ (supp_mul_finite (hσ j) _) (supp_mul_finite (hσ j) _)
  simp only [hτsub, hσsub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have s3 : ∀ (f : Λ → Fin 3 → Fin 3 → ℝ), ∑ z, ∑ i, ∑ j, f z i j = ∑ i, ∑ j, ∑ z, f z i j := by
    intro f
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have key1 : ∀ (X Y : Λ → Fin 3 → Fin 3 → ℝ), (∀ i j, ∑ z, X z i j = ∑ q, Y q i j) →
      ∑ z, ∑ i, ∑ j, X z i j = ∑ q, ∑ i, ∑ j, Y q i j := by
    intro X Y h
    rw [s3 X, s3 Y]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h i j))
  have key2 : ∀ (X Y : Λ → Fin 3 → Fin 3 → ℝ), (∀ i j, ∑ z, X z i j = ∑ q, Y q j i) →
      ∑ z, ∑ i, ∑ j, X z i j = ∑ q, ∑ j, ∑ i, Y q j i := by
    intro X Y h
    rw [s3 X, s3 Y]
    rw [Finset.sum_comm (f := fun j i => ∑ q, Y q j i)]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h i j))
  have a1 := key1 (fun z i j => ∑ᶠ d, τ i (d - eZ j) * P z i j d)
    (fun q i j => ∑ᶠ d, τ i d * P (q - δ d) i j (d + eZ j)) eA
  have a2 := key1 (fun z i j => ∑ᶠ d, τ i d * P z i j d)
    (fun q i j => ∑ᶠ d, τ i d * P (q - δ d) i j d) eB
  have a3 := key2 (fun z i j => ∑ᶠ d, σ j (d + eZ i) * P z i j d)
    (fun q j i => ∑ᶠ d, σ j d * P (q + δ (eZ i)) i j (d - eZ i)) eC
  have a4 := key2 (fun z i j => ∑ᶠ d, σ j d * P z i j d)
    (fun q j i => ∑ᶠ d, σ j d * P q i j d) eD
  rw [a1, a2, a3, a4]
  ring

end Cube7
end Lat3
end UVLean
