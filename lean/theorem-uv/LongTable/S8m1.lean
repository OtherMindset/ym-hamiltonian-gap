/- Reply 23, B2 (part 1): skew translations preserve the product Haar measure. No `sorry`. -/
import Mathlib
import LongTable.Lattice3
import LongTable.HaarTwoSided

open MeasureTheory

namespace UVLean
namespace Simul

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- Update the coordinates in `s` by `U_l ↦ a_l(U) U_l b_l(U)`. -/
def upd (s : Finset ι) (a b : ι → (ι → G) → G) (U : ι → G) : ι → G :=
  fun l => if l ∈ s then a l U * U l * b l U else U l

/-- **Skew translations.** If `a_l, b_l` (`l ∈ s`) are measurable and depend only on the coordinates
outside `s`, then `upd s a b` preserves the product Haar measure. -/
theorem upd_mp (s : Finset ι) (a b : ι → (ι → G) → G) (ha : ∀ l, Measurable (a l))
    (hb : ∀ l, Measurable (b l))
    (hda : ∀ l ∈ s, ∀ U U' : ι → G, (∀ k, k ∉ s → U k = U' k) → a l U = a l U')
    (hdb : ∀ l ∈ s, ∀ U U' : ι → G, (∀ k, k ∉ s → U k = U' k) → b l U = b l U') :
    MeasurePreserving (upd s a b) (Measure.pi fun _ : ι => haarP G) (Measure.pi fun _ : ι => haarP G) := by
  classical
  let p : ι → Prop := fun l => l ∉ s
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => G) p
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => haarP G) p
  -- extension of a configuration outside `s` by `1`
  let ext : (Subtype p → G) → (ι → G) := fun y i => if h : p i then y ⟨i, h⟩ else 1
  have mext : Measurable ext := by
    refine measurable_pi_iff.2 (fun i => ?_)
    by_cases h : p i
    · simp only [ext, h, dite_true]; exact measurable_pi_apply _
    · simp only [ext, h, dite_false]; exact measurable_const
  let g : (Subtype p → G) → ({i // ¬ p i} → G) → ({i // ¬ p i} → G) :=
    fun y x i => a i.1 (ext y) * x i * b i.1 (ext y)
  have mg : Measurable (Function.uncurry g) := by
    refine measurable_pi_iff.2 (fun i => ?_)
    have h1 : Measurable (fun q : (Subtype p → G) × ({i // ¬ p i} → G) => a i.1 (ext q.1)) :=
      (ha _).comp (mext.comp measurable_fst)
    have h2 : Measurable (fun q : (Subtype p → G) × ({i // ¬ p i} → G) => b i.1 (ext q.1)) :=
      (hb _).comp (mext.comp measurable_fst)
    have h3 : Measurable (fun q : (Subtype p → G) × ({i // ¬ p i} → G) => q.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (h1.mul h3).mul h2
  have hg : ∀ y, Measure.map (g y) (Measure.pi fun i : {i // ¬ p i} => haarP G) =
      Measure.pi fun i : {i // ¬ p i} => haarP G := by
    intro y
    have := (measurePreserving_pi (fun i : {i // ¬ p i} => haarP G) (fun i : {i // ¬ p i} => haarP G)
      (f := fun i x => a i.1 (ext y) * x * b i.1 (ext y))
      (fun i => (measurePreserving_mul_right (haarP G) (b i.1 (ext y))).comp
        (measurePreserving_mul_left (haarP G) (a i.1 (ext y))))).map_eq
    exact this
  have hsk := MeasurePreserving.skew_product (μa := Measure.pi fun i : Subtype p => haarP G)
    (μc := Measure.pi fun i : {i // ¬ p i} => haarP G)
    (μd := Measure.pi fun i : {i // ¬ p i} => haarP G)
    (f := id) (MeasurePreserving.id _) mg (Filter.Eventually.of_forall hg)
  have hmp : MeasurePreserving (fun q : (Subtype p → G) × ({i // ¬ p i} → G) => (q.1, g q.1 q.2))
      ((Measure.pi fun i : Subtype p => haarP G).prod (Measure.pi fun i : {i // ¬ p i} => haarP G))
      ((Measure.pi fun i : Subtype p => haarP G).prod (Measure.pi fun i : {i // ¬ p i} => haarP G)) := hsk
  have hT : MeasurePreserving (e.symm ∘ (fun q => (q.1, g q.1 q.2)) ∘ e)
      (Measure.pi fun _ : ι => haarP G) (Measure.pi fun _ : ι => haarP G) := by
    refine MeasurePreserving.comp ?_ (MeasurePreserving.comp hmp he)
    exact (he.symm e)
  have heq : upd s a b = e.symm ∘ (fun q => (q.1, g q.1 q.2)) ∘ e := by
    funext U i
    simp only [Function.comp_apply, upd]
    by_cases hi : i ∈ s
    · have hnp : ¬ p i := by simp [p, hi]
      simp only [hi, if_true]
      have hext : ∀ k, k ∉ s → ext (fun j : Subtype p => U j.1) k = U k := by
        intro k hk
        simp [ext, p, hk]
      have e1 := hda i hi (ext (fun j : Subtype p => U j.1)) U hext
      have e2 := hdb i hi (ext (fun j : Subtype p => U j.1)) U hext
      show _ = (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => G) p).symm _ i
      simp [MeasurableEquiv.piEquivPiSubtypeProd, hnp, g, p]
      rw [← e1, ← e2]; rfl
    · have hp : p i := hi
      simp only [hi, ite_false]
      show _ = (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => G) p).symm _ i
      simp [MeasurableEquiv.piEquivPiSubtypeProd, hp]
      rfl
  rw [heq]
  exact hT

end Simul
end UVLean
