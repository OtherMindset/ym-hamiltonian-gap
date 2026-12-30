/- Reply 23, B2 (part 7): the identity B2. No `sorry`. -/
import LongTable.S8m6

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

open Cube7

open Classical in
/-- `h` off the edge links, `V` on the edge link of each coarse link -/
noncomputable def Omega (N : ℕ) (hh : Conf n' G) (V : Conf n G) : Conf n' G :=
  fun l => if isEdge N l then V (cl N l) else hh l

open Classical in
theorem Omega_mp (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) :
    MeasurePreserving (fun p : Conf n' G × Conf n G => Omega (n := n) N p.1 p.2)
      ((eta n' G).prod (eta n G)) (eta n' G) := by
  haveI : IsProbabilityMeasure (eta n' G) := by unfold eta; infer_instance
  haveI : IsProbabilityMeasure (eta n G) := by unfold eta; infer_instance
  let p' : Link n' → Prop := fun l => ¬ isEdge N l
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link n' => G) p'
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Link n' => haarP G) p'
  let ε : Link n ≃ {l : Link n' // ¬ p' l} :=
    { toFun := fun b => ⟨eLk N n' b, not_not.2 (eLk_edge N hN h hn b)⟩
      invFun := fun l => cl N l.1
      left_inv := fun b => cl_eLk N hN h hn b
      right_inv := fun l => Subtype.ext (eLk_cl N hN h hn l.1 (not_not.1 l.2)) }
  have hε := measurePreserving_piCongrLeft (α := fun _ : {l : Link n' // ¬ p' l} => G)
    (fun _ => haarP G) ε
  have hf : MeasurePreserving (fun hh : Conf n' G => (e hh).1) (eta n' G)
      (Measure.pi fun _ : Subtype p' => haarP G) :=
    (measurePreserving_fst (μ := Measure.pi fun _ : Subtype p' => haarP G)
      (ν := Measure.pi fun _ : {l : Link n' // ¬ p' l} => haarP G)).comp he
  have hε' : MeasurePreserving (fun V : Conf n G => fun l : {l : Link n' // ¬ p' l} => V (cl N l.1))
      (eta n G) (Measure.pi fun _ : {l : Link n' // ¬ p' l} => haarP G) := by
    have : (fun V : Conf n G => fun l : {l : Link n' // ¬ p' l} => V (cl N l.1)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : {l : Link n' // ¬ p' l} => G) ε) := by
      funext V l
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, ε]
    rw [this]; exact hε
  have hP := hf.prod hε'
  have hT : MeasurePreserving (e.symm ∘ Prod.map (fun hh : Conf n' G => (e hh).1)
      (fun V : Conf n G => fun l : {l : Link n' // ¬ p' l} => V (cl N l.1)))
      ((eta n' G).prod (eta n G)) (eta n' G) :=
    (he.symm e).comp hP
  have heq : (fun p : Conf n' G × Conf n G => Omega (n := n) N p.1 p.2) =
      e.symm ∘ Prod.map (fun hh : Conf n' G => (e hh).1)
        (fun V : Conf n G => fun l : {l : Link n' // ¬ p' l} => V (cl N l.1)) := by
    funext p l
    simp only [Function.comp_apply, Prod.map, Omega]
    by_cases hl : isEdge N l
    · have hp : ¬ p' l := not_not.2 hl
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hl, hp]
    · have hp : p' l := hl
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hl, hp]
  rw [heq]; exact hT

end Blk
end Lat3
end UVLean
