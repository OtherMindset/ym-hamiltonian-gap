/- Job B (reply 13): the finest torus `(L, L, N_t)` as `(spatial slices) × (temporal links)`:
   a measure-preserving equivalence `Conf(L,L,N_t) ≃ (ZMod N_t → Link L → G) × (ZMod N_t → Sites L → G)`. -/
import LongTable.Lattice3
import LongTable.ZGeneric
import Mathlib.Probability.ProductMeasure

open MeasureTheory Set

namespace UVLean
namespace Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The torus `(L, L, N_t)`; direction 3 is time. -/
def n3 (L Nt : ℕ) : Lat3.Tor := ![L, L, Nt]

instance (L Nt : ℕ) [NeZero L] [NeZero Nt] (i : Fin 3) : NeZero (n3 L Nt i) := by
  fin_cases i <;> simp [n3] <;> infer_instance

/-- The site `(x, y, t)`. -/
def mk3 (L Nt : ℕ) (x y : ZMod L) (t : ZMod Nt) : Lat3.Site (n3 L Nt) := fun i =>
  match i with
  | 0 => x
  | 1 => y
  | 2 => t

theorem site_eq (L Nt : ℕ) (z : Lat3.Site (n3 L Nt)) :
    z = mk3 L Nt (z 0) (z 1) (z 2) := by
  funext i; fin_cases i <;> rfl

/-- Links of the torus: spatial links at each time, or temporal links at each time. -/
def linkEquiv (L Nt : ℕ) : Lat3.Link (n3 L Nt) ≃ (ZMod Nt × UVLean.Link L) ⊕ (ZMod Nt × Sites L) where
  toFun l :=
    if h : l.2 = 2 then Sum.inr (l.1 2, (l.1 0, l.1 1))
    else Sum.inl (l.1 2, ((l.1 0, l.1 1), Fin.castPred l.2 h))
  invFun s :=
    match s with
    | Sum.inl (t, ((x, y), μ)) => (mk3 L Nt x y t, μ.castSucc)
    | Sum.inr (t, (x, y)) => (mk3 L Nt x y t, 2)
  left_inv l := by
    obtain ⟨z, μ⟩ := l
    by_cases h : μ = 2
    · subst h; simp only [dif_pos]; exact Prod.ext (site_eq L Nt z).symm rfl
    · simp only [h, dite_false]
      refine Prod.ext (site_eq L Nt z).symm ?_
      simp
  right_inv s := by
    rcases s with ⟨t, ⟨x, y⟩, μ⟩ | ⟨t, x, y⟩
    · have : (μ.castSucc : Fin 3) ≠ 2 := by
        intro h; have := congrArg Fin.val h; fin_cases μ <;> simp at this
      simp [this, mk3]
    · simp [mk3]


section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- `curry` is measure preserving for product Haar measures. -/
theorem mp_curry (ι κ : Type) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ G)
      (Measure.pi fun _ : ι × κ => haarP G) (Measure.pi fun _ : ι => Measure.pi fun _ : κ => haarP G) := by
  refine ⟨(MeasurableEquiv.curry ι κ G).measurable, ?_⟩
  have h := Measure.infinitePi_map_curry (X := G) (fun (_ : ι) (_ : κ) => haarP G)
  have e1 : Measure.infinitePi (fun _ : ι × κ => haarP G) = Measure.pi (fun _ : ι × κ => haarP G) :=
    Measure.infinitePi_eq_pi _
  have e2 : (fun _ : ι => Measure.infinitePi (fun _ : κ => haarP G)) =
      fun _ : ι => Measure.pi (fun _ : κ => haarP G) := funext fun _ => Measure.infinitePi_eq_pi _
  rw [e1] at h
  simp only [e2] at h
  rw [Measure.infinitePi_eq_pi] at h
  exact h

/-- The measurable equivalence `Conf(L,L,N_t) ≃ (slices) × (temporal links)`. -/
noncomputable def Psi (L Nt : ℕ) :
    (Lat3.Link (n3 L Nt) → G) ≃ᵐ (ZMod Nt → UVLean.Link L → G) × (ZMod Nt → Sites L → G) :=
  ((MeasurableEquiv.piCongrLeft (fun _ => G) (linkEquiv L Nt).symm).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => G))).trans
    ((MeasurableEquiv.curry (ZMod Nt) (UVLean.Link L) G).prodCongr (MeasurableEquiv.curry (ZMod Nt) (Sites L) G))


theorem mp_Psi (L Nt : ℕ) [NeZero L] [NeZero Nt] :
    MeasurePreserving (Psi (G := G) L Nt) (Lat3.eta (n3 L Nt) G)
      ((Measure.pi fun _ : ZMod Nt => μL L G).prod (Measure.pi fun _ : ZMod Nt => νL L G)) := by
  unfold Psi
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => G) (linkEquiv L Nt).symm).symm
      (Measure.pi fun _ : Lat3.Link (n3 L Nt) => haarP G)
      (Measure.pi fun _ : (ZMod Nt × UVLean.Link L) ⊕ (ZMod Nt × Sites L) => haarP G) :=
    (measurePreserving_piCongrLeft (α := fun _ => G) (fun _ => haarP G) (linkEquiv L Nt).symm).symm
  have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : (ZMod Nt × UVLean.Link L) ⊕ (ZMod Nt × Sites L) => G)
    (fun _ => haarP G)
  have h3 := (mp_curry (G := G) (ZMod Nt) (UVLean.Link L)).prod (mp_curry (G := G) (ZMod Nt) (Sites L))
  exact h3.comp (h2.comp h1)

/-- The spatial slice at time `t`. -/
def spat {L Nt : ℕ} (U : Lat3.Conf (n3 L Nt) G) (t : ZMod Nt) : UVLean.Link L → G :=
  fun e => U (mk3 L Nt e.1.1 e.1.2 t, e.2.castSucc)

/-- The temporal links from `t` to `t+1`: the gauge transformation `h_t`. -/
def temp {L Nt : ℕ} (U : Lat3.Conf (n3 L Nt) G) (t : ZMod Nt) : Sites L → G :=
  fun x => U (mk3 L Nt x.1 x.2 t, 2)

theorem Psi_apply (L Nt : ℕ) (U : Lat3.Conf (n3 L Nt) G) :
    Psi L Nt U = (fun t => spat U t, fun t => temp U t) := by
  ext1
  · funext t e; rfl
  · funext t x; rfl

end
end Chain
end UVLean
