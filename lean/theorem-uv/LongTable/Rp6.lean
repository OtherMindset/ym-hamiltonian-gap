/- Session C, job C3a: reflection positivity for a product of Haar measures, abstract form.
   The variables are indexed by `V`; the reflection permutes them by `σ` and inverts some of them.
   `Z` are the variables in the planes, `Q` one side, the rest is the other side. No `sorry`. -/
import LongTable.Chain1
import LongTable.HaarTwoSided

open MeasureTheory

namespace UVLean.Rp

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The data of a reflection of the variables. -/
structure Refl (V : Type) where
  σ : V → V
  invol : Function.Involutive σ
  flip : V → Bool
  flip_σ : ∀ v, flip (σ v) = flip v

/-- Invert if `b`. -/
def invIf (b : Bool) (g : G) : G := if b then g⁻¹ else g

/-- `(Θ X) v = X (σ v)`, inverted for the flipped variables. -/
def Refl.Θ (r : Refl V) (X : V → G) : V → G := fun v => invIf (r.flip v) (X (r.σ v))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [T2Space G] [SecondCountableTopology G] in
theorem invIf_invIf (b : Bool) (g : G) : invIf b (invIf b g) = g := by
  cases b <;> simp [invIf]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [T2Space G] [SecondCountableTopology G] [Fintype V] [DecidableEq V] in
theorem Refl.Θ_Θ (r : Refl V) (X : V → G) : r.Θ (r.Θ X) = X := by
  funext v
  simp only [Refl.Θ]
  rw [r.flip_σ, r.invol v, invIf_invIf]

theorem mp_invIf (b : Bool) : MeasurePreserving (invIf (G := G) b) (haarP G) (haarP G) := by
  cases b
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_inv (haarP G)

theorem mp_invPi {ι : Type} [Fintype ι] (b : ι → Bool) :
    MeasurePreserving (fun Y : ι → G => fun i => invIf (b i) (Y i))
      (Measure.pi fun _ => haarP G) (Measure.pi fun _ => haarP G) :=
  measurePreserving_pi _ _ fun i => mp_invIf (b i)

theorem mp_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    MeasurePreserving (fun X : κ → G => fun i => X (e i))
      (Measure.pi fun _ => haarP G) (Measure.pi fun _ => haarP G) :=
  (measurePreserving_piCongrLeft (α := fun _ : κ => G) (fun _ => haarP G) e).symm

theorem Refl.mp (r : Refl V) :
    MeasurePreserving (r.Θ (G := G)) (Measure.pi fun _ => haarP G) (Measure.pi fun _ => haarP G) :=
  (mp_invPi r.flip).comp (mp_reindex (r.invol.toPerm _))

/-- A splitting of the variables compatible with `r`. -/
structure Split (r : Refl V) where
  Z : V → Prop
  Q : V → Prop
  [dZ : DecidablePred Z]
  [dQ : DecidablePred Q]
  fixed : ∀ v, Z v → r.σ v = v ∧ r.flip v = false
  disj : ∀ v, Z v → ¬ Q v
  swap : ∀ v, Q v → ¬ Z (r.σ v) ∧ ¬ Q (r.σ v)
  cover : ∀ v, ¬ Z v → ¬ Q v → Q (r.σ v)

attribute [instance] Split.dZ Split.dQ

variable {r : Refl V} (s : Split r)

/-- The function depends only on the variables of the closed side `Z ∨ Q`. -/
def OnSide (F : (V → G) → ℝ) : Prop := ∀ X Y : V → G, (∀ v, s.Z v ∨ s.Q v → X v = Y v) → F X = F Y

/-- The function depends only on the variables in the planes. -/
def OnPlane (F : (V → G) → ℝ) : Prop := ∀ X Y : V → G, (∀ v, s.Z v → X v = Y v) → F X = F Y

def extS (z : {v // s.Z v} → G) (x : {v // s.Q v} → G) : V → G := fun v =>
  if h : s.Z v then z ⟨v, h⟩ else if h' : s.Q v then x ⟨v, h'⟩ else 1

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [BorelSpace G] [T2Space G] [SecondCountableTopology G] [Fintype V] [DecidableEq V] in
theorem meas_extS :
    Measurable (fun p : ({v // s.Z v} → G) × ({v // s.Q v} → G) => extS s p.1 p.2) := by
  refine measurable_pi_iff.2 fun v => ?_
  unfold extS
  by_cases h : s.Z v
  · simp only [dif_pos h]; exact (measurable_pi_apply _).comp measurable_fst
  · by_cases h' : s.Q v
    · simp only [dif_neg h, dif_pos h']; exact (measurable_pi_apply _).comp measurable_snd
    · simp only [dif_neg h, dif_neg h']; exact measurable_const

noncomputable def splitEquiv : {v // s.Z v} ⊕ ({v // s.Q v} ⊕ {v // s.Q v}) ≃ V :=
  Equiv.ofBijective (Sum.elim Subtype.val (Sum.elim Subtype.val fun v => r.σ v.1)) (by
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩) h <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h
      · subst h; rfl
      · exact absurd (h ▸ hb) (s.disj a ha)
      · exact absurd (h ▸ ha) (s.swap b hb).1
      · exact absurd (h ▸ ha) (s.disj b hb)
      · subst h; rfl
      · exact absurd (h ▸ ha) (s.swap b hb).2
      · exact absurd (h.symm ▸ hb) (s.swap a ha).1
      · exact absurd (h.symm ▸ hb) (s.swap a ha).2
      · have := r.invol.injective h; subst this; rfl
    · intro v
      by_cases hZ : s.Z v
      · exact ⟨Sum.inl ⟨v, hZ⟩, rfl⟩
      by_cases hQ : s.Q v
      · exact ⟨Sum.inr (Sum.inl ⟨v, hQ⟩), rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨r.σ v, s.cover v hZ hQ⟩), r.invol v⟩)

/-- `X ↦ (X in the planes, X on the side, Θ X on the side)`. -/
def Φ (X : V → G) : ({v // s.Z v} → G) × ({v // s.Q v} → G) × ({v // s.Q v} → G) :=
  (fun v => X v.1, fun v => X v.1, fun v => r.Θ X v.1)

theorem mp_Φ : MeasurePreserving (Φ (G := G) s) (Measure.pi fun _ => haarP G)
    ((Measure.pi fun _ => haarP G).prod
      ((Measure.pi fun _ => haarP G).prod (Measure.pi fun _ => haarP G))) := by
  have h1 := mp_reindex (G := G) (splitEquiv s)
  have h2 := measurePreserving_sumPiEquivProdPi
    (X := fun _ : {v // s.Z v} ⊕ ({v // s.Q v} ⊕ {v // s.Q v}) => G) (fun _ => haarP G)
  have h3 := measurePreserving_sumPiEquivProdPi
    (X := fun _ : {v // s.Q v} ⊕ {v // s.Q v} => G) (fun _ => haarP G)
  have h4 := (MeasurePreserving.id (Measure.pi fun _ : {v // s.Q v} => haarP G)).prod
    (mp_invPi (G := G) fun v : {v // s.Q v} => r.flip v.1)
  have h5 := (MeasurePreserving.id (Measure.pi fun _ : {v // s.Z v} => haarP G)).prod (h4.comp h3)
  exact h5.comp (h2.comp h1)

/-- **Reflection positivity** (job C3a). `B` lives in the planes and is nonnegative, `A` and `F` live
on the closed side; the density is `B · A · (A ∘ Θ)`. -/
theorem rp_prod (A B F : (V → G) → ℝ) (hA : Measurable A) (hB : Measurable B) (hF : Measurable F)
    (hBp : OnPlane s B) (hB0 : ∀ X, 0 ≤ B X) (hAs : OnSide s A) (hFs : OnSide s F)
    {cA cB cF : ℝ} (bA : ∀ X, |A X| ≤ cA) (bB : ∀ X, |B X| ≤ cB) (bF : ∀ X, |F X| ≤ cF) :
    0 ≤ ∫ X, F X * F (r.Θ X) * (B X * A X * A (r.Θ X)) ∂(Measure.pi fun _ => haarP G) := by
  set μz := Measure.pi fun _ : {v // s.Z v} => haarP G with hμz
  set μq := Measure.pi fun _ : {v // s.Q v} => haarP G with hμq
  set g : ({v // s.Z v} → G) → ({v // s.Q v} → G) → ℝ := fun z x =>
    F (extS s z x) * A (extS s z x) with hg
  set b : ({v // s.Z v} → G) → ℝ := fun z => B (extS s z 1) with hb
  set H : ({v // s.Z v} → G) × ({v // s.Q v} → G) × ({v // s.Q v} → G) → ℝ := fun p =>
    b p.1 * (g p.1 p.2.1 * g p.1 p.2.2) with hH
  have key : ∀ X : V → G, F X * F (r.Θ X) * (B X * A X * A (r.Θ X)) = H (Φ s X) := by
    intro X
    have e1 : ∀ v, s.Z v ∨ s.Q v → X v = extS s (Φ s X).1 (Φ s X).2.1 v := by
      intro v hv
      unfold extS Φ
      by_cases h : s.Z v
      · simp only [dif_pos h]
      · simp only [dif_neg h, dif_pos (hv.resolve_left h)]
    have e2 : ∀ v, s.Z v ∨ s.Q v → r.Θ X v = extS s (Φ s X).1 (Φ s X).2.2 v := by
      intro v hv
      unfold extS Φ
      by_cases h : s.Z v
      · simp only [dif_pos h]
        unfold Refl.Θ
        rw [(s.fixed v h).1, (s.fixed v h).2]; rfl
      · simp only [dif_neg h, dif_pos (hv.resolve_left h)]
    have e3 : B X = b (Φ s X).1 := by
      refine hBp _ _ fun v hv => ?_
      unfold extS Φ; simp only [dif_pos hv]
    rw [hFs _ _ e1, hFs _ _ e2, hAs _ _ e1, hAs _ _ e2, e3]
    simp only [hH, hg]; ring
  have mext := meas_extS (G := G) s
  have mg : Measurable (fun p : ({v // s.Z v} → G) × ({v // s.Q v} → G) => g p.1 p.2) :=
    (hF.comp mext).mul (hA.comp mext)
  have mb : Measurable b := hB.comp (mext.comp (measurable_id.prodMk measurable_const))
  have mH : Measurable H := by
    refine (mb.comp measurable_fst).mul (Measurable.mul ?_ ?_)
    · exact mg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · exact mg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hcF : 0 ≤ cF := (abs_nonneg _).trans (bF 1)
  have hcA : 0 ≤ cA := (abs_nonneg _).trans (bA 1)
  have hcB : 0 ≤ cB := (abs_nonneg _).trans (bB 1)
  have bg : ∀ z x, |g z x| ≤ cF * cA := fun z x => by
    simp only [hg, abs_mul]; exact mul_le_mul (bF _) (bA _) (abs_nonneg _) hcF
  have bH : ∀ p, ‖H p‖ ≤ cB * ((cF * cA) * (cF * cA)) := fun p => by
    simp only [hH, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (bB _) (mul_le_mul (bg _ _) (bg _ _) (abs_nonneg _) (mul_nonneg hcF hcA))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hcB
  have iH : Integrable H (μz.prod (μq.prod μq)) :=
    Integrable.of_bound mH.aestronglyMeasurable _ (Filter.Eventually.of_forall bH)
  have hm := mp_Φ (G := G) s
  rw [integral_congr_ae (Filter.Eventually.of_forall key),
    ← integral_map hm.measurable.aemeasurable mH.aestronglyMeasurable, hm.map_eq,
    integral_prod H iH]
  refine integral_nonneg fun z => ?_
  have : ∫ y, H (z, y) ∂(μq.prod μq) = b z * ((∫ x, g z x ∂μq) * ∫ x, g z x ∂μq) := by
    simp only [hH]
    rw [integral_const_mul, integral_prod_mul (g z) (g z)]
  show 0 ≤ ∫ y, H (z, y) ∂(μq.prod μq)
  rw [this]
  exact mul_nonneg (hB0 _) (mul_self_nonneg _)

end UVLean.Rp
