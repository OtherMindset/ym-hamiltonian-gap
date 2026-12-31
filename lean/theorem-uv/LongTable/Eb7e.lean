/- Job Eb7, part 5: `𝒯¹` does not depend on the plaquette or on the torus, and the constant `cvol` (7c).
No `sorry`. -/
import LongTable.Eb7d

open Finset Filter Topology UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 MeasureTheory UVLean.Cluster
  UVLean.Signed
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false

section
variable {I I0 P P0 : Type} [Fintype I] [Fintype I0] [Fintype P] [Fintype P0]
variable {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- restriction of a product measure along an injection of the indices -/
theorem mp_restrict (ι : I0 → I) (hι : Function.Injective ι) :
    MeasurePreserving (fun x : I → X => x ∘ ι) (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  classical
  have hm : Measurable (fun x : I → X => x ∘ ι) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (ι i)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  set s' : I → Set X := fun i => if h : ∃ j, ι j = i then s h.choose else Set.univ with hs'
  have e1 : ∀ j, s' (ι j) = s j := by
    intro j
    have h : ∃ j', ι j' = ι j := ⟨j, rfl⟩
    rw [hs']; simp only [dif_pos h]
    rw [hι h.choose_spec]
  have pre : (fun x : I → X => x ∘ ι) ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp]
    constructor
    · intro h i
      by_cases hi : ∃ j, ι j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [e1]; exact h j
      · rw [hs']; simp only [dif_neg hi]; trivial
    · intro h j
      have := h (ι j)
      rwa [e1] at this
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), pre, Measure.pi_pi]
  have : ∏ i, ν (s' i) = ∏ i ∈ univ.image ι, ν (s' i) := by
    refine (prod_subset (subset_univ _) fun i _ hi => ?_).symm
    have h : ¬ ∃ j, ι j = i := fun ⟨j, hj⟩ => hi (mem_image.2 ⟨j, mem_univ _, hj⟩)
    rw [hs']; simp only [dif_neg h, measure_univ]
  rw [this, prod_image fun a _ b _ h => hι h]
  exact prod_congr rfl fun j _ => by rw [e1]

open Classical in
/-- `T` does not change under a relabelling of plaquettes and links -/
theorem TE_relabel (ι : I0 → I) (hι : Function.Injective ι) (φ : P0 → P) (hφ : Function.Injective φ)
    (f : P → (I → X) → ℝ) (f0 : P0 → (I0 → X) → ℝ) (hm : ∀ q, Measurable (f0 q))
    (h : ∀ q x, f (φ q) x = f0 q (x ∘ ι)) (p : P0) (S : Finset P0) (s : ℝ) :
    TE (fun _ : I => ν) f (φ p) (S.image φ) s = TE (fun _ : I0 => ν) f0 p S s := by
  have hT := mp_restrict ν ι hι
  have key : ∀ g : (I0 → X) → ℝ, Measurable g →
      ∫ x, g (x ∘ ι) ∂(Measure.pi fun _ : I => ν) = ∫ y, g y ∂(Measure.pi fun _ : I0 => ν) := by
    intro g hg
    conv_rhs => rw [← hT.map_eq]
    exact (integral_map hT.measurable.aemeasurable hg.aestronglyMeasurable).symm
  have pr : ∀ (T : Finset P0) (x : I → X), ∏ q ∈ T.image φ, (1 + s * f q x)
      = ∏ q ∈ T, (1 + s * f0 q (x ∘ ι)) := by
    intro T x
    rw [prod_image fun a _ b _ e => hφ e]
    exact prod_congr rfl fun q _ => by rw [h]
  have er : (S.image φ).erase (φ p) = (S.erase p).image φ := (image_erase hφ S p).symm
  unfold TE ZE
  rw [er]
  have m1 : ∀ T : Finset P0, Measurable fun y : I0 → X => ∏ q ∈ T, (1 + s * f0 q y) := fun T =>
    Finset.measurable_prod _ fun q _ => ((hm q).const_mul s).const_add 1
  congr 1
  · rw [← key (fun y => f0 p y * ∏ q ∈ S.erase p, (1 + s * f0 q y)) ((hm p).mul (m1 _))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [h, pr]
  · rw [← key (fun y => ∏ q ∈ S, (1 + s * f0 q y)) (m1 S)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [pr]

end

/-! ## the model box -/

/-- the links of the model box of radius `k` -/
abbrev L0 (k : ℕ) := (Fin (2 * k + 2) × Fin (2 * k + 2)) × Fin 2
/-- its plaquettes -/
abbrev P0b (k : ℕ) := Fin (2 * k + 1) × Fin (2 * k + 1)

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G)

/-- `y = Log u` on a model link -/
noncomputable def y0 {k j : ℕ} (x : L0 k → (Fin j → G)) (i : ℕ) (l : L0 k) : Lg.𝔤 :=
  Lg.Log (uext (x l) i)

/-- the flat `f^U` on the model box -/
noncomputable def f0 (τ κ : ℝ) (j k : ℕ) : P0b k → (L0 k → (Fin j → G)) → ℝ := fun q x =>
  Real.exp (-(κ / τ * (1 / ((j + 1 : ℕ) : ℝ) * Sp (j + 1) fun i =>
    ‖y0 Lg x i ((q.1.castSucc, q.2.castSucc), 0) + y0 Lg x i ((q.1.succ, q.2.castSucc), 1)
      - y0 Lg x i ((q.1.castSucc, q.2.succ), 0) - y0 Lg x i ((q.1.castSucc, q.2.castSucc), 1)‖ ^ 2)))
    - 1

/-- the value of `𝒯¹`; no torus and no plaquette enter -/
noncomputable def T1abs (δ τ κ : ℝ) (j k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, TE (fun _ : L0 k => br1 D δ τ j) (f0 Lg τ κ j k)
    (⟨k, by omega⟩, ⟨k, by omega⟩) univ t

/-- **7c** `cvol`, per cell -/
noncomputable def cvolE (δ τ κ : ℝ) (j k : ℕ) : ℝ :=
  -2 * Real.log (D.p τ 1) - T1abs D Lg δ τ κ j k

variable {Lg}

theorem uext_link {j : ℕ} {A : Type} (u : Fin j → (A → G)) (i : ℕ) (e : A) :
    uext u i e = uext (fun m => u m e) i := by
  cases i with
  | zero => rfl
  | succ n =>
    simp only [uext]
    split <;> rfl

theorem meas_f0 (τ κ : ℝ) (j k : ℕ) (q : P0b k) : Measurable (f0 Lg τ κ j k q) := by
  have my : ∀ (i : ℕ) (l : L0 k), Measurable fun x : L0 k → (Fin j → G) => y0 Lg x i l := by
    intro i l
    unfold y0
    exact Lg.Log_meas.comp ((meas_uext i).comp (measurable_pi_apply l))
  unfold f0 Sp
  refine (Real.measurable_exp.comp (Measurable.neg ?_)).sub_const _
  refine Measurable.const_mul (Measurable.const_mul
    (Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _) _) _
  exact ((((my i _).add (my i _)).sub (my i _)).sub (my i _)).norm.pow_const 2

variable {D}

open Classical in
/-- **7b, last part**: `𝒯¹` is the model value, on every torus with `2k+1 < L` and at every `p` -/
theorem T1_eq_abs (hK : KernelFacts D) {L : ℕ} [NeZero L] (s : Step G L) (hτ : 0 < s.τ)
    (p : Sites L) (k : ℕ) (hk : 2 * k + 1 < L) :
    T1 D Lg s p k = T1abs D Lg s.δ s.τ (s.κ Lg) s.j k := by
  have hδ : 0 < s.δ := by unfold Step.δ; positivity
  have hτS : s.τ = (s.j + 1 : ℕ) * s.δ := by unfold Step.δ; field_simp
  have := br1_prob hK hδ s.j hτS
  set φ : P0b k → Sites L := fun q => vx p k q.1.val q.2.val with hφ
  set ι : L0 k → Link L := fun l => (vx p k l.1.1.val l.1.2.val, l.2) with hι
  have cast_inj : ∀ a b : ℕ, a < L → b < L → (a : ZMod L) = (b : ZMod L) → a = b := by
    intro a b ha hb h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  have vx_inj : ∀ a b c d : ℕ, a < L → b < L → c < L → d < L → vx p k a b = vx p k c d →
      a = c ∧ b = d := by
    intro a b c d ha hb hc hd h
    unfold vx at h
    have h1 := (Prod.ext_iff.1 h).1
    have h2 := (Prod.ext_iff.1 h).2
    exact ⟨cast_inj a c ha hc (add_left_cancel h1), cast_inj b d hb hd (add_left_cancel h2)⟩
  have φi : Function.Injective φ := by
    intro a b h
    have h1 := a.1.isLt; have h2 := a.2.isLt; have h3 := b.1.isLt; have h4 := b.2.isLt
    obtain ⟨e1, e2⟩ := vx_inj _ _ _ _ (by omega) (by omega) (by omega) (by omega) h
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  have ιi : Function.Injective ι := by
    intro a b h
    have h1 := a.1.1.isLt; have h2 := a.1.2.isLt; have h3 := b.1.1.isLt; have h4 := b.1.2.isLt
    have h5 := (Prod.ext_iff.1 h).1
    have h6 := (Prod.ext_iff.1 h).2
    obtain ⟨e1, e2⟩ := vx_inj _ _ _ _ (by omega) (by omega) (by omega) (by omega) h5
    exact Prod.ext (Prod.ext (Fin.ext e1) (Fin.ext e2)) h6
  have im : boxP p k = univ.image φ := by
    ext q
    rw [mem_boxP, mem_image]
    constructor
    · rintro ⟨m, n, hm, hn, rfl⟩
      refine ⟨(⟨m, by omega⟩, ⟨n, by omega⟩), mem_univ _, ?_⟩
      simp only [hφ, vx]; ext <;> simp <;> ring
    · rintro ⟨a, _, rfl⟩
      have h1 := a.1.isLt; have h2 := a.2.isLt
      refine ⟨a.1.val, a.2.val, by omega, by omega, ?_⟩
      simp only [hφ, vx]; ext <;> simp <;> ring
  have hp : p = φ (⟨k, by omega⟩, ⟨k, by omega⟩) := by
    simp only [hφ, vx]; ext <;> simp
  have feq : ∀ q x, Fu (flat s) Lg (φ q) x = f0 Lg s.τ (s.κ Lg) s.j k q (x ∘ ι) := by
    intro q x
    have yq : ∀ (i : ℕ) (l : L0 k), y0 Lg (x ∘ ι) i l = yF Lg (swapU x) i (ι l) := by
      intro i l
      show _ = Lg.Log (uext (swapU x) i (ι l))
      rw [uext_link]
      rfl
    have l1 : (φ q, (0 : Fin 2)) = ι ((q.1.castSucc, q.2.castSucc), 0) := by
      simp [hφ, hι]
    have l2 : (φ q + e0, (1 : Fin 2)) = ι ((q.1.succ, q.2.castSucc), 1) := by
      simp [hφ, hι, vx_e0]
    have l3 : (φ q + e1, (0 : Fin 2)) = ι ((q.1.castSucc, q.2.succ), 0) := by
      simp [hφ, hι, vx_e1]
    have l4 : (φ q, (1 : Fin 2)) = ι ((q.1.castSucc, q.2.castSucc), 1) := by
      simp [hφ, hι]
    have cur : ∀ i, curlU Lg (flat s).U (yF Lg (swapU x) i) (φ q)
        = y0 Lg (x ∘ ι) i ((q.1.castSucc, q.2.castSucc), 0)
          + y0 Lg (x ∘ ι) i ((q.1.succ, q.2.castSucc), 1)
          - y0 Lg (x ∘ ι) i ((q.1.castSucc, q.2.succ), 0)
          - y0 Lg (x ∘ ι) i ((q.1.castSucc, q.2.castSucc), 1) := by
      intro i
      rw [yq, yq, yq, yq, ← l1, ← l2, ← l3, ← l4]
      have one : ∀ v : Lg.𝔤, Lg.Ad 1 v = v := fun v => by rw [map_one]; rfl
      show Lg.Ad 1 _ + Lg.Ad (1 * 1) _ - Lg.Ad (1 * 1) _ - Lg.Ad (1 * 1 * 1⁻¹) _ = _
      simp only [mul_one, inv_one, one]
    have e : (Sp (s.j + 1) fun i => ‖curlU Lg (flat s).U (yF Lg (swapU x) i) (φ q)‖ ^ 2)
        = Sp (s.j + 1) fun i =>
          ‖y0 Lg (x ∘ ι) i ((q.1.castSucc, q.2.castSucc), 0)
            + y0 Lg (x ∘ ι) i ((q.1.succ, q.2.castSucc), 1)
            - y0 Lg (x ∘ ι) i ((q.1.castSucc, q.2.succ), 0)
            - y0 Lg (x ∘ ι) i ((q.1.castSucc, q.2.castSucc), 1)‖ ^ 2 :=
      congrArg _ (funext fun i => by rw [cur i])
    show Real.exp (-(s.κ Lg / s.τ * (1 / ((s.j + 1 : ℕ) : ℝ)
        * Sp (s.j + 1) fun i => ‖curlU Lg (flat s).U (yF Lg (swapU x) i) (φ q)‖ ^ 2))) - 1 = _
    rw [e]
    rfl
  unfold T1 loc T1abs
  refine intervalIntegral.integral_congr fun t _ => ?_
  beta_reduce
  rw [im]
  conv_lhs => rw [hp]
  convert TE_relabel (br1 D s.δ s.τ s.j) ι ιi φ φi (Fu (flat s) Lg) (f0 Lg s.τ (s.κ Lg) s.j k)
    (meas_f0 s.τ (s.κ Lg) s.j k) feq _ univ t

end
end UVLean.Eb
