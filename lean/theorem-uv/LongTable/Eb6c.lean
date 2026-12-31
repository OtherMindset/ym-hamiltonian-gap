/- Job Eb6 (part 3): Finner's inequality (6a), independence, and the statements 6b to 6g for
   signed functions of independent link variables.  No `sorry`. -/
import LongTable.Eb6b

open Finset Relation Classical MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UVLean
namespace Signed
open Cluster
set_option linter.unusedSectionVars false

section
variable {P : Type*} [Fintype P] {I : Type*} [Fintype I] {α : I → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (ℓ : P → Finset I)

/-- two plaquettes are adjacent if they are different and share a link -/
def padj (p q : P) : Prop := p ≠ q ∧ ¬ Disjoint (ℓ p) (ℓ q)

theorem padj_symm (a b : P) (h : padj ℓ a b) : padj ℓ b a :=
  ⟨h.1.symm, fun x => h.2 x.symm⟩

theorem padj_irrefl (a b : P) (h : padj ℓ a b) : a ≠ b := h.1

/-- the geometry: each link is in at most two plaquettes, each plaquette has at most 4 neighbours -/
structure Geom : Prop where
  links : ∀ i : I, (univ.filter (fun p => i ∈ ℓ p)).card ≤ 2
  nbrs : ∀ p : P, (Nb (padj ℓ) p).card ≤ 4

/-- a family of link functions, small in `L²` -/
structure LinkFam (f : P → (∀ i, α i) → ℝ) (u : ℝ) : Prop where
  nonneg : 0 ≤ u
  meas : ∀ p, Measurable (f p)
  dep : ∀ p, DependsOn (f p) (ℓ p)
  sq : ∀ p, Integrable (fun x => f p x ^ 2) (Measure.pi μ)
  norm : ∀ p, ∫ x, f p x ^ 2 ∂(Measure.pi μ) ≤ u ^ 2

/-! ### 6a: Finner's inequality -/

theorem lintegral_le_sqrt {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (a b : β → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ y, a y * b y ∂ν ≤ (∫⁻ y, a y ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ y, b y ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (p := 2) (q := 2) Real.HolderConjugate.two_two
    ha.aemeasurable hb.aemeasurable
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using this

theorem sqrt_sq (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

theorem sq_sqrt (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

/-- **6a** in `ℝ≥0∞` -/
theorem finner (h2 : ∀ i : I, (univ.filter (fun p => i ∈ ℓ p)).card ≤ 2)
    (F : P → (∀ i, α i) → ℝ≥0∞) (hm : ∀ p, Measurable (F p)) (hd : ∀ p, DependsOn (F p) (ℓ p))
    (X : Finset P) :
    ∫⁻ x, ∏ p ∈ X, F p x ∂(Measure.pi μ)
      ≤ ∏ p ∈ X, (∫⁻ x, F p x ^ 2 ∂(Measure.pi μ)) ^ (1 / 2 : ℝ) := by
  have hne : ∀ i, Nonempty (α i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
  have hm2 : ∀ p, Measurable (fun x => F p x ^ 2) := fun p => (hm p).pow_const 2
  have hprod : Measurable (fun x => ∏ p ∈ X, F p x) := Finset.measurable_prod X (fun p _ => hm p)
  set G : Finset I → P → (∀ i, α i) → ℝ≥0∞ := fun s p x =>
    (lmarginal μ s (fun z => F p z ^ 2) x) ^ (1 / 2 : ℝ) with hG
  have hGm : ∀ s p, Measurable (G s p) := fun s p =>
    ((hm2 p).lmarginal μ).pow_const _
  have key : ∀ (s : Finset I) (x : ∀ i, α i),
      lmarginal μ s (fun z => ∏ p ∈ X, F p z) x ≤ ∏ p ∈ X, G s p x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x
      simp only [hG, lmarginal_empty, sqrt_sq, le_refl]
    | @insert i s hi ih =>
      intro x
      rw [lmarginal_insert _ hprod hi]
      refine le_trans (lintegral_mono (fun y => ih (Function.update x i y))) ?_
      have hins : ∀ p, lmarginal μ (insert i s) (fun z => F p z ^ 2) x
          = ∫⁻ y, (G s p (Function.update x i y)) ^ 2 ∂(μ i) := by
        intro p
        rw [lmarginal_insert _ (hm2 p) hi]
        exact lintegral_congr (fun y => by simp only [hG, sq_sqrt])
      have hout : ∀ p, i ∉ ℓ p → ∀ y, G s p (Function.update x i y) = G s p x := by
        intro p hp y
        simp only [hG, lmarginal]
        congr 1
        refine lintegral_congr (fun z => ?_)
        have : F p (Function.updateFinset (Function.update x i y) s z)
            = F p (Function.updateFinset x s z) := by
          refine hd p (fun j hj => ?_)
          have hji : j ≠ i := fun h => hp (h ▸ hj)
          simp only [Function.updateFinset, Function.update_of_ne hji]
        rw [this]
      have hout' : ∀ p, i ∉ ℓ p → G (insert i s) p x = G s p x := by
        intro p hp
        have e : lmarginal μ (insert i s) (fun z => F p z ^ 2) x = (G s p x) ^ 2 := by
          rw [hins p]
          simp only [hout p hp, lintegral_const, measure_univ, mul_one]
        show (lmarginal μ (insert i s) (fun z => F p z ^ 2) x) ^ (1 / 2 : ℝ) = G s p x
        rw [e, sqrt_sq]
      set X1 := X.filter (fun p => i ∈ ℓ p) with hX1
      set X0 := X.filter (fun p => i ∉ ℓ p) with hX0
      have split : ∀ g : P → ℝ≥0∞, ∏ p ∈ X, g p = (∏ p ∈ X1, g p) * ∏ p ∈ X0, g p :=
        fun g => (prod_filter_mul_prod_filter_not X _ g).symm
      have h0 : ∀ y, ∏ p ∈ X0, G s p (Function.update x i y) = ∏ p ∈ X0, G s p x :=
        fun y => prod_congr rfl (fun p hp => hout p (mem_filter.1 hp).2 y)
      have h0' : ∏ p ∈ X0, G (insert i s) p x = ∏ p ∈ X0, G s p x :=
        prod_congr rfl (fun p hp => hout' p (mem_filter.1 hp).2)
      rw [split (fun p => G (insert i s) p x), h0']
      simp only [split (fun p => G s p (Function.update x i _)), h0]
      have hmu : ∀ p, Measurable (fun y => G s p (Function.update x i y)) :=
        fun p => (hGm s p).comp (measurable_update x)
      rw [lintegral_mul_const _ (show Measurable (fun y => ∏ p ∈ X1, G s p (Function.update x i y))
        from Finset.measurable_prod X1 (fun p _ => hmu p))]
      refine mul_le_mul_left ?_ _
      have hGi : ∀ p, G (insert i s) p x
          = (∫⁻ y, (G s p (Function.update x i y)) ^ 2 ∂(μ i)) ^ (1 / 2 : ℝ) := by
        intro p
        show (lmarginal μ (insert i s) (fun z => F p z ^ 2) x) ^ (1 / 2 : ℝ) = _
        rw [hins p]
      simp only [hGi]
      have hc : X1.card ≤ 2 :=
        le_trans (card_le_card (fun p hp => by
          simp only [hX1, mem_filter] at hp ⊢; exact ⟨mem_univ _, hp.2⟩)) (h2 i)
      rcases Nat.le_succ_iff.1 hc with h | h
      · rcases Nat.le_succ_iff.1 h with h' | h'
        · have : X1 = ∅ := card_eq_zero.1 (Nat.le_zero.1 h')
          simp [this]
        · obtain ⟨a, ha⟩ := card_eq_one.1 h'
          simp only [ha, prod_singleton]
          have := lintegral_le_sqrt (μ i) (fun y => G s a (Function.update x i y)) (fun _ => 1)
            (hmu a) measurable_const
          simpa using this
      · obtain ⟨a, b, hab, he⟩ := card_eq_two.1 h
        simp only [he, prod_pair hab]
        exact lintegral_le_sqrt (μ i) _ _ (hmu a) (hmu b)
  obtain ⟨x0⟩ : Nonempty (∀ i, α i) := inferInstance
  have := key univ x0
  simp only [hG, lmarginal_univ] at this
  exact this

/-- **6a** for real functions: integrability and the bound -/
theorem finner_real (h2 : ∀ i : I, (univ.filter (fun p => i ∈ ℓ p)).card ≤ 2)
    (g : P → (∀ i, α i) → ℝ) (hm : ∀ p, Measurable (g p)) (hd : ∀ p, DependsOn (g p) (ℓ p))
    (c : P → ℝ) (hc : ∀ p, 0 ≤ c p) (X : Finset P)
    (hi : ∀ p ∈ X, Integrable (fun x => g p x ^ 2) (Measure.pi μ))
    (hn : ∀ p ∈ X, ∫ x, g p x ^ 2 ∂(Measure.pi μ) ≤ c p ^ 2) :
    Integrable (fun x => ∏ p ∈ X, g p x) (Measure.pi μ) ∧
      |∫ x, ∏ p ∈ X, g p x ∂(Measure.pi μ)| ≤ ∏ p ∈ X, c p := by
  have hb : ∫⁻ x, ‖∏ p ∈ X, g p x‖ₑ ∂(Measure.pi μ) ≤ ENNReal.ofReal (∏ p ∈ X, c p) := by
    have e : ∀ x, ‖∏ p ∈ X, g p x‖ₑ = ∏ p ∈ X, ‖g p x‖ₑ := by
      intro x
      simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.coe_finsetProd]
    rw [lintegral_congr e, ENNReal.ofReal_prod_of_nonneg (fun p _ => hc p)]
    refine le_trans (finner μ ℓ h2 (fun p x => ‖g p x‖ₑ) (fun p => (hm p).enorm)
      (fun p x y h => by dsimp only; rw [hd p h]) X) (prod_le_prod' (fun p hp => ?_))
    have e2 : ∫⁻ x, ‖g p x‖ₑ ^ 2 ∂(Measure.pi μ)
        = ENNReal.ofReal (∫ x, g p x ^ 2 ∂(Measure.pi μ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hi p hp) (ae_of_all _ (fun x => sq_nonneg _))]
      refine lintegral_congr (fun x => ?_)
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    calc (∫⁻ x, ‖g p x‖ₑ ^ 2 ∂(Measure.pi μ)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (c p) ^ 2) ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [e2, ← ENNReal.ofReal_pow (hc p)]
          exact ENNReal.ofReal_le_ofReal (hn p hp)
      _ = ENNReal.ofReal (c p) := sqrt_sq _
  have hmeas : Measurable (fun x => ∏ p ∈ X, g p x) := Finset.measurable_prod X (fun p _ => hm p)
  have hint : Integrable (fun x => ∏ p ∈ X, g p x) (Measure.pi μ) :=
    ⟨hmeas.aestronglyMeasurable, lt_of_le_of_lt hb ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have h0 : 0 ≤ ∏ p ∈ X, c p := prod_nonneg (fun p _ => hc p)
  rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff h0, ofReal_norm_eq_enorm]
  exact le_trans (enorm_integral_le_lintegral_enorm _) hb

/-! ### independence -/

theorem integral_mul_indep (g h : (∀ i, α i) → ℝ) (S T : Finset I) (hST : Disjoint S T)
    (hg : Measurable g) (hh : Measurable h) (dg : DependsOn g S) (dh : DependsOn h T) :
    ∫ x, g x * h x ∂(Measure.pi μ) = (∫ x, g x ∂(Measure.pi μ)) * ∫ x, h x ∂(Measure.pi μ) := by
  have hne : ∀ i, Nonempty (α i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
  obtain ⟨x0⟩ : Nonempty (∀ i, α i) := inferInstance
  have hind : iIndepFun (fun i (ω : ∀ i, α i) => ω i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun i => id) (fun i => aemeasurable_id)
  have h2 := hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  set eS : (∀ i : S, α i) → (∀ i, α i) := fun v => Function.updateFinset x0 S v with heS
  set eT : (∀ i : T, α i) → (∀ i, α i) := fun v => Function.updateFinset x0 T v with heT
  have mS : Measurable eS := measurable_updateFinset
  have mT : Measurable eT := measurable_updateFinset
  have h3 := h2.comp (hg.comp mS) (hh.comp mT)
  have cg : ∀ ω, g (eS (fun i : S => ω i)) = g ω := fun ω => dg (fun i hi => by
    have : i ∈ S := hi
    simp [heS, Function.updateFinset, this])
  have ch : ∀ ω, h (eT (fun i : T => ω i)) = h ω := fun ω => dh (fun i hi => by
    have : i ∈ T := hi
    simp [heT, Function.updateFinset, this])
  have e1 : (g ∘ eS) ∘ (fun (ω : ∀ i, α i) (i : S) => ω i) = g := funext cg
  have e2 : (h ∘ eT) ∘ (fun (ω : ∀ i, α i) (i : T) => ω i) = h := funext ch
  rw [e1, e2] at h3
  exact h3.integral_fun_mul_eq_mul_integral hg.aestronglyMeasurable hh.aestronglyMeasurable

/-! ### the weights `w(X) = E ∏_X f` -/

/-- `w(X) = E ∏_{p∈X} f_p` -/
noncomputable def wt (f : P → (∀ i, α i) → ℝ) (X : Finset P) : ℝ :=
  ∫ x, ∏ p ∈ X, f p x ∂(Measure.pi μ)

/-- `Z_S = E ∏_{q∈S} (1 + f_q)` -/
noncomputable def ZE (f : P → (∀ i, α i) → ℝ) (S : Finset P) : ℝ :=
  ∫ x, ∏ q ∈ S, (1 + f q x) ∂(Measure.pi μ)

variable {f f' : P → (∀ i, α i) → ℝ} {u d : ℝ}

theorem integrable_prod_fam (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (X : Finset P) :
    Integrable (fun x => ∏ p ∈ X, f p x) (Measure.pi μ) :=
  (finner_real μ ℓ hG.links f hf.meas hf.dep (fun _ => u) (fun _ => hf.nonneg) X
    (fun p _ => hf.sq p) (fun p _ => hf.norm p)).1

/-- **6a** for a family: `|w(X)| ≤ u^{|X|}` -/
theorem abs_wt_le (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (X : Finset P) : |wt μ f X| ≤ u ^ X.card := by
  have := (finner_real μ ℓ hG.links f hf.meas hf.dep (fun _ => u) (fun _ => hf.nonneg) X
    (fun p _ => hf.sq p) (fun p _ => hf.norm p)).2
  simpa [wt] using this

theorem dep_prod (hd : ∀ p, DependsOn (f p) (ℓ p)) (A : Finset P) :
    DependsOn (fun x => ∏ p ∈ A, f p x) (A.biUnion ℓ) := by
  intro x y h
  refine prod_congr rfl (fun p hp => hd p (fun i hi => h i ?_))
  exact mem_coe.2 (mem_biUnion.2 ⟨p, hp, hi⟩)

theorem sw_wt (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) : SW (padj ℓ) (wt μ f) u where
  w0 := by simp [wt]
  bound := abs_wt_le μ ℓ hG hf
  mul := by
    intro A B hAB hn
    have hdis : Disjoint (A.biUnion ℓ) (B.biUnion ℓ) := by
      rw [disjoint_biUnion_left]
      intro a ha
      rw [disjoint_biUnion_right]
      intro b hb
      by_contra h
      exact hn a ha b hb ⟨fun e => disjoint_left.1 hAB ha (e ▸ hb), h⟩
    unfold wt
    simp only [prod_union hAB]
    exact integral_mul_indep μ _ _ _ _ hdis (Finset.measurable_prod A (fun p _ => hf.meas p))
      (Finset.measurable_prod B (fun p _ => hf.meas p)) (dep_prod ℓ hf.dep A) (dep_prod ℓ hf.dep B)

theorem ZE_eq (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (S : Finset P) : ZE μ f S = Z (wt μ f) S := by
  unfold ZE Z wt
  simp only [prod_one_add]
  exact integral_finsetSum _ (fun A _ => integrable_prod_fam μ ℓ hG hf A)

theorem integrable_one_add (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (S : Finset P) :
    Integrable (fun x => ∏ q ∈ S, (1 + f q x)) (Measure.pi μ) := by
  simp only [prod_one_add]
  exact integrable_finsetSum _ (fun A _ => integrable_prod_fam μ ℓ hG hf A)

/-- closeness in `L²` gives closeness of the weights -/
theorem close_wt (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (hf' : LinkFam μ ℓ f' u) (hd0 : 0 ≤ d)
    (hi : ∀ p, Integrable (fun x => (f p x - f' p x) ^ 2) (Measure.pi μ))
    (hn : ∀ p, ∫ x, (f p x - f' p x) ^ 2 ∂(Measure.pi μ) ≤ d ^ 2) :
    Close (wt μ f) (wt μ f') u d := by
  intro A
  set mix : Finset P → P → (∀ i, α i) → ℝ := fun B q => if q ∈ B then f' q else f q with hmix
  have mixfam : ∀ B, LinkFam μ ℓ (mix B) u := by
    intro B
    refine ⟨hf.nonneg, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩ <;>
      simp only [hmix] <;> split_ifs
    exacts [hf'.meas p, hf.meas p, hf'.dep p, hf.dep p, hf'.sq p, hf.sq p, hf'.norm p, hf.norm p]
  have one : ∀ B : Finset P, ∀ a ∈ A, a ∉ B →
      |wt μ (mix B) A - wt μ (mix (insert a B)) A| ≤ u ^ (A.card - 1) * d := by
    intro B a ha haB
    set g : P → (∀ i, α i) → ℝ := fun q x => if q = a then f a x - f' a x else mix B q x with hg
    set c : P → ℝ := fun q => if q = a then d else u with hc
    have gm : ∀ p, Measurable (g p) := by
      intro p
      by_cases h : p = a
      · simp only [hg, if_pos h]; exact (hf.meas a).sub (hf'.meas a)
      · simp only [hg, if_neg h]; exact (mixfam B).meas p
    have gd : ∀ p, DependsOn (g p) (ℓ p) := by
      intro p x y hxy
      by_cases h : p = a
      · subst h
        simp only [hg, if_true]
        rw [hf.dep p hxy, hf'.dep p hxy]
      · simp only [hg, if_neg h]; exact (mixfam B).dep p hxy
    have gi : ∀ p ∈ A, Integrable (fun x => g p x ^ 2) (Measure.pi μ) := by
      intro p _
      by_cases h : p = a
      · simp only [hg, if_pos h]; exact hi a
      · simp only [hg, if_neg h]; exact (mixfam B).sq p
    have gn : ∀ p ∈ A, ∫ x, g p x ^ 2 ∂(Measure.pi μ) ≤ c p ^ 2 := by
      intro p _
      by_cases h : p = a
      · simp only [hg, hc, if_pos h]; exact hn a
      · simp only [hg, hc, if_neg h]; exact (mixfam B).norm p
    have c0 : ∀ p, 0 ≤ c p := fun p => by
      simp only [hc]; split_ifs; exacts [hd0, hf.nonneg]
    have F := (finner_real μ ℓ hG.links g gm gd c c0 A gi gn).2
    have ec : ∏ p ∈ A, c p = u ^ (A.card - 1) * d := by
      rw [← mul_prod_erase A c ha]
      have : ∏ p ∈ A.erase a, c p = u ^ (A.card - 1) := by
        rw [← card_erase_of_mem ha, ← prod_const]
        exact prod_congr rfl (fun p hp => by simp only [hc, if_neg (mem_erase.1 hp).1])
      rw [this]
      simp only [hc, if_true]
      ring
    have ed : wt μ (mix B) A - wt μ (mix (insert a B)) A = ∫ x, ∏ p ∈ A, g p x ∂(Measure.pi μ) := by
      unfold wt
      rw [← integral_sub (integrable_prod_fam μ ℓ hG (mixfam B) A)
        (integrable_prod_fam μ ℓ hG (mixfam _) A)]
      refine integral_congr_ae (ae_of_all _ (fun x => ?_))
      show ∏ p ∈ A, mix B p x - ∏ p ∈ A, mix (insert a B) p x = ∏ p ∈ A, g p x
      rw [← mul_prod_erase A (fun p => mix B p x) ha,
        ← mul_prod_erase A (fun p => mix (insert a B) p x) ha,
        ← mul_prod_erase A (fun p => g p x) ha]
      have e1 : ∏ p ∈ A.erase a, mix (insert a B) p x = ∏ p ∈ A.erase a, mix B p x := by
        refine prod_congr rfl (fun p hp => ?_)
        have : p ≠ a := (mem_erase.1 hp).1
        simp only [hmix, mem_insert, this, false_or]
      have e2 : ∏ p ∈ A.erase a, g p x = ∏ p ∈ A.erase a, mix B p x := by
        refine prod_congr rfl (fun p hp => ?_)
        simp only [hg, if_neg (mem_erase.1 hp).1]
      rw [e1, e2]
      simp only [hmix, hg, if_true, mem_insert_self, if_neg haB]
      ring
    rw [ed, ← ec]
    exact F
  have all : ∀ B ⊆ A, |wt μ f A - wt μ (mix B) A| ≤ B.card * u ^ (A.card - 1) * d := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro _
      have : mix ∅ = f := by funext q; simp [hmix]
      simp [this]
    | @insert a B haB ih =>
      intro hsub
      have h1 := ih ((subset_insert _ _).trans hsub)
      have h2 := one B a (hsub (mem_insert_self _ _)) haB
      refine le_trans (abs_sub_le _ (wt μ (mix B) A) _) ?_
      rw [card_insert_of_notMem haB]
      push_cast
      linarith
  have e : wt μ (mix A) A = wt μ f' A := by
    unfold wt
    refine integral_congr_ae (ae_of_all _ (fun x => prod_congr rfl (fun p hp => ?_)))
    simp only [hmix, if_pos hp]
  have := all A Subset.rfl
  rwa [e] at this

/-! ### 6b to 6e for the expectations -/

/-- **6b (peeling)** -/
theorem peel (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) {p : P} {S : Finset P} (hp : p ∈ S) :
    ZE μ f S = ZE μ f (S.erase p) +
      ∑ X ∈ univ.filter (fun X => Conn (padj ℓ) p X ∧ X ⊆ S),
        wt μ f X * ZE μ f (S \ Ncl (padj ℓ) X) := by
  have h := decomp (sw_wt μ ℓ hG hf) (notMem_erase p S)
  rw [insert_erase hp] at h
  simp only [ZE_eq μ ℓ hG hf]
  rw [h]
  congr 1
  refine sum_congr rfl (fun X hX => ?_)
  have hpX : p ∈ X := (mem_filter.1 hX).2.1.1
  have : S.erase p \ Ncl (padj ℓ) X = S \ Ncl (padj ℓ) X := by
    ext q
    simp only [mem_sdiff, mem_erase]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun e => h2 (mem_Ncl.2 (Or.inl (e ▸ hpX))), h1⟩, h2⟩
  rw [this]

/-- **6c** -/
theorem ZE_ratio (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (hu : u ≤ 1 / 2 ^ 14) (S : Finset P) (p : P) :
    0 < ZE μ f S ∧ 1 / 2 ≤ ZE μ f S / ZE μ f (S.erase p) ∧ ZE μ f S / ZE μ f (S.erase p) ≤ 3 / 2 := by
  have g := good (padj_symm ℓ) (padj_irrefl ℓ) hG.nbrs (sw_wt μ ℓ hG hf) hf.nonneg hu S S Subset.rfl
  simp only [ZE_eq μ ℓ hG hf]
  exact ⟨g.1, g.2 p⟩

/-- **6c**, positivity (no plaquette needed) -/
theorem ZE_pos (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (hu : u ≤ 1 / 2 ^ 14) (S : Finset P) :
    0 < ZE μ f S := by
  rw [ZE_eq μ ℓ hG hf]
  exact (good (padj_symm ℓ) (padj_irrefl ℓ) hG.nbrs (sw_wt μ ℓ hG hf) hf.nonneg hu S S Subset.rfl).1

/-- **6d (decay)** -/
theorem ZE_decay (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (hu : u ≤ 1 / 2 ^ 14) (k : ℕ)
    (S S' : Finset P) (p : P) (h : Agree (padj ℓ) k p S S') :
    |ZE μ f S / ZE μ f (S.erase p) - ZE μ f S' / ZE μ f (S'.erase p)| ≤ (1 / 2) ^ k := by
  simp only [ZE_eq μ ℓ hG hf]
  exact rat_decay (padj_symm ℓ) (padj_irrefl ℓ) hG.nbrs (sw_wt μ ℓ hG hf) hf.nonneg hu k S S' p h

/-- **6e (change of family)** -/
theorem ZE_change (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (hf' : LinkFam μ ℓ f' u) (hu : u ≤ 1 / 2 ^ 14)
    (hd0 : 0 ≤ d) (hi : ∀ p, Integrable (fun x => (f p x - f' p x) ^ 2) (Measure.pi μ))
    (hn : ∀ p, ∫ x, (f p x - f' p x) ^ 2 ∂(Measure.pi μ) ≤ d ^ 2) (S : Finset P) (p : P) :
    |ZE μ f S / ZE μ f (S.erase p) - ZE μ f' S / ZE μ f' (S.erase p)| ≤ 50 * d := by
  simp only [ZE_eq μ ℓ hG hf, ZE_eq μ ℓ hG hf']
  exact rat_change (padj_symm ℓ) (padj_irrefl ℓ) hG.nbrs (sw_wt μ ℓ hG hf) (sw_wt μ ℓ hG hf')
    (close_wt μ ℓ hG hf hf' hd0 hi hn) hf.nonneg hu hd0 S p

/-! ### 6f: the insertion -/

/-- `T_{p,S}(s) = E(f_p ∏_{q∈S∖p} (1 + s f_q)) / E ∏_{q∈S} (1 + s f_q)` -/
noncomputable def TE (f : P → (∀ i, α i) → ℝ) (p : P) (S : Finset P) (s : ℝ) : ℝ :=
  (∫ x, f p x * ∏ q ∈ S.erase p, (1 + s * f q x) ∂(Measure.pi μ)) / ZE μ (fun q x => s * f q x) S

theorem fam_smul (hf : LinkFam μ ℓ f u) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    LinkFam μ ℓ (fun q x => s * f q x) u := by
  have e : ∀ p, (fun x => (s * f p x) ^ 2) = fun x => s ^ 2 * f p x ^ 2 := fun p => by
    funext x; ring
  have s2 : s ^ 2 ≤ 1 := pow_le_one₀ s0 s1
  refine ⟨hf.nonneg, fun p => (hf.meas p).const_mul s, fun p x y h => by
    rw [hf.dep p h], fun p => ?_, fun p => ?_⟩
  · rw [e p]; exact (hf.sq p).const_mul _
  · rw [e p, integral_const_mul]
    refine le_trans (mul_le_of_le_one_left ?_ s2) (hf.norm p)
    exact integral_nonneg (fun x => sq_nonneg _)

theorem fam_insert (hf : LinkFam μ ℓ f u) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (p : P) :
    LinkFam μ ℓ (fun q x => if q = p then f q x else s * f q x) u := by
  have h := fam_smul μ ℓ hf s0 s1
  refine ⟨hf.nonneg, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩ <;> split_ifs
  exacts [hf.meas q, h.meas q, hf.dep q, h.dep q, hf.sq q, h.sq q, hf.norm q, h.norm q]

/-- the insertion expectation as the signed sum over connected sets -/
theorem TE_eq (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    {p : P} {S : Finset P} (hp : p ∈ S) :
    TE μ f p S s = Tc (padj ℓ) (wt μ (fun q x => s * f q x))
      (wt μ (fun q x => if q = p then f q x else s * f q x)) p S := by
  set fs : P → (∀ i, α i) → ℝ := fun q x => s * f q x with hfs
  set g : P → (∀ i, α i) → ℝ := fun q x => if q = p then f q x else s * f q x with hg
  have Hs : LinkFam μ ℓ fs u := fam_smul μ ℓ hf s0 s1
  have Hg : LinkFam μ ℓ g u := fam_insert μ ℓ hf s0 s1 p
  have same : ∀ A : Finset P, p ∉ A → ∀ x, ∏ q ∈ A, g q x = ∏ q ∈ A, fs q x := by
    intro A hA x
    refine prod_congr rfl (fun q hq => ?_)
    have : q ≠ p := fun e => hA (e ▸ hq)
    simp only [hg, hfs, if_neg this]
  have samew : ∀ T : Finset P, p ∉ T → Z (wt μ g) T = Z (wt μ fs) T := by
    intro T hT
    refine sum_congr rfl (fun A hA => ?_)
    unfold wt
    exact integral_congr_ae (ae_of_all _ (same A (fun h => hT (mem_powerset.1 hA h))))
  have num : ∫ x, f p x * ∏ q ∈ S.erase p, (1 + s * f q x) ∂(Measure.pi μ)
      = Z (wt μ g) S - Z (wt μ g) (S.erase p) := by
    rw [← ZE_eq μ ℓ hG Hg, ← ZE_eq μ ℓ hG Hg]
    unfold ZE
    rw [← integral_sub (integrable_one_add μ ℓ hG Hg S) (integrable_one_add μ ℓ hG Hg _)]
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    dsimp only
    have e : ∏ q ∈ S.erase p, (1 + g q x) = ∏ q ∈ S.erase p, (1 + s * f q x) := by
      refine prod_congr rfl (fun q hq => ?_)
      simp only [hg, if_neg (mem_erase.1 hq).1]
    rw [← mul_prod_erase S (fun q => 1 + g q x) hp, e]
    simp only [hg, if_true]
    ring
  unfold TE
  rw [num, ZE_eq μ ℓ hG Hs]
  have h := decomp (sw_wt μ ℓ hG Hg) (notMem_erase p S)
  rw [insert_erase hp] at h
  rw [h, add_sub_cancel_left, sum_div]
  unfold Tc term
  rw [← sum_filter, filter_filter]
  refine sum_congr rfl (fun X hX => ?_)
  have hpX : p ∈ X := (mem_filter.1 hX).2.1.1
  have hN : p ∈ Ncl (padj ℓ) X := mem_Ncl.2 (Or.inl hpX)
  have e : S.erase p \ Ncl (padj ℓ) X = S \ Ncl (padj ℓ) X := by
    ext q
    simp only [mem_sdiff, mem_erase]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun e => h2 (e ▸ hN), h1⟩, h2⟩
  rw [e, samew _ (fun h => (mem_sdiff.1 h).2 hN), mul_div_assoc]

/-- **6f, size** -/
theorem TE_bound (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (hu : u ≤ 1 / 2 ^ 14) {s : ℝ} (s0 : 0 ≤ s)
    (s1 : s ≤ 1) {p : P} {S : Finset P} (hp : p ∈ S) : |TE μ f p S s| ≤ 40 * u := by
  rw [TE_eq μ ℓ hG hf s0 s1 hp]
  exact Tc_bound (padj_symm ℓ) (padj_irrefl ℓ) hG.nbrs (sw_wt μ ℓ hG (fam_smul μ ℓ hf s0 s1))
    (sw_wt μ ℓ hG (fam_insert μ ℓ hf s0 s1 p)) hf.nonneg hu p S

/-- **6f, decay** -/
theorem TE_decay (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (hu : u ≤ 1 / 2 ^ 14) {s : ℝ} (s0 : 0 ≤ s)
    (s1 : s ≤ 1) (k : ℕ) {p : P} {S S' : Finset P} (hp : p ∈ S) (hp' : p ∈ S')
    (h : Agree (padj ℓ) k p S S') : |TE μ f p S s - TE μ f p S' s| ≤ (1 / 2) ^ k := by
  rw [TE_eq μ ℓ hG hf s0 s1 hp, TE_eq μ ℓ hG hf s0 s1 hp']
  exact Tc_decay (padj_symm ℓ) (padj_irrefl ℓ) hG.nbrs (sw_wt μ ℓ hG (fam_smul μ ℓ hf s0 s1))
    (sw_wt μ ℓ hG (fam_insert μ ℓ hf s0 s1 p)) hf.nonneg hu k S S' p h

/-- **6f, change of family** -/
theorem TE_change (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (hf' : LinkFam μ ℓ f' u) (hu : u ≤ 1 / 2 ^ 14)
    (hd0 : 0 ≤ d) (hi : ∀ p, Integrable (fun x => (f p x - f' p x) ^ 2) (Measure.pi μ))
    (hn : ∀ p, ∫ x, (f p x - f' p x) ^ 2 ∂(Measure.pi μ) ≤ d ^ 2) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    {p : P} {S : Finset P} (hp : p ∈ S) : |TE μ f p S s - TE μ f' p S s| ≤ 50 * d := by
  rw [TE_eq μ ℓ hG hf s0 s1 hp, TE_eq μ ℓ hG hf' s0 s1 hp]
  have s2 : s ^ 2 ≤ 1 := pow_le_one₀ s0 s1
  have e : ∀ q, (fun x => (s * f q x - s * f' q x) ^ 2) = fun x => s ^ 2 * (f q x - f' q x) ^ 2 :=
    fun q => by funext x; ring
  have si : ∀ q, Integrable (fun x => (s * f q x - s * f' q x) ^ 2) (Measure.pi μ) := fun q => by
    rw [e q]; exact (hi q).const_mul _
  have sn : ∀ q, ∫ x, (s * f q x - s * f' q x) ^ 2 ∂(Measure.pi μ) ≤ d ^ 2 := fun q => by
    rw [e q, integral_const_mul]
    exact le_trans (mul_le_of_le_one_left (integral_nonneg (fun x => sq_nonneg _)) s2) (hn q)
  have H := fam_smul μ ℓ hf s0 s1
  have H' := fam_smul μ ℓ hf' s0 s1
  have G := fam_insert μ ℓ hf s0 s1 p
  have G' := fam_insert μ ℓ hf' s0 s1 p
  refine Tc_change (padj_symm ℓ) (padj_irrefl ℓ) hG.nbrs (sw_wt μ ℓ hG H) (sw_wt μ ℓ hG H')
    (sw_wt μ ℓ hG G) (sw_wt μ ℓ hG G') (close_wt μ ℓ hG H H' hd0 si sn)
    (close_wt μ ℓ hG G G' hd0 ?_ ?_) hf.nonneg hu hd0 p S
  · intro q
    by_cases h : q = p
    · simp only [if_pos h]; exact hi q
    · simp only [if_neg h]; exact si q
  · intro q
    by_cases h : q = p
    · simp only [if_pos h]; exact hn q
    · simp only [if_neg h]; exact sn q

/-! ### 6g: the formula that replaces the Mayer series -/

theorem wt_smul (s : ℝ) (A : Finset P) : wt μ (fun q x => s * f q x) A = s ^ A.card * wt μ f A := by
  unfold wt
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (fun x => by
    simp only [prod_mul_distrib, prod_const]))

theorem ZE_smul (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (S : Finset P) : ZE μ (fun q x => s * f q x) S = ∑ A ∈ S.powerset, s ^ A.card * wt μ f A := by
  rw [ZE_eq μ ℓ hG (fam_smul μ ℓ hf s0 s1)]
  exact sum_congr rfl (fun A _ => wt_smul μ s A)

theorem num_eq (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (s : ℝ) (p : P) (S : Finset P) (hp : p ∈ S) :
    ∫ x, f p x * ∏ q ∈ S.erase p, (1 + s * f q x) ∂(Measure.pi μ)
      = ∑ A ∈ S.powerset.filter (fun A => p ∈ A), s ^ (A.card - 1) * wt μ f A := by
  have e : ∀ x, f p x * ∏ q ∈ S.erase p, (1 + s * f q x)
      = ∑ B ∈ (S.erase p).powerset, s ^ B.card * ∏ q ∈ insert p B, f q x := by
    intro x
    rw [prod_one_add, mul_sum]
    refine sum_congr rfl (fun B hB => ?_)
    have hpB : p ∉ B := fun h => (mem_erase.1 (mem_powerset.1 hB h)).1 rfl
    rw [prod_insert hpB, prod_mul_distrib, prod_const]
    ring
  rw [integral_congr_ae (ae_of_all _ e),
    integral_finsetSum _ (fun B _ => (integrable_prod_fam μ ℓ hG hf _).const_mul _)]
  simp only [integral_const_mul]
  refine sum_nbij' (fun B => insert p B) (fun A => A.erase p) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    have hB' := mem_powerset.1 hB
    refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hp (hB'.trans (erase_subset _ _))),
      mem_insert_self _ _⟩
  · intro A hA
    exact mem_powerset.2 (erase_subset_erase _ (mem_powerset.1 (mem_filter.1 hA).1))
  · intro B hB
    exact erase_insert (fun h => (mem_erase.1 (mem_powerset.1 hB h)).1 rfl)
  · intro A hA
    exact insert_erase (mem_filter.1 hA).2
  · intro B hB
    have hpB : p ∉ B := fun h => (mem_erase.1 (mem_powerset.1 hB h)).1 rfl
    rw [card_insert_of_notMem hpB, Nat.add_sub_cancel]
    rfl

/-- **6g**: `log E ∏_{q∈S} (1 + f_q) = Σ_{p∈S} ∫₀¹ T_{p,S}(s) ds` -/
theorem log_ZE (hG : Geom ℓ) (hf : LinkFam μ ℓ f u) (hu : u ≤ 1 / 2 ^ 14) (S : Finset P) :
    Real.log (ZE μ f S) = ∑ p ∈ S, ∫ s in (0 : ℝ)..1, TE μ f p S s := by
  set Y : ℝ → ℝ := fun s => ∑ A ∈ S.powerset, s ^ A.card * wt μ f A with hY
  set N : P → ℝ → ℝ := fun p s =>
    ∑ A ∈ S.powerset.filter (fun A => p ∈ A), s ^ (A.card - 1) * wt μ f A with hN
  have I01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have pos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < Y s := by
    intro s hs
    rw [I01] at hs
    have := ZE_pos μ ℓ hG (fam_smul μ ℓ hf hs.1 hs.2) hu S
    rw [ZE_smul μ ℓ hG hf hs.1 hs.2] at this
    exact this
  have der : ∀ s : ℝ, HasDerivAt Y (∑ p ∈ S, N p s) s := by
    intro s
    have h1 : HasDerivAt Y (∑ A ∈ S.powerset, (A.card : ℝ) * s ^ (A.card - 1) * wt μ f A) s :=
      HasDerivAt.fun_sum (fun A _ => (hasDerivAt_pow A.card s).mul_const _)
    have h2 : ∑ A ∈ S.powerset, (A.card : ℝ) * s ^ (A.card - 1) * wt μ f A = ∑ p ∈ S, N p s := by
      simp only [hN, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl (fun A hA => ?_)
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 hA), sum_const,
        nsmul_eq_mul, mul_assoc]
    rwa [h2] at h1
  have cY : Continuous Y := by
    simp only [hY]; fun_prop
  have cN : ∀ p, Continuous (N p) := fun p => by
    simp only [hN]; fun_prop
  have ci : ∀ p, IntervalIntegrable (fun s => N p s / Y s) volume 0 1 := fun p =>
    ((cN p).continuousOn.div cY.continuousOn (fun s hs => (pos s hs).ne')).intervalIntegrable
  have T : ∀ p ∈ S, ∫ s in (0 : ℝ)..1, TE μ f p S s = ∫ s in (0 : ℝ)..1, N p s / Y s := by
    intro p hp
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [I01] at hs
    unfold TE
    rw [num_eq μ ℓ hG hf s p S hp, ZE_smul μ ℓ hG hf hs.1 hs.2]
  rw [sum_congr rfl T, ← intervalIntegral.integral_finsetSum (fun p _ => ci p)]
  have F : ∫ s in (0 : ℝ)..1, (∑ p ∈ S, N p s / Y s) = Real.log (Y 1) - Real.log (Y 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.log (Y s))
      (fun s hs => ?_) ?_
    · have := (der s).log (pos s hs).ne'
      rwa [sum_div] at this
    · have := IntervalIntegrable.sum S (fun p _ => ci p)
      simpa only [Finset.sum_fn] using this
  rw [F]
  have y1 : Y 1 = ZE μ f S := by
    rw [ZE_eq μ ℓ hG hf]
    simp only [hY, one_pow, one_mul, Z]
  have y0 : Y 0 = 1 := by
    simp only [hY]
    rw [sum_eq_single ∅]
    · simp [wt]
    · intro A _ hA
      rw [zero_pow (card_pos.2 (nonempty_iff_ne_empty.2 hA)).ne', zero_mul]
    · simp
  rw [y1, y0, Real.log_one, sub_zero]

/-- the hypotheses on the family can hold with nonzero functions: constants -/
theorem linkFam_const (hu0 : 0 ≤ u) : LinkFam μ ℓ (fun _ _ => u) u :=
  ⟨hu0, fun _ => measurable_const, fun _ _ _ _ => rfl, fun _ => integrable_const _,
    fun _ => by simp⟩

end

end Signed
end UVLean
