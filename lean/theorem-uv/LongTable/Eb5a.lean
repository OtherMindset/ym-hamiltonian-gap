/- Job Eb5, first part: 5.0a, 5.0b, 5.0c. -/
import LongTable.Eb5Stmts
import Mathlib

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 UVLean.Chain MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false

/-! ### plaquettes and links -/

variable {L : ℕ} [NeZero L]

theorem e_ne_zero (hL : 2 ≤ L) : (e0 : Sites L) ≠ 0 ∧ (e1 : Sites L) ≠ 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  constructor <;> intro h <;> simp [e0, e1, Prod.ext_iff] at h

theorem mem_plaqOf_linksOf {l : LinkS L L} {p : Sites L} (h : l ∈ linksOf (a := L) (b := L) p) :
    p ∈ plaqOf (a := L) (b := L) l := by
  unfold linksOf at h
  simp only [mem_insert, mem_singleton] at h
  unfold plaqOf
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem card_plaqOf (hL : 2 ≤ L) (l : LinkS L L) : (plaqOf (a := L) (b := L) l).card = 2 := by
  have h := e_ne_zero hL
  unfold plaqOf
  split <;> rw [card_pair]
  · intro c; exact h.2 (sub_eq_self.1 c.symm)
  · intro c; exact h.1 (sub_eq_self.1 c)

theorem prod_links_twice (hL : 2 ≤ L) (g : LinkS L L → ℝ) :
    ∏ p : Sites L, ∏ e ∈ linksOf (a := L) (b := L) p, g e = ∏ e : LinkS L L, g e ^ 2 := by
  rw [prod_comm' (t' := univ) (s' := fun e => plaqOf (a := L) (b := L) e)]
  · exact prod_congr rfl fun e _ => by rw [prod_const, card_plaqOf hL]
  · intro p e
    simp only [mem_univ, true_and, and_true]
    exact ⟨fun h => mem_plaqOf_linksOf h, fun h => mem_linksOf_plaqOf h⟩

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G}

open Step

theorem A_pos (hK : KernelFacts D) (s : Step G L) (hτ : 0 < s.τ) (u : Fin s.j → (Link L → G))
    (e : Link L) : 0 < s.A D Lg u e := by
  have hδ : 0 < s.δ := by unfold Step.δ; positivity
  unfold Step.A Afac
  exact mul_pos (prod_pos fun i _ => div_pos (hK.pos _ hδ _) (hK.pos _ hδ _)) (Real.exp_pos _)

/-- **5.0a** -/
theorem s50a (hK : KernelFacts D) : S50a D Lg := by
  intro L _ hL s hτ u
  have h : ∀ p : Sites L, 1 + s.fp D Lg u p
      = s.B D Lg u p * ∏ e ∈ linksOf (a := L) (b := L) p, Real.sqrt (s.A D Lg u e) := by
    intro p; unfold Step.fp; ring
  simp_rw [h]
  rw [prod_mul_distrib, prod_links_twice hL, mul_comm]
  congr 1
  exact prod_congr rfl fun e _ => (Real.sq_sqrt (A_pos hK s hτ u e).le).symm

theorem uext_congr {j : ℕ} (u v : Fin j → (Link L → G)) (e : Link L) (h : ∀ i, u i e = v i e)
    (i : ℕ) : uext u i e = uext v i e := by
  cases i with
  | zero => rfl
  | succ k =>
    simp only [uext]
    split
    · exact h _
    · rfl

/-- **5.0b** -/
theorem s50b : S50b D Lg := by
  intro L _ s u v p h
  have hu : ∀ i, ∀ e ∈ linksOf (a := L) (b := L) p, uext u i e = uext v i e :=
    fun i e he => uext_congr u v e (fun k => h k e he) i
  have hy : ∀ i, ∀ e ∈ linksOf (a := L) (b := L) p, yF Lg u i e = yF Lg v i e := by
    intro i e he
    show Lg.Log (uext u i e) = Lg.Log (uext v i e)
    rw [hu i e he]
  have hc : ∀ i, curlU Lg s.U (yF Lg u i) p = curlU Lg s.U (yF Lg v i) p := by
    intro i
    have h1 := hy i (p, 0) (by simp [linksOf])
    have h2 := hy i (p + e0, 1) (by simp [linksOf])
    have h3 := hy i (p + e1, 0) (by simp [linksOf])
    have h4 := hy i (p, 1) (by simp [linksOf])
    simp only [curlU, curlL, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, curlFn, h1, h2, h3, h4]
  have hV : s.V Lg u p = s.V Lg v p := by
    unfold Step.V
    simp_rw [hc]
  have hA : ∀ e ∈ linksOf (a := L) (b := L) p, s.A D Lg u e = s.A D Lg v e := by
    intro e he
    unfold Step.A Afac LamE
    simp_rw [hu _ e he, hy _ e he]
  have hB : s.B D Lg u p = s.B D Lg v p := by
    unfold Step.B Bfac LamP
    have hh : ∀ (i : ℕ) (x : Link L → G), holS (x * uext u i) p = holS (x * uext v i) p := by
      intro i x
      have h1 := hu i (p, 0) (by simp [linksOf])
      have h2 := hu i (p + e0, 1) (by simp [linksOf])
      have h3 := hu i (p + e1, 0) (by simp [linksOf])
      have h4 := hu i (p, 1) (by simp [linksOf])
      simp only [holS, Pi.mul_apply, h1, h2, h3, h4]
    simp_rw [hh, hc]
  refine ⟨?_, ?_⟩
  · unfold Step.fp
    rw [hB, prod_congr rfl fun e he => by rw [hA e he]]
  · unfold Step.fU
    rw [hV]

end

/-! ### the product over links -/

section
variable {α β γ : Type*} [Fintype α] [Fintype β] [MeasurableSpace γ] (μ : Measure γ)
  [IsProbabilityMeasure μ]

theorem mp_uncurry : MeasurePreserving (fun (u : α → β → γ) (q : α × β) => u q.1 q.2)
    (Measure.pi fun _ => Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have hm : Measurable (fun (u : α → β → γ) (q : α × β) => u q.1 q.2) :=
    measurable_pi_iff.2 fun q => (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  symm
  have e : (fun (u : α → β → γ) (q : α × β) => u q.1 q.2) ⁻¹' (Set.univ.pi s)
      = Set.univ.pi fun a => Set.univ.pi fun b => s (a, b) := by
    ext u
    simp [Set.mem_pi, Prod.forall]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), e, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

theorem mp_curry : MeasurePreserving (fun (w : α × β → γ) (a : α) (b : β) => w (a, b))
    (Measure.pi fun _ => μ) (Measure.pi fun _ => Measure.pi fun _ => μ) := by
  have hm : Measurable (fun (w : α × β → γ) (a : α) (b : β) => w (a, b)) :=
    measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => measurable_pi_apply (a, b)
  refine ⟨hm, ?_⟩
  rw [← (mp_uncurry (α := α) (β := β) μ).map_eq, Measure.map_map hm (mp_uncurry μ).measurable]
  exact Measure.map_id

theorem mp_flip : MeasurePreserving (fun (u : α → β → γ) (b : β) (a : α) => u a b)
    (Measure.pi fun _ => Measure.pi fun _ => μ) (Measure.pi fun _ => Measure.pi fun _ => μ) := by
  have h2 := measurePreserving_piCongrLeft (α := fun _ : β × α => γ) (fun _ => μ)
    (Equiv.prodComm α β)
  have e : (fun (u : α → β → γ) (b : β) (a : α) => u a b)
      = (fun (w : β × α → γ) (b : β) (a : α) => w (b, a)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : β × α => γ) (Equiv.prodComm α β)) ∘
        (fun (u : α → β → γ) (q : α × β) => u q.1 q.2) := by
    funext u b a
    simp only [Function.comp]
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : β × α => γ) (Equiv.prodComm α β)
      (fun q : α × β => u q.1 q.2) (a, b)
    exact this.symm
  rw [e]
  exact (mp_curry (α := β) (β := α) μ).comp (h2.comp (mp_uncurry μ))

/-- integral of a product of functions of different coordinates -/
theorem lint_pi_prod (ν : Measure γ) [IsProbabilityMeasure ν] (F : β → γ → ℝ≥0∞)
    (hF : ∀ b, Measurable (F b)) :
    ∫⁻ v, ∏ b, F b (v b) ∂(Measure.pi fun _ : β => ν) = ∏ b, ∫⁻ x, F b x ∂ν := by
  have hi : iIndepFun (fun (b : β) (v : β → γ) => F b (v b)) (Measure.pi fun _ : β => ν) :=
    iIndepFun_pi fun b => (hF b).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ _ hi
    fun b => (hF b).comp (measurable_pi_apply b)]
  refine prod_congr rfl fun b _ => ?_
  exact (measurePreserving_eval (fun _ : β => ν) b).lintegral_comp (hF b)

end

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G}

/-- **5.0c** -/
theorem s50c (hK : KernelFacts D) : S50c D := by
  intro L _ j δ τ hδ hτ h hh
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hcast : ((j + 1 : ℕ) : ℝ) * δ = ((j : ℝ) + 1) * δ := by push_cast; ring
  set c : ℝ≥0∞ := pE D τ 1 with hc
  set F : Link L → (Fin j → G) → ℝ≥0∞ := fun e v =>
    h e v * (∏ i ∈ range (j + 1), pE D δ ((uext v i)⁻¹ * uext v (i + 1))) / c with hF
  have hu : ∀ i : ℕ, Measurable fun v : Fin j → G => uext v i := by
    intro i
    cases i with
    | zero => exact measurable_const
    | succ k =>
      simp only [uext]
      split
      · exact measurable_pi_apply _
      · exact measurable_const
  have hFm : ∀ e, Measurable (F e) := by
    intro e
    refine ((hh e).mul ?_).div_const _
    exact Finset.measurable_prod _ fun i _ =>
      (meas_pE hK hδ).comp ((hu i).inv.mul (hu (i + 1)))
  have e1 : ∀ u : Fin j → (Link L → G),
      (∏ e, h e (fun i => u i e)) * ENNReal.ofReal (dens D δ τ u) = ∏ e, F e (fun i => u i e) := by
    intro u
    have hx : ∀ (i : ℕ) (e : Link L), uext (fun k => u k e) i = uext u i e := by
      intro i e
      cases i with
      | zero => rfl
      | succ k =>
        simp only [uext]
        split <;> rfl
    have hd : ENNReal.ofReal (dens D δ τ u)
        = (∏ e : Link L, ∏ i ∈ range (j + 1), pE D δ ((uext u i e)⁻¹ * uext u (i + 1) e))
          / c ^ Fintype.card (Link L) := by
      have hn : ∀ i, 0 ≤ qf D δ (uext u i) (uext u (i + 1)) :=
        fun i => prod_nonneg fun e _ => (hK.pos δ hδ _).le
      unfold dens
      rw [ENNReal.ofReal_div_of_pos (pow_pos (hK.pos τ hτ0 1) _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i), ENNReal.ofReal_pow (hK.pos τ hτ0 1).le]
      congr 1
      rw [prod_comm]
      refine prod_congr rfl fun i _ => ?_
      unfold qf
      rw [ENNReal.ofReal_prod_of_nonneg fun e _ => (hK.pos δ hδ _).le]
      rfl
    rw [hd, hF]
    simp only [hx]
    simp only [div_eq_mul_inv]
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, ENNReal.inv_pow, mul_assoc]
  simp_rw [e1]
  have mp := mp_flip (α := Fin j) (β := Link L) (γ := G) (haarP G)
  have hG : Measurable fun w : Link L → Fin j → G => ∏ e, F e (w e) :=
    Finset.measurable_prod _ fun e _ => (hFm e).comp (measurable_pi_apply e)
  unfold μL
  rw [mp.lintegral_comp hG, lint_pi_prod _ F hFm]
  refine prod_congr rfl fun e _ => ?_
  rw [brE_eq_u hK hδ j (fun g => h e (Tu g))
    ((hh e).comp (mp_Tu (G := G) j).measurable)]
  have hgT : ∀ u : Fin j → G, Tu (gof u) = u := by
    intro u
    funext i
    have : ∀ k, k ≤ j → U (gof u) k = uext u k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk' : k < j := by omega
        simp only [U, dite_eq_left hk']
        rw [ih (by omega)]
        simp [gof]
    unfold Tu
    rw [this _ (by omega)]
    simp [uext]
  simp_rw [hgT]
  rw [hF]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (by
    exact ENNReal.inv_ne_top.2 (by rw [hc]; exact pE_ne_zero hK hτ0 1))]
  congr 2
  rw [hc, hτ]; push_cast; ring_nf

end

end UVLean.Eb
