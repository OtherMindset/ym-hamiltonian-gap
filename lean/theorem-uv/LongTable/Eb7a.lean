/- Job Eb7, part 1: the bridges as a product measure over links, and 7a (the sum of local terms). No `sorry`. -/
import LongTable.Eb5
import LongTable.Eb6c

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 MeasureTheory UVLean.Cluster UVLean.Signed
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G}

/-! ## the bridge of one link -/

/-- density of the bridge of one link -/
noncomputable def lw (D : Gauge G) (δ τ : ℝ) {j : ℕ} (v : Fin j → G) : ℝ≥0∞ :=
  (∏ i ∈ range (j + 1), pE D δ ((uext v i)⁻¹ * uext v (i + 1))) / pE D τ 1

/-- the bridge of one link -/
noncomputable def br1 (D : Gauge G) (δ τ : ℝ) (j : ℕ) : Measure (Fin j → G) :=
  (Measure.pi fun _ : Fin j => haarP G).withDensity (lw D δ τ)

theorem meas_lw (hK : KernelFacts D) {δ τ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    Measurable (lw D δ τ : (Fin j → G) → ℝ≥0∞) :=
  (Finset.measurable_prod _ fun i _ =>
    (meas_pE hK hδ).comp ((meas_uext i).inv.mul (meas_uext (i + 1)))).div_const _

theorem br1_prob (hK : KernelFacts D) {δ τ : ℝ} (hδ : 0 < δ) (j : ℕ) (hτ : τ = (j + 1 : ℕ) * δ) :
    IsProbabilityMeasure (br1 D δ τ j) := by
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hcast : ((j + 1 : ℕ) : ℝ) * δ = ((j : ℝ) + 1) * δ := by push_cast; ring
  refine ⟨?_⟩
  rw [br1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold lw
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const, bridge_mass hK hδ j]
  · rw [show ((j : ℝ) + 1) * δ = τ by rw [hτ, hcast]]
    exact ENNReal.mul_inv_cancel (pE_ne_zero hK hτ0 1) (pE_ne_top _ _)
  · exact Finset.measurable_prod _ fun i _ =>
      (meas_pE hK hδ).comp ((meas_uext i).inv.mul (meas_uext (i + 1)))

/-- `x e i = u i e` -/
def swapU {L j : ℕ} (x : Link L → (Fin j → G)) : Fin j → (Link L → G) := fun i e => x e i

theorem meas_swapU {L j : ℕ} : Measurable (swapU : (Link L → (Fin j → G)) → _) :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun e =>
    (measurable_pi_apply i).comp (measurable_pi_apply e)

/-- the law of the bridges, link by link -/
noncomputable def PB (D : Gauge G) (δ τ : ℝ) (j L : ℕ) [NeZero L] :
    Measure (Link L → (Fin j → G)) :=
  Measure.pi fun _ : Link L => br1 D δ τ j

/-- the measure with density `dens`, read link by link, is the product of the bridges -/
theorem map_dens (hK : KernelFacts D) {L : ℕ} [NeZero L] {j : ℕ} {δ τ : ℝ} (hδ : 0 < δ)
    (hτ : τ = (j + 1 : ℕ) * δ) :
    Measure.map (fun u : Fin j → (Link L → G) => fun e i => u i e)
      ((Measure.pi fun _ : Fin j => μL L G).withDensity fun u => ENNReal.ofReal (dens D δ τ u))
      = PB D δ τ j L := by
  have := br1_prob hK hδ j hτ
  have hflip : Measurable (fun u : Fin j → (Link L → G) => fun (e : Link L) (i : Fin j) => u i e) :=
    measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun i =>
      (measurable_pi_apply e).comp (measurable_pi_apply i)
  unfold PB
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply hflip hS, withDensity_apply _ (hflip hS),
    ← lintegral_indicator (hflip hS)]
  have h50 := s50c hK L j δ τ hδ hτ (fun e => (s e).indicator 1)
    (fun e => measurable_const.indicator (hs e))
  have e1 : ∀ u : Fin j → (Link L → G),
      ((fun u : Fin j → (Link L → G) => fun (e : Link L) (i : Fin j) => u i e) ⁻¹' Set.univ.pi s).indicator
          (fun u => ENNReal.ofReal (dens D δ τ u)) u
        = (∏ e, (s e).indicator (1 : (Fin j → G) → ℝ≥0∞) (fun i => u i e))
            * ENNReal.ofReal (dens D δ τ u) := by
    intro u
    classical
    by_cases h : ∀ e, (fun i => u i e) ∈ s e
    · rw [Set.indicator_of_mem (by simpa [Set.mem_univ_pi] using h),
        prod_eq_one fun e _ => by rw [Set.indicator_of_mem (h e)]; rfl, one_mul]
    · obtain ⟨e, he⟩ := not_forall.1 h
      rw [Set.indicator_of_notMem (by simpa [Set.mem_univ_pi] using h),
        prod_eq_zero (mem_univ e) (Set.indicator_of_notMem he _), zero_mul]
  simp_rw [e1]
  rw [h50]
  refine prod_congr rfl fun e _ => ?_
  have hm : Measurable fun g : Fin j → G => (s e).indicator (1 : (Fin j → G) → ℝ≥0∞) (Tu g) :=
    (measurable_const.indicator (hs e)).comp (mp_Tu j).measurable
  have hcast : ((j + 1 : ℕ) : ℝ) * δ = ((j : ℝ) + 1) * δ := by push_cast; ring
  rw [brE_eq_u hK hδ j _ hm, br1, withDensity_apply _ (hs e), ← lintegral_indicator (hs e),
    show pE D ((j + 1) * δ) 1 = pE D τ 1 by rw [hτ, hcast]]
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  simp only [div_eq_mul_inv]
  rw [← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (pE_ne_zero hK hτ0 1))]
  refine lintegral_congr fun u => ?_
  have eT : Tu (gof u) = u := Tu_gofv u
  rw [eT]
  by_cases h : u ∈ s e
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; simp [lw, div_eq_mul_inv]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp

/-- expectation under the bridges, as an integral over the product -/
theorem integral_PB (hK : KernelFacts D) {L : ℕ} [NeZero L] {j : ℕ} {δ τ : ℝ} (hδ : 0 < δ)
    (hτ : τ = (j + 1 : ℕ) * δ) (g : (Link L → (Fin j → G)) → ℝ) (hg : Measurable g) :
    ∫ x, g x ∂(PB D δ τ j L)
      = ∫ u, g (fun e i => u i e) * dens D δ τ u ∂(Measure.pi fun _ : Fin j => μL L G) := by
  have hflip : Measurable (fun u : Fin j → (Link L → G) => fun (e : Link L) (i : Fin j) => u i e) :=
    measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun i =>
      (measurable_pi_apply e).comp (measurable_pi_apply i)
  have hd := meas_dens (L := L) hK hδ (τ := τ) (j := j)
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hdn : ∀ u : Fin j → (Link L → G), 0 ≤ dens D δ τ u := fun u =>
    div_nonneg (prod_nonneg fun i _ => prod_nonneg fun e _ => (hK.pos δ hδ _).le)
      (pow_pos (hK.pos τ hτ0 1) _).le
  rw [← map_dens hK hδ hτ, integral_map hflip.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hdn u)]
  ring

theorem integrable_PB (hK : KernelFacts D) {L : ℕ} [NeZero L] {j : ℕ} {δ τ : ℝ} (hδ : 0 < δ)
    (hτ : τ = (j + 1 : ℕ) * δ) (g : (Link L → (Fin j → G)) → ℝ) (hg : Measurable g)
    (h : Integrable (fun u => g (fun e i => u i e) * dens D δ τ u)
      (Measure.pi fun _ : Fin j => μL L G)) : Integrable g (PB D δ τ j L) := by
  have hflip : Measurable (fun u : Fin j → (Link L → G) => fun (e : Link L) (i : Fin j) => u i e) :=
    measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun i =>
      (measurable_pi_apply e).comp (measurable_pi_apply i)
  have hd := meas_dens (L := L) hK hδ (τ := τ) (j := j)
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hdn : ∀ u : Fin j → (Link L → G), 0 ≤ dens D δ τ u := fun u =>
    div_nonneg (prod_nonneg fun i _ => prod_nonneg fun e _ => (hK.pos δ hδ _).le)
      (pow_pos (hK.pos τ hτ0 1) _).le
  rw [← map_dens hK hδ hτ, integrable_map_measure hg.aestronglyMeasurable hflip.aemeasurable,
    integrable_withDensity_iff hd.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Function.comp, ENNReal.toReal_ofReal (hdn u)]

end

/-! ## the geometry of the torus -/

section
variable {L : ℕ} [NeZero L]

theorem mem_plaqOf_of (e : Link L) (p : Sites L) (h : e ∈ linksOf (a := L) (b := L) p) :
    p ∈ plaqOf (a := L) (b := L) e := by
  simp only [linksOf, mem_insert, mem_singleton] at h
  unfold plaqOf
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem card_plaqOf_le (e : Link L) : (plaqOf (a := L) (b := L) e).card ≤ 2 := by
  unfold plaqOf
  split <;> exact card_le_two

theorem geom_torus : Geom (I := Link L) (P := Sites L) (linksOf (a := L) (b := L)) := by
  refine ⟨fun e => ?_, fun p => ?_⟩
  · refine (card_le_card fun p hp => ?_).trans (card_plaqOf_le e)
    simp only [mem_filter] at hp
    have h := hp.2
    refine mem_plaqOf_of e p ?_
    simp only [linksOf, mem_insert, mem_singleton] at h ⊢
    exact h
  · have hsub : Nb (padj (linksOf (a := L) (b := L))) p
        ⊆ (linksOf (a := L) (b := L) p).biUnion fun e => (plaqOf (a := L) (b := L) e).erase p := by
      intro q hq
      have h : padj (linksOf (a := L) (b := L)) p q := by simpa [Nb] using hq
      obtain ⟨e, hp, hq'⟩ := not_disjoint_iff.1 h.2
      exact mem_biUnion.2 ⟨e, hp, mem_erase.2 ⟨h.1.symm, mem_plaqOf_of e q hq'⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have h1 : ∀ e ∈ linksOf (a := L) (b := L) p, ((plaqOf (a := L) (b := L) e).erase p).card ≤ 1 := by
      intro e he
      have hm := mem_plaqOf_of e p he
      rw [card_erase_of_mem hm]
      have := card_plaqOf_le e
      omega
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, smul_eq_mul, mul_one]
    unfold linksOf
    exact card_le_four

/-- the square box of plaquettes of radius `k` around `p` -/
def boxP (p : Sites L) (k : ℕ) : Finset (Sites L) :=
  ((range (2 * k + 1)) ×ˢ (range (2 * k + 1))).image fun m =>
    (p.1 + (m.1 : ZMod L) - (k : ZMod L), p.2 + (m.2 : ZMod L) - (k : ZMod L))

theorem mem_boxP (p q : Sites L) (k : ℕ) : q ∈ boxP p k ↔
    ∃ m n : ℕ, m ≤ 2 * k ∧ n ≤ 2 * k ∧ q = (p.1 + (m : ZMod L) - k, p.2 + (n : ZMod L) - k) := by
  unfold boxP
  simp only [mem_image, mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨m, n, ⟨hm, hn⟩, rfl⟩
    exact ⟨m, n, by omega, by omega, rfl⟩
  · rintro ⟨m, n, hm, hn, rfl⟩
    exact ⟨m, n, ⟨by omega, by omega⟩, rfl⟩

theorem self_mem_boxP (p : Sites L) (k : ℕ) : p ∈ boxP p k :=
  (mem_boxP p p k).2 ⟨k, k, by omega, by omega, by ext <;> simp⟩

/-- neighbours differ by at most one in each coordinate -/
theorem padj_step (p q : Sites L) (h : padj (linksOf (a := L) (b := L)) p q) :
    (q.1 = p.1 - 1 ∨ q.1 = p.1 ∨ q.1 = p.1 + 1) ∧ (q.2 = p.2 - 1 ∨ q.2 = p.2 ∨ q.2 = p.2 + 1) := by
  obtain ⟨e, hp, hq⟩ := not_disjoint_iff.1 h.2
  have h1 := mem_plaqOf_of e p hp
  have h2 := mem_plaqOf_of e q hq
  unfold plaqOf at h1 h2
  split at h1 <;> rename_i h0
  · rw [if_pos h0] at h2
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [e1]
  · rw [if_neg h0] at h2
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [e0]

theorem reach_box (p q : Sites L) (k : ℕ) (h : Reach (padj (linksOf (a := L) (b := L))) k p q) :
    ∃ x y : ℤ, |x| ≤ k ∧ |y| ≤ k ∧ q = (p.1 + (x : ZMod L), p.2 + (y : ZMod L)) := by
  induction k generalizing q with
  | zero =>
    have : q = p := h
    exact ⟨0, 0, by simp, by simp, by subst this; simp⟩
  | succ k ih =>
    rcases h with h | ⟨r, hr, ha⟩
    · obtain ⟨x, y, hx, hy, e⟩ := ih q h
      exact ⟨x, y, by push_cast; omega, by push_cast; omega, e⟩
    · obtain ⟨x, y, hx, hy, e⟩ := ih r hr
      obtain ⟨s1, s2⟩ := padj_step r q ha
      have H : ∀ (c d w : ZMod L) (z : ℤ), |z| ≤ k → d = w + (z : ZMod L) →
          (c = d - 1 ∨ c = d ∨ c = d + 1) → ∃ z' : ℤ, |z'| ≤ (k + 1 : ℕ) ∧ c = w + (z' : ZMod L) := by
        intro c d w z hz hd hc
        rcases hc with h | h | h
        · exact ⟨z - 1, by rw [abs_le] at hz ⊢; push_cast; omega, by rw [h, hd]; push_cast; ring⟩
        · exact ⟨z, by rw [abs_le] at hz ⊢; push_cast; omega, by rw [h, hd]⟩
        · exact ⟨z + 1, by rw [abs_le] at hz ⊢; push_cast; omega, by rw [h, hd]; push_cast; ring⟩
      obtain ⟨x', hx', e1'⟩ := H q.1 r.1 p.1 x hx (by rw [e]) s1
      obtain ⟨y', hy', e2'⟩ := H q.2 r.2 p.2 y hy (by rw [e]) s2
      exact ⟨x', y', hx', hy', Prod.ext e1' e2'⟩

theorem agree_box (p : Sites L) (k : ℕ) :
    Agree (padj (linksOf (a := L) (b := L))) k p univ (boxP p k) := by
  intro q hq
  refine ⟨fun _ => ?_, fun _ => mem_univ _⟩
  obtain ⟨x, y, hx, hy, e⟩ := reach_box p q k hq
  rw [abs_le] at hx hy
  refine (mem_boxP p q k).2 ⟨(x + k).toNat, (y + k).toNat, by omega, by omega, ?_⟩
  have hc : ∀ z : ℤ, -(k : ℤ) ≤ z → (((z + k).toNat : ℕ) : ZMod L) = (z : ZMod L) + (k : ZMod L) := by
    intro z hz
    have : (((z + k).toNat : ℕ) : ℤ) = z + k := Int.toNat_of_nonneg (by omega)
    have h := congrArg (fun w : ℤ => (w : ZMod L)) this
    push_cast at h
    exact h
  rw [e, hc x hx.1, hc y hy.1]
  ext <;> push_cast <;> ring

end

/-! ## 7a: the sum of local terms -/

section
open scoped Classical
variable {I P : Type} [Fintype I] [Fintype P]
variable {α : I → Type} [∀ i, MeasurableSpace (α i)]
variable (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (ℓ : P → Finset I)

theorem TE_congr {f f' : P → (∀ i, α i) → ℝ} {p : P} {S : Finset P} (hp : p ∈ S)
    (h : ∀ q ∈ S, f q = f' q) (s : ℝ) : TE μ f p S s = TE μ f' p S s := by
  unfold TE ZE
  rw [h p hp]
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [prod_congr rfl fun q hq => by rw [h q (mem_of_mem_erase hq)]]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce
    exact prod_congr rfl fun q hq => by rw [h q hq]

/-- `T_{p,S}` is integrable in `s` on `[0,1]` -/
theorem TE_intble {f : P → (∀ i, α i) → ℝ} {u : ℝ} (hG : Geom ℓ) (hf : LinkFam μ ℓ f u)
    (hu : u ≤ 1 / 2 ^ 14) {p : P} {S : Finset P} (hp : p ∈ S) :
    IntervalIntegrable (fun s => TE μ f p S s) volume 0 1 := by
  set N : ℝ → ℝ := fun s => ∑ A ∈ (S.erase p).powerset, s ^ A.card * wt μ f (insert p A) with hN
  set Y : ℝ → ℝ := fun s => ∑ A ∈ S.powerset, s ^ A.card * wt μ f A with hY
  have eN : ∀ s, (∫ x, f p x * ∏ q ∈ S.erase p, (1 + s * f q x) ∂(Measure.pi μ)) = N s := by
    intro s
    have e : ∀ x, f p x * ∏ q ∈ S.erase p, (1 + s * f q x)
        = ∑ A ∈ (S.erase p).powerset, s ^ A.card * ∏ q ∈ insert p A, f q x := by
      intro x
      rw [Finset.prod_one_add, mul_sum]
      refine sum_congr rfl fun A hA => ?_
      have hpA : p ∉ A := fun h => (mem_erase.1 (mem_powerset.1 hA h)).1 rfl
      rw [prod_insert hpA, prod_mul_distrib, prod_const]
      ring
    simp_rw [e]
    rw [integral_finsetSum _ fun A _ => (integrable_prod_fam μ ℓ hG hf _).const_mul _]
    exact sum_congr rfl fun A _ => by rw [integral_const_mul]; rfl
  have eY : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ZE μ (fun q x => s * f q x) S = Y s ∧ 0 < Y s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h1 := ZE_smul μ ℓ hG hf hs.1 hs.2 S
    have h2 := ZE_pos μ ℓ hG (fam_smul μ ℓ hf hs.1 hs.2) hu S
    refine ⟨h1, ?_⟩
    show 0 < ∑ A ∈ S.powerset, s ^ A.card * wt μ f A
    rw [← h1]; exact h2
  have hNc : Continuous N := continuous_finsetSum _ fun A _ => (continuous_pow _).mul continuous_const
  have hYc : Continuous Y := continuous_finsetSum _ fun A _ => (continuous_pow _).mul continuous_const
  have : ContinuousOn (fun s => N s / Y s) (Set.uIcc 0 1) :=
    hNc.continuousOn.div hYc.continuousOn fun s hs => (eY s hs).2.ne'
  refine (this.congr fun s hs => ?_).intervalIntegrable
  unfold TE
  rw [eN, (eY s hs).1]

/-- **7a**, abstract form: `log E ∏ (1+f)` is the sum of the local terms up to `#P · 2^{-k}` -/
theorem log_local {f : P → (∀ i, α i) → ℝ} {u : ℝ} (hG : Geom ℓ) (hf : LinkFam μ ℓ f u)
    (hu : u ≤ 1 / 2 ^ 14) (k : ℕ) (B : P → Finset P) (hB : ∀ p, p ∈ B p)
    (hA : ∀ p, Agree (padj ℓ) k p univ (B p)) :
    |Real.log (ZE μ f univ) - ∑ p, ∫ s in (0 : ℝ)..1, TE μ f p (B p) s|
      ≤ Fintype.card P * (1 / 2) ^ k := by
  rw [log_ZE μ ℓ hG hf hu univ, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ p, |(∫ s in (0 : ℝ)..1, TE μ f p univ s) - ∫ s in (0 : ℝ)..1, TE μ f p (B p) s|
      ≤ (1 / 2) ^ k := by
    intro p
    rw [← intervalIntegral.integral_sub (TE_intble μ ℓ hG hf hu (mem_univ p))
      (TE_intble μ ℓ hG hf hu (hB p))]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (1 / 2) ^ k) (f := fun s => TE μ f p univ s - TE μ f p (B p) s) fun s hs => by
        rw [Set.uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs]
        exact TE_decay μ ℓ hG hf hu hs.1.le hs.2 k (mem_univ p) (hB p) (hA p)
    simpa using this
  refine (sum_le_sum fun p _ => this p).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ]

end

end UVLean.Eb
