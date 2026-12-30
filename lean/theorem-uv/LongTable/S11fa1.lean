/- Reply 27 §3 fact 3 (part 1): the Gaussian law of `sumFib` on boxes of fibres. No `sorry`. -/
import LongTable.S11v3
import LongTable.S11u6
import LongTable.S11u1

open MeasureTheory Module Real ProbabilityTheory

namespace UVLean
namespace Gauss

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι] (own : α → ι)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure]

theorem gw_sumFib (a : ∀ c, ({x // own x = c} → V) → ℝ) (x : α → V) :
    gw (sumFib own a) x = ∏ c, gw (a c) (fun f : {x // own x = c} => x f.1) := by
  simp only [gw, sumFib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Real.exp_sum]

/-- the integral of `∏_c ψ_c(x|fibre c) · gw/Z` -/
theorem Eav_fibre_prod (a : ∀ c, ({x // own x = c} → V) → ℝ) (ψ : ∀ c, ({x // own x = c} → V) → ℝ) :
    Eav (Measure.pi fun _ : α => μ) (sumFib own a) (fun x => ∏ c, ψ c (fun f => x f.1)) =
      ∏ c, Eav (Measure.pi fun _ : {x // own x = c} => μ) (a c) (ψ c) := by
  unfold Eav
  have hZ := Zg_sumFib own μ a
  have h : ∀ x : α → V, (∏ c, ψ c (fun f => x f.1)) * (gw (sumFib own a) x / Zg (Measure.pi fun _ : α => μ) (sumFib own a)) =
      ∏ c, (ψ c (fun f => x f.1) * (gw (a c) (fun f => x f.1) / Zg (Measure.pi fun _ : {x // own x = c} => μ) (a c))) := by
    intro x
    rw [hZ, gw_sumFib, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  simp_rw [h]
  exact integral_fibre_prod own μ (fun c y => ψ c y * (gw (a c) y / Zg (Measure.pi fun _ : {x // own x = c} => μ) (a c)))


theorem Eav_one' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (ν : Measure E) [ν.IsAddHaarMeasure] {a : E → ℝ} (h : PD a) :
    Eav ν a (fun _ => 1) = 1 := by
  unfold Eav
  simpa using (normalised ν h).2

variable [DecidableEq α]

noncomputable def updS (c : ι) (s : Set ({y // own y = c} → V)) : ∀ c', Set ({y // own y = c'} → V) :=
  Function.update (fun c' => (Set.univ : Set ({y // own y = c'} → V))) c s

theorem updS_ne {c c' : ι} (s : Set ({y // own y = c} → V)) (h : c' ≠ c) : updS own c s c' = Set.univ := by
  unfold updS; rw [Function.update_of_ne h]

theorem updS_eq (c : ι) (s : Set ({y // own y = c} → V)) : updS own c s c = s := by
  unfold updS; simp

theorem iIndep_fibres (a : ∀ c, ({x // own x = c} → V) → ℝ) (hPD : PD (sumFib own a))
    (hPDc : ∀ c, PD (a c)) :
    iIndepFun (fun (c : ι) (x : α → V) => fun f : {y // own y = c} => x f.1)
      (gam (Measure.pi fun _ : α => μ) (sumFib own a)) := by
  have := gam_prob (Measure.pi fun _ : α => μ) hPD
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hS
  set γ := gam (Measure.pi fun _ : α => μ) (sumFib own a) with hγ
  have hX : ∀ c, Measurable (fun (x : α → V) => fun f : {y // own y = c} => x f.1) :=
    fun c => measurable_pi_iff.2 fun f => measurable_pi_apply f.1
  -- the real measure of a box
  have key : ∀ (ψ : ∀ c, Set ({y // own y = c} → V)), (∀ c, MeasurableSet (ψ c)) →
      γ.real (⋂ c, (fun x : α → V => fun f : {y // own y = c} => x f.1) ⁻¹' ψ c) =
        ∏ c, Eav (Measure.pi fun _ : {x // own x = c} => μ) (a c) ((ψ c).indicator fun _ => 1) := by
    intro ψ hψ
    have hm : MeasurableSet (⋂ c, (fun x : α → V => fun f : {y // own y = c} => x f.1) ⁻¹' ψ c) :=
      MeasurableSet.iInter fun c => hX c (hψ c)
    have e1 : γ.real (⋂ c, (fun x : α → V => fun f : {y // own y = c} => x f.1) ⁻¹' ψ c) =
        ∫ x, (⋂ c, (fun x : α → V => fun f : {y // own y = c} => x f.1) ⁻¹' ψ c).indicator (fun _ => (1 : ℝ)) x ∂γ :=
      (integral_indicator_one hm).symm
    rw [e1, hγ, gam_integral _ hPD]
    have e2 : (⋂ c, (fun x : α → V => fun f : {y // own y = c} => x f.1) ⁻¹' ψ c).indicator (fun _ => (1 : ℝ)) =
        fun x => ∏ c, (ψ c).indicator (fun _ => (1 : ℝ)) (fun f : {y // own y = c} => x f.1) := by
      funext x
      by_cases hx : ∀ c, (fun f : {y // own y = c} => x f.1) ∈ ψ c
      · rw [Set.indicator_of_mem (by simpa [Set.mem_iInter] using hx)]
        exact (Finset.prod_eq_one fun c _ => Set.indicator_of_mem (hx c) _).symm
      · push Not at hx
        obtain ⟨c0, hc0⟩ := hx
        rw [Set.indicator_of_notMem (by simpa [Set.mem_iInter] using ⟨c0, hc0⟩)]
        exact (Finset.prod_eq_zero (Finset.mem_univ c0) (Set.indicator_of_notMem hc0 _)).symm
    rw [e2]
    exact Eav_fibre_prod own μ a (fun c => (ψ c).indicator fun _ => 1)
  have key1 : ∀ (c : ι) (s : Set ({y // own y = c} → V)), MeasurableSet s →
      γ.real ((fun x : α → V => fun f : {y // own y = c} => x f.1) ⁻¹' s) =
        Eav (Measure.pi fun _ : {x // own x = c} => μ) (a c) (s.indicator fun _ => 1) := by
    intro c s hs
    have h1 := key (updS own c s) (fun c' => by
      by_cases h : c' = c
      · subst h; simpa [updS_eq] using hs
      · simp [updS_ne own s h, updS_eq])
    have e3 : (⋂ c', (fun x : α → V => fun f : {y // own y = c'} => x f.1) ⁻¹' updS own c s c') =
        (fun x : α → V => fun f : {y // own y = c} => x f.1) ⁻¹' s := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h; simpa [updS_eq] using h c
      · intro h c'
        by_cases hc : c' = c
        · subst hc; simpa [updS_eq] using h
        · simp [updS_ne own s hc]
    rw [e3] at h1
    rw [h1, Finset.prod_eq_single c]
    · rw [updS_eq]
    · intro c' _ hc'
      rw [updS_ne own s hc']
      simpa using Eav_one' _ (hPDc c')
    · simp
  have hmeas : ∀ c, ∀ s, MeasurableSet s → MeasurableSet ((fun x : α → V => fun f : {y // own y = c} => x f.1) ⁻¹' s) :=
    fun c s hs => hX c hs
  have e4 : γ (⋂ i ∈ S, (fun x : α → V => fun f : {y // own y = i} => x f.1) ⁻¹' sets i) =
      ∏ i ∈ S, γ ((fun x : α → V => fun f : {y // own y = i} => x f.1) ⁻¹' sets i) := by
    have fin1 : ∀ T : Set (α → V), γ T ≠ ⊤ := fun T => measure_ne_top _ _
    have hm : MeasurableSet (⋂ i ∈ S, (fun x : α → V => fun f : {y // own y = i} => x f.1) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi => hX i (hS i hi)
    refine (ENNReal.toReal_eq_toReal_iff' (fin1 _) (ENNReal.prod_ne_top fun i _ => fin1 _)).1 ?_
    rw [ENNReal.toReal_prod]
    have h2 := key (fun c => if c ∈ S then sets c else Set.univ) (fun c => by
      by_cases h : c ∈ S
      · simpa [h] using hS c h
      · simp [h])
    have e5 : (⋂ c, (fun x : α → V => fun f : {y // own y = c} => x f.1) ⁻¹' (if c ∈ S then sets c else Set.univ)) =
        ⋂ i ∈ S, (fun x : α → V => fun f : {y // own y = i} => x f.1) ⁻¹' sets i := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h i hi; simpa [hi] using h i
      · intro h c; by_cases hc : c ∈ S
        · simpa [hc] using h c hc
        · simp [hc]
    rw [e5] at h2
    have h3 : ∀ i ∈ S, (γ ((fun x : α → V => fun f : {y // own y = i} => x f.1) ⁻¹' sets i)).toReal =
        Eav (Measure.pi fun _ : {x // own x = i} => μ) (a i) ((sets i).indicator fun _ => 1) :=
      fun i hi => key1 i (sets i) (hS i hi)
    rw [Finset.prod_congr rfl h3]
    rw [measureReal_def] at h2
    rw [h2]
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [hi]
    · intro c _ hc
      simpa [hc] using Eav_one' _ (hPDc c)
  exact e4


/-- extension by zero of a tuple of fibre vectors indexed by `A` -/
def extA (A : Finset ι) (y : ∀ c : A, ({x // own x = c.1} → V)) : α → V :=
  fun a => if h : own a ∈ A then y ⟨own a, h⟩ ⟨a, rfl⟩ else 0

theorem measurable_extA (A : Finset ι) : Measurable (extA own A (V := V)) := by
  refine measurable_pi_iff.2 fun a => ?_
  unfold extA
  by_cases h : own a ∈ A
  · simp only [h, dite_true]
    exact (measurable_pi_apply _).comp (measurable_pi_apply (⟨own a, h⟩ : A))
  · simp only [h, dite_false]; exact measurable_const

theorem Eav_mul_indep (a : ∀ c, ({x // own x = c} → V) → ℝ) (hPD : PD (sumFib own a))
    (hPDc : ∀ c, PD (a c)) (A B : Finset ι) (hAB : Disjoint A B) (f h : (α → V) → ℝ)
    (hf : Measurable f) (hh : Measurable h) (Cf Ch : ℝ) (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch)
    (hfA : ∀ x x', (∀ a, own a ∈ A → x a = x' a) → f x = f x')
    (hhB : ∀ x x', (∀ a, own a ∈ B → x a = x' a) → h x = h x') :
    Eav (Measure.pi fun _ : α => μ) (sumFib own a) (fun x => f x * h x) =
      Eav (Measure.pi fun _ : α => μ) (sumFib own a) f * Eav (Measure.pi fun _ : α => μ) (sumFib own a) h := by
  have := gam_prob (Measure.pi fun _ : α => μ) hPD
  set γ := gam (Measure.pi fun _ : α => μ) (sumFib own a) with hγ
  have hX : ∀ c, Measurable (fun (x : α → V) => fun f : {y // own y = c} => x f.1) :=
    fun c => measurable_pi_iff.2 fun f => measurable_pi_apply f.1
  have hind := (iIndep_fibres own μ a hPD hPDc).indepFun_finset A B hAB hX
  set ρA : (α → V) → ∀ c : A, ({x // own x = c.1} → V) := fun x c f => x f.1 with hρA
  set ρB : (α → V) → ∀ c : B, ({x // own x = c.1} → V) := fun x c f => x f.1 with hρB
  have hfe : ∀ x, f x = (fun y => f (extA own A y)) (ρA x) := fun x => by
    refine hfA _ _ fun a' ha' => ?_
    simp [extA, ρA, ha']
  have hhe : ∀ x, h x = (fun y => h (extA own B y)) (ρB x) := fun x => by
    refine hhB _ _ fun a' ha' => ?_
    simp [extA, ρB, ha']
  have hI : IndepFun (fun x => f x) (fun x => h x) γ := by
    have h1 := hind.comp (φ := fun y => f (extA own A y)) (ψ := fun y => h (extA own B y))
      (hf.comp (measurable_extA own A)) (hh.comp (measurable_extA own B))
    have e1 : (fun x => f x) = (fun y => f (extA own A y)) ∘ ρA := funext hfe
    have e2 : (fun x => h x) = (fun y => h (extA own B y)) ∘ ρB := funext hhe
    rw [e1, e2]; exact h1
  have hfi : AEStronglyMeasurable f γ := hf.aestronglyMeasurable
  have hhi : AEStronglyMeasurable h γ := hh.aestronglyMeasurable
  have := hI.integral_mul_eq_mul_integral hfi hhi
  simp only [Pi.mul_apply] at this
  rw [← gam_integral _ hPD, ← gam_integral _ hPD, ← gam_integral _ hPD]
  exact this

end Gauss
end UVLean
