/- Reply 28, F1 (abstract part): a family `t_c` of measurable functions, each depending only on the fibres over a set
`Bl c` of cells, is `IndepAdj` for the Gaussian law `gam a` as soon as bounded measurable functions of fibres over
disjoint sets of cells are uncorrelated (the `Eav_sForm_indep` statement) and `Bl a`, `Bl b` are disjoint for
non-adjacent `a`, `b`.  No `sorry`. -/
import LongTable.S11fa4
import LongTable.S9e8

open scoped Classical
open MeasureTheory ProbabilityTheory Finset

namespace UVLean
namespace Gauss

variable {ι Λ V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V]
  (μ0 : Measure (ι → V)) [μ0.IsAddHaarMeasure]

/-- `f` depends only on the coordinates owned by cells in `A` -/
def DepOn (own : ι → Λ) (A : Finset Λ) (f : (ι → V) → ℝ) : Prop :=
  ∀ ζ ζ' : ι → V, (∀ e, own e ∈ A → ζ e = ζ' e) → f ζ = f ζ'

theorem indepAdj_gam (own : ι → Λ) {a : (ι → V) → ℝ} (hPD : PD a)
    (hEind : ∀ A B : Finset Λ, Disjoint A B → ∀ f h : (ι → V) → ℝ, Measurable f → Measurable h →
      ∀ Cf Ch : ℝ, (∀ x, |f x| ≤ Cf) → (∀ x, |h x| ≤ Ch) → DepOn own A f → DepOn own B h →
      Eav μ0 a (fun ζ => f ζ * h ζ) = Eav μ0 a f * Eav μ0 a h)
    (t : Λ → (ι → V) → ℝ) (htm : ∀ c, Measurable (t c)) (Bl : Λ → Finset Λ)
    (hloc : ∀ c, DepOn own (Bl c) (t c))
    (adj : Λ → Λ → Prop) (hadj : ∀ a b, a ≠ b → ¬ adj a b → Disjoint (Bl a) (Bl b)) :
    Cluster.IndepAdj adj (gam μ0 a) t := by
  haveI := gam_prob μ0 hPD
  intro A B hAB hna
  have hdis : Disjoint (A.biUnion Bl) (B.biUnion Bl) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨a', ha', hx1⟩ := Finset.mem_biUnion.1 hxA
    obtain ⟨b', hb', hx2⟩ := Finset.mem_biUnion.1 hxB
    have hne : a' ≠ b' := fun e => (Finset.disjoint_left.1 hAB ha') (e ▸ hb')
    exact Finset.disjoint_left.1 (hadj a' b' hne (hna a' ha' b' hb')) hx1 hx2
  have mf : Measurable (fun ω (a' : A) => t a' ω) := measurable_pi_iff.2 fun a' => htm a'
  have mg : Measurable (fun ω (b' : B) => t b' ω) := measurable_pi_iff.2 fun b' => htm b'
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro S T hS hT
  set f : (ι → V) → ℝ := (((fun ω (a' : A) => t a' ω) ⁻¹' S)).indicator (fun _ => (1 : ℝ)) with hf
  set h : (ι → V) → ℝ := (((fun ω (b' : B) => t b' ω) ⁻¹' T)).indicator (fun _ => (1 : ℝ)) with hh
  have hfm : Measurable f := measurable_const.indicator (mf hS)
  have hhm : Measurable h := measurable_const.indicator (mg hT)
  have hfb : ∀ x, |f x| ≤ 1 := fun x => by
    simp only [hf, Set.indicator]; split_ifs <;> simp
  have hhb : ∀ x, |h x| ≤ 1 := fun x => by
    simp only [hh, Set.indicator]; split_ifs <;> simp
  have hfd : DepOn own (A.biUnion Bl) f := by
    intro ζ ζ' hz
    have : (fun a' : A => t a' ζ) = fun a' : A => t a' ζ' := by
      funext a'
      exact hloc a' ζ ζ' (fun e he => hz e (Finset.mem_biUnion.2 ⟨a', a'.2, he⟩))
    simp only [hf, Set.indicator, Set.mem_preimage, this]
  have hhd : DepOn own (B.biUnion Bl) h := by
    intro ζ ζ' hz
    have : (fun b' : B => t b' ζ) = fun b' : B => t b' ζ' := by
      funext b'
      exact hloc b' ζ ζ' (fun e he => hz e (Finset.mem_biUnion.2 ⟨b', b'.2, he⟩))
    simp only [hh, Set.indicator, Set.mem_preimage, this]
  have key := hEind _ _ hdis f h hfm hhm 1 1 hfb hhb hfd hhd
  have e1 : ∀ (u : Set (ι → V)) (hu : MeasurableSet u),
      Eav μ0 a (u.indicator (fun _ => (1 : ℝ))) = ((gam μ0 a) u).toReal := by
    intro u hu
    rw [← gam_integral μ0 hPD, integral_indicator_const _ hu]
    simp [Measure.real]
  have e2 : (fun ζ => f ζ * h ζ) =
      ((((fun ω (a' : A) => t a' ω) ⁻¹' S) ∩ ((fun ω (b' : B) => t b' ω) ⁻¹' T))).indicator (fun _ => (1 : ℝ)) := by
    funext ζ
    simp only [hf, hh, Set.indicator, Set.mem_inter_iff]
    by_cases h1 : ζ ∈ ((fun ω (a' : A) => t a' ω) ⁻¹' S) <;> by_cases h2 : ζ ∈ ((fun ω (b' : B) => t b' ω) ⁻¹' T) <;>
      simp [h1, h2]
  rw [e2, e1 _ ((mf hS).inter (mg hT)), hf, hh, e1 _ (mf hS), e1 _ (mg hT)] at key
  have hfin : ∀ u, (gam μ0 a) u ≠ ⊤ := fun u => measure_ne_top _ _
  rw [← ENNReal.toReal_mul] at key
  exact (ENNReal.toReal_eq_toReal_iff' (hfin _) (ENNReal.mul_ne_top (hfin _) (hfin _))).1 key

end Gauss
end UVLean
