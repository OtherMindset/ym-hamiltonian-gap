/- Job Eb9, part 10: measurability of the cube functional. No `sorry`. -/
import LongTable.Eb9i

open Finset Filter Topology UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Cluster UVLean.Signed UVLean.Chain

theorem adMeas_U1 : AdMeas lieU1 := by
  have e : (fun p : Circle × lieU1.𝔤 => lieU1.Ad p.1 p.2) = fun p => p.2 := rfl
  unfold AdMeas
  rw [e]
  exact measurable_snd

theorem adMeas_SU2 : AdMeas lieSU2 := by
  have c : Continuous fun p : S3 × lieSU2.𝔤 => lieSU2.Ad p.1 p.2 := by
    refine Continuous.subtype_mk (f := fun p : S3 × LieSU2.P =>
      SU2k.cj p.1 (p.2 : Quaternion ℝ)) ?_ _
    unfold SU2k.cj
    have v : Continuous fun p : S3 × LieSU2.P => S3.val p.1 := S3.continuous_val.comp continuous_fst
    exact (v.mul (continuous_subtype_val.comp continuous_snd)).mul (continuous_star.comp v)
  exact c.measurable

/-- the interpolated cluster term is measurable in a parameter -/
theorem m_locG {P I : Type} [Fintype P] [Fintype I] {α : I → Type} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {Z : Type} [MeasurableSpace Z]
    (f : Z → P → (∀ i, α i) → ℝ) (hm : ∀ q, Measurable fun y : Z × (∀ i, α i) => f y.1 q y.2)
    (p : P) (S : Finset P) :
    Measurable fun z => ∫ t in (0 : ℝ)..1, TE μ (f z) p S t := by
  classical
  have mpf : ∀ q, Measurable fun y : (Z × ℝ) × (∀ i, α i) => f y.1.1 q y.2 := fun q =>
    (hm q).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have mprod : ∀ T : Finset P, Measurable fun y : (Z × ℝ) × (∀ i, α i) =>
      ∏ q ∈ T, (1 + y.1.2 * f y.1.1 q y.2) := fun T =>
    Finset.measurable_prod _ fun q _ =>
      ((measurable_snd.comp measurable_fst).mul (mpf q)).const_add 1
  have mTE : Measurable fun zt : Z × ℝ => TE μ (f zt.1) p S zt.2 := by
    unfold TE ZE
    refine Measurable.div ?_ ?_
    · exact (StronglyMeasurable.integral_prod_right' (ν := Measure.pi μ)
        ((mpf p).mul (mprod _)).stronglyMeasurable).measurable
    · exact (StronglyMeasurable.integral_prod_right' (ν := Measure.pi μ)
        (mprod _).stronglyMeasurable).measurable
  have e : ∀ z, ∫ t in (0 : ℝ)..1, TE μ (f z) p S t
      = ∫ t in Set.Ioc (0 : ℝ) 1, TE μ (f z) p S t := fun z =>
    intervalIntegral.integral_of_le zero_le_one
  simp only [e]
  exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))
    mTE.stronglyMeasurable).measurable

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G) {L : ℕ} [NeZero L]
variable {Z : Type} [MeasurableSpace Z] {U : Z → Link L → G} {θ : Z → EE L L Lg.𝔤}
  {F : Z → FF L L Lg.𝔤}

theorem m_seg2 (hU : Measurable U) (x : Sites L) (μ : Fin 2) (k : ℤ) :
    Measurable fun z => seg2 (U z) x μ k := by
  have u : ∀ l, Measurable fun z => U z l := fun l => (measurable_pi_apply l).comp hU
  have lp : ∀ (g : ℕ → Z → G), (∀ j, Measurable (g j)) → ∀ n,
      Measurable fun z => ((List.range n).map fun j => g j z).prod := by
    intro g hg n
    induction n with
    | zero => simp only [List.range_zero, List.map_nil, List.prod_nil]; exact measurable_const
    | succ n ih =>
      simp only [List.prod_range_succ]
      exact ih.mul (hg n)
  unfold seg2
  split
  · exact lp (fun j z => U z (x + j • eμ μ, μ)) (fun j => u _) _
  · exact lp (fun j z => (U z (x - (j + 1) • eμ μ, μ))⁻¹) (fun j => (u _).inv) _

theorem m_T2 (hU : Measurable U) (x : Sites L) (d : Z2) : Measurable fun z => T2 (U z) x d := by
  have r : ∀ x d, Measurable fun z => raw2 (U z) x d := fun x d =>
    (m_seg2 hU _ _ _).mul (m_seg2 hU _ _ _)
  unfold T2
  split
  · exact r _ _
  · exact (r _ _).inv

theorem m_eps (hA : AdMeas Lg) (hU : Measurable U) (hθ : ∀ l, Measurable fun z => θ z l)
    (hF : ∀ p, Measurable fun z => F z p) (S n : ℕ) (κ : ℝ) (p : Sites L) :
    Measurable fun z => eps Lg (U z) S n κ (θ z) (F z) p := by
  have mw := fun i l => m_w Lg hA hU hθ hF S κ n i l
  have mv : ∀ i l, Measurable fun z => vT Lg (U z) S n κ (θ z) (F z) i l := fun i l =>
    (hθ l).add (((mw (i + 1) l).sub (mw i l)).const_smul _)
  have mp : ∀ i q, Measurable fun z => pT Lg (U z) S n κ (θ z) (F z) i q := fun i q => by
    refine (hF q).add (m_curl Lg hA hU (v := fun z => ((i : ℝ) / S) • θ z
      + wU Lg (U z) S n κ (θ z) (F z) i) (fun l => ?_) q)
    exact ((hθ l).const_smul _).add (mw i l)
  have mq : Measurable fun z => qd Lg (U z) S n κ (θ z) (F z) p := by
    unfold qd Sp
    refine Measurable.add (Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun μ _ => (mv i _).norm.pow_const 2) _) ?_
    exact Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
      Measurable.const_mul ((mp i p).norm.pow_const 2) _) _
  have mf : ∀ x I, Measurable fun z => fI Lg (U z) (θ z) (F z) x I := by
    intro x I
    have u : ∀ l, Measurable fun z => U z l := fun l => (measurable_pi_apply l).comp hU
    fin_cases I
    · exact hF x
    · exact (m_ad Lg hA (u _) (hθ _)).neg
    · exact (m_ad Lg hA (u _) (hθ _)).neg
  have mk : Measurable fun z => kp Lg (U z) S n κ (θ z) (F z) p := by
    unfold kp
    refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun k' _ =>
      Measurable.const_mul ?_ _
    unfold br
    exact (mf _ _).inner (m_ad Lg hA (m_T2 hU _ _) (mf _ _))
  unfold eps
  exact mq.sub mk

theorem m_prE (P : Par) (hA : AdMeas Lg) (hU : Measurable U) (hθ : ∀ l, Measurable fun z => θ z l)
    (hF : ∀ p, Measurable fun z => F z p) (l : Link L) :
    Measurable fun z => prE Lg P (U z) (θ z) (F z) l := by
  unfold prE
  refine Measurable.const_mul (Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _) _
  refine ((m_xiF Lg hA hU hθ hF _ _ _ i l).norm.pow_const 2).sub (Measurable.pow_const ?_ 2)
  refine Measurable.norm ((hθ l).add (Measurable.const_smul ?_ _))
  exact (m_w Lg hA hU hθ hF _ _ _ _ l).sub (m_w Lg hA hU hθ hF _ _ _ _ l)

theorem m_prP (P : Par) (hA : AdMeas Lg) (hf : Continuous D.f) (hU : Measurable U)
    (hθ : ∀ l, Measurable fun z => θ z l) (hF : ∀ p, Measurable fun z => F z p) (p : Sites L) :
    Measurable fun z => prP D Lg P (U z) (θ z) (F z) p := by
  unfold prP Sp
  refine Measurable.const_mul (Measurable.const_mul
    (Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _) _) _
  refine Measurable.sub ?_ (Measurable.const_mul ((m_Phi Lg hA hU hθ hF _ _ _ i p).norm.pow_const 2) _)
  exact hf.measurable.comp (m_holS (fun l => m_xF Lg hA hU hθ hF _ _ _ i l) p)

theorem m_ploc (P : Par) (hA : AdMeas Lg) (hK : KernelFacts D) (hf : Continuous D.f) (hτ : 0 < P.τ)
    (hU : Measurable U) (hθ : ∀ l, Measurable fun z => θ z l) (hF : ∀ p, Measurable fun z => F z p)
    (p : Sites L) (k : ℕ) : Measurable fun z => ploc D Lg P (U z) (θ z) (F z) p k := by
  have hδ : 0 < P.τ / ((P.j + 1 : ℕ) : ℝ) := by positivity
  have hτ' : P.τ = ((P.j + 1 : ℕ) : ℝ) * (P.τ / ((P.j + 1 : ℕ) : ℝ)) := by field_simp
  have := br1_prob (j := P.j) hK hδ (τ := P.τ) hτ'
  refine m_locG (fun _ : Link L => br1 D (P.τ / (P.j + 1 : ℕ)) P.τ P.j)
    (fun z => pfr D Lg P (U z) (θ z) (F z)) (fun q => ?_) p (boxP p k)
  exact m_pfr D Lg P hA hK hf hτ (U := fun y : Z × (Link L → (Fin P.j → G)) => U y.1)
    (θ := fun y => θ y.1) (F := fun y => F y.1) (hU.comp measurable_fst)
    (fun l => (hθ l).comp measurable_fst) (fun q => (hF q).comp measurable_fst) measurable_snd q

theorem m_pterm (P : Par) (hA : AdMeas Lg) (hK : KernelFacts D) (hf : Continuous D.f)
    (hτ : 0 < P.τ) (hU : Measurable U) (hθ : ∀ l, Measurable fun z => θ z l)
    (hF : ∀ p, Measurable fun z => F z p) (p : Sites L) (k : ℕ) :
    Measurable fun z => pterm D Lg P (U z) (θ z) (F z) k p := by
  unfold pterm
  exact ((((m_ploc D Lg P hA hK hf hτ hU hθ hF p k).sub_const _).neg.add
    (Finset.measurable_sum _ fun μ _ => m_prE Lg P hA hU hθ hF (p, μ))).add
    (m_prP D Lg P hA hf hU hθ hF p)).add ((m_eps Lg hA hU hθ hF _ _ _ p).div_const _)

end

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G) {N : ℕ} [NeZero N] {w R : ℕ}

theorem m_extC (p : (Fin 3 → ℕ) × Fin 3) : Measurable fun c : CubeLink R → G => extC c p := by
  unfold extC
  by_cases h : (∀ i, p.1 i ≤ R) ∧ p.1 p.2 < R
  · simp only [dif_pos h]
    exact measurable_pi_apply _
  · simp only [dif_neg h]
    exact measurable_const

theorem m_holC (v : Fin 3 → ℕ) (I : Fin 3) : Measurable fun c : CubeLink R → G => holC c v I := by
  unfold holC
  exact (((m_extC _).mul (m_extC _)).mul (m_extC _).inv).mul (m_extC _).inv

theorem m_wfield {Z : Type} [MeasurableSpace Z] (f : Z → Z2 → Fin 2 → G)
    (hf : ∀ z μ, Measurable fun c => f c z μ) :
    Measurable fun c => wfield (N := N) w (f c) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold wfield
  by_cases h : ∃ z ∈ Win w, l.1 = pt N z
  · simp only [dif_pos h]
    exact hf _ _
  · simp only [dif_neg h]
    exact measurable_const

theorem m_cterm (P : Par) (hA : AdMeas Lg) (hK : KernelFacts D) (hf : Continuous D.f) (hτ : 0 < P.τ)
    (k : ℕ) : Measurable fun c : CubeLink R → G => cterm D Lg c P w k N := by
  have mU : Measurable fun c : CubeLink R → G => aU (N := N) c w :=
    m_wfield _ fun z μ => m_extC _
  have mV : Measurable fun c : CubeLink R → G => aV (N := N) c w := by
    refine m_wfield _ fun z μ => ?_
    unfold cV cT cS
    exact ((m_extC _).mul (m_extC _)).mul (m_extC _).inv
  have u : ∀ l, Measurable fun c : CubeLink R → G => aU (N := N) c w l :=
    fun l => (measurable_pi_apply l).comp mU
  have mθ : ∀ l, Measurable fun c : CubeLink R → G => cθ (N := N) Lg c w l := fun l =>
    Lg.Log_meas.comp ((u l).inv.mul ((measurable_pi_apply l).comp mV))
  have mF : ∀ p, Measurable fun c : CubeLink R → G => cF (N := N) Lg c w p := fun p =>
    Lg.Log_meas.comp (m_holS u p)
  simp only [cterm_eq]
  exact m_pterm D Lg P hA hK hf hτ mU mθ mF 0 k

theorem m_cOm (P : Par) (hA : AdMeas Lg) (hK : KernelFacts D) (hf : Continuous D.f) (hτ : 0 < P.τ)
    (k : ℕ) (q g : ℝ) : Measurable fun c : CubeLink R → G => cOm D Lg c P w k N q g := by
  classical
  have mg : MeasurableSet {c : CubeLink R → G | cGood Lg c q g} := by
    unfold cGood
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun I => MeasurableSet.iInter fun _ => ?_
    have md : Measurable fun c : CubeLink R → G => Lg.dist1 (holC c v I) :=
      Lg.dist1_cont.measurable.comp (m_holC v I)
    have mF : Measurable fun c : CubeLink R → G => ‖Fhol Lg (holC c v I)‖ := by
      refine Measurable.norm ?_
      unfold Fhol
      exact Measurable.ite (measurableSet_lt md measurable_const)
        (Lg.Log_meas.comp (m_holC v I)) measurable_const
    have s1 : MeasurableSet {c : CubeLink R → G | Lg.dist1 (holC c v I) < 1 / 4} :=
      measurableSet_lt md measurable_const
    have s2 : MeasurableSet {c : CubeLink R → G | ‖Fhol Lg (holC c v I)‖ ≤ q * g} :=
      mF measurableSet_Iic
    exact s1.inter s2
  unfold cOm
  exact Measurable.ite mg (m_cterm D Lg P hA hK hf hτ k) measurable_const

end
end UVLean.Eb
