/- Session C, job C4c: the lower bound for the mass `ν₀(all)`, assembled. -/
import LongTable.Rp17

open MeasureTheory Set Filter Topology

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt UVLean.Gauss

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- `H₀ … H_n` with `H_n` split off. -/
theorem partialProd_snoc {M : Type*} [Monoid M] {n : ℕ} (H : Fin n → M) (h : M) :
    Fin.partialProd (Fin.snoc (α := fun _ : Fin (n + 1) => M) H h) (Fin.last (n + 1))
      = Fin.partialProd H (Fin.last n) * h := by
  have e : ∀ (m : ℕ) (f : Fin m → M), Fin.partialProd f (Fin.last m) = (List.ofFn f).prod := by
    intro m f
    unfold Fin.partialProd
    rw [List.take_of_length_le (by simp)]
  rw [e, e, List.ofFn_succ', List.prod_concat]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

section Mass
variable {L : ℕ} [NeZero L]

/-- The mass in the temporal gauge: one gauge transformation is left. -/
theorem mass_gauge (k : (UVLean.Link L → G) → (UVLean.Link L → G) → ℝ)
    (ck : Continuous (fun p : (UVLean.Link L → G) × (UVLean.Link L → G) => k p.1 p.2))
    (inv : ∀ h U V, k (gact h U) (gact h V) = k U V) (n : ℕ) :
    ∫ z, (∏ t : Fin (n + 1), k (z.1 t) (gact (z.2 t) (z.1 (t + 1))))
        ∂((Measure.pi fun _ : Fin (n + 1) => μL L G).prod (Measure.pi fun _ : Fin (n + 1) => νL L G))
      = ∫ g, (∫ S, (∏ t : Fin n, k (S t.castSucc) (S t.succ)) * k (S (Fin.last n)) (gact g (S 0))
          ∂(Measure.pi fun _ : Fin (n + 1) => μL L G)) ∂(νL L G) := by
  set μ : Measure (Fin (n + 1) → UVLean.Link L → G) := Measure.pi fun _ : Fin (n + 1) => μL L G with hμ
  set ν : Measure (Fin (n + 1) → Sites L → G) := Measure.pi fun _ : Fin (n + 1) => νL L G with hν
  have μP : IsProbabilityMeasure (μL L G) := by unfold μL; infer_instance
  have νP : IsProbabilityMeasure (νL L G) := by unfold νL; infer_instance
  have νI : (νL L G).IsMulLeftInvariant := by unfold νL; infer_instance
  set Φ : (Sites L → G) → ℝ := fun g =>
    ∫ S, (∏ t : Fin n, k (S t.castSucc) (S t.succ)) * k (S (Fin.last n)) (gact g (S 0)) ∂μ with hΦ
  have ck' : ∀ {X : Type} [TopologicalSpace X] (a b : X → UVLean.Link L → G), Continuous a →
      Continuous b → Continuous (fun x => k (a x) (b x)) := fun a b ha hb =>
    Continuous.comp (g := fun p : (UVLean.Link L → G) × (UVLean.Link L → G) => k p.1 p.2) ck
      (ha.prodMk hb)
  have cg : ∀ {X : Type} [TopologicalSpace X] (a : X → Sites L → G) (b : X → UVLean.Link L → G),
      Continuous a → Continuous b → Continuous (fun x => gact (a x) (b x)) := fun a b ha hb =>
    Continuous.comp (g := fun p : (Sites L → G) × (UVLean.Link L → G) => gact p.1 p.2)
      continuous_gact_pair (ha.prodMk hb)
  have cF : Continuous (fun z : (Fin (n + 1) → UVLean.Link L → G) × (Fin (n + 1) → Sites L → G) =>
      ∏ t : Fin (n + 1), k (z.1 t) (gact (z.2 t) (z.1 (t + 1)))) := by
    refine continuous_finsetProd _ fun t _ => ck' _ _ ?_ (cg _ _ ?_ ?_)
    · exact (continuous_apply t).comp continuous_fst
    · exact (continuous_apply t).comp continuous_snd
    · exact (continuous_apply (t + 1)).comp continuous_fst
  have cΦ : Continuous Φ := by
    have c : Continuous (fun p : (Sites L → G) × (Fin (n + 1) → UVLean.Link L → G) =>
        (∏ t : Fin n, k (p.2 t.castSucc) (p.2 t.succ)) * k (p.2 (Fin.last n)) (gact p.1 (p.2 0))) := by
      refine (continuous_finsetProd _ fun t _ => ck' _ _ ?_ ?_).mul (ck' _ _ ?_ (cg _ _ ?_ ?_))
      · exact (continuous_apply t.castSucc).comp continuous_snd
      · exact (continuous_apply t.succ).comp continuous_snd
      · exact (continuous_apply (Fin.last n)).comp continuous_snd
      · exact continuous_fst
      · exact (continuous_apply 0).comp continuous_snd
    have := continuous_parametric_integral_of_continuous (μ := μ) (s := Set.univ)
      (f := fun (g : Sites L → G) (S : Fin (n + 1) → UVLean.Link L → G) =>
        (∏ t : Fin n, k (S t.castSucc) (S t.succ)) * k (S (Fin.last n)) (gact g (S 0))) c isCompact_univ
    simpa [Measure.restrict_univ] using this
  -- change of the spatial links for fixed temporal links
  have inner : ∀ H : Fin (n + 1) → Sites L → G,
      ∫ S, (∏ t : Fin (n + 1), k (S t) (gact (H t) (S (t + 1)))) ∂μ
        = Φ (Fin.partialProd H (Fin.last (n + 1))) := by
    intro H
    set g : Fin (n + 2) → Sites L → G := Fin.partialProd H with hg
    set T : (Fin (n + 1) → UVLean.Link L → G) → Fin (n + 1) → UVLean.Link L → G :=
      fun S t => gact (g t.castSucc)⁻¹ (S t) with hT
    have mT : MeasurePreserving T μ μ :=
      measurePreserving_pi (fun _ : Fin (n + 1) => μL L G) (fun _ => μL L G)
        (f := fun t x => gact (g t.castSucc)⁻¹ x) (fun t => mp_gact _)
    have cT : Continuous T := continuous_pi fun t => cg _ _ continuous_const (continuous_apply t)
    have c1 : Continuous (fun S : Fin (n + 1) → UVLean.Link L → G =>
        ∏ t : Fin (n + 1), k (S t) (gact (H t) (S (t + 1)))) :=
      continuous_finsetProd _ fun t _ =>
        ck' _ _ (continuous_apply t) (cg _ _ continuous_const (continuous_apply (t + 1)))
    have e1 : ∫ S, (∏ t : Fin (n + 1), k (S t) (gact (H t) (S (t + 1)))) ∂μ
        = ∫ S, (∏ t : Fin (n + 1), k (T S t) (gact (H t) (T S (t + 1)))) ∂μ := by
      conv_lhs => rw [← mT.map_eq]
      rw [integral_map mT.measurable.aemeasurable c1.aestronglyMeasurable]
    rw [e1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun S => ?_)
    have g0 : g 0 = 1 := Fin.partialProd_zero H
    have gs : ∀ t : Fin (n + 1), g t.succ = g t.castSucc * H t := fun t => Fin.partialProd_succ H t
    have one : ∀ (t : Fin (n + 1)) (W : UVLean.Link L → G),
        k (T S t) (gact (H t) W) = k (S t) (gact (g t.succ) W) := by
      intro t W
      have h := inv (g t.castSucc) (T S t) (gact (H t) W)
      rw [← h, gact_gact (H t), ← gs]
      simp only [hT, gact_gact_inv]
    simp only []
    simp only [one]
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      have e : (t.castSucc + 1 : Fin (n + 1)) = t.succ := Fin.coeSucc_eq_succ
      rw [e]
      simp only [hT]
      rw [Fin.succ_castSucc, gact_gact_inv]
    · rw [Fin.last_add_one, Fin.succ_last]
      simp only [hT, Fin.castSucc_zero, g0, inv_one, gact_one]
  have i1 : Integrable (fun z : (Fin (n + 1) → UVLean.Link L → G) × (Fin (n + 1) → Sites L → G) =>
      ∏ t : Fin (n + 1), k (z.1 t) (gact (z.2 t) (z.1 (t + 1)))) (μ.prod ν) := integral_contG _ cF
  rw [integral_prod_symm _ i1]
  simp only [inner]
  -- the product of the temporal links is Haar distributed
  have hm := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => Sites L → G)
    (fun _ => νL L G) (Fin.last n)).symm
  set Ψ : (Fin (n + 1) → Sites L → G) → ℝ := fun H => Φ (Fin.partialProd H (Fin.last (n + 1))) with hΨ
  have cP : Continuous (fun H : Fin (n + 1) → Sites L → G => Fin.partialProd H (Fin.last (n + 1))) := by
    have e : (fun H : Fin (n + 1) → Sites L → G => Fin.partialProd H (Fin.last (n + 1)))
        = fun H => (List.ofFn H).prod := by
      funext H
      unfold Fin.partialProd
      rw [List.take_of_length_le (by simp)]
    rw [e]
    have : (fun H : Fin (n + 1) → Sites L → G => (List.ofFn H).prod)
        = fun H => ((List.finRange (n + 1)).map fun i => H i).prod := by
      funext H; rw [List.ofFn_eq_map]
    rw [this]
    exact continuous_list_prod _ fun i _ => continuous_apply i
  have i2 : Integrable Ψ ν := integral_contG ν (cΦ.comp cP)
  have e2 : ∀ (h : Sites L → G) (H' : Fin n → Sites L → G),
      Ψ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Sites L → G) (Fin.last n)).symm (h, H'))
        = Φ (Fin.partialProd H' (Fin.last n) * h) := by
    intro h H'
    have e0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Sites L → G) (Fin.last n)).symm (h, H')
        = Fin.snoc (α := fun _ : Fin (n + 1) => Sites L → G) H' h := by
      show Fin.insertNth (α := fun _ : Fin (n + 1) => Sites L → G) (Fin.last n) h H'
        = Fin.snoc (α := fun _ : Fin (n + 1) => Sites L → G) H' h
      rw [Fin.insertNth_last']
    rw [e0]
    simp only [hΨ, partialProd_snoc]
  change ∫ H, Ψ H ∂ν = ∫ g, Φ g ∂(νL L G)
  rw [← hm.integral_comp' (g := Ψ), integral_prod_symm (fun z => Ψ
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Sites L → G) (Fin.last n)).symm z))
    ((hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 i2)]
  simp only [e2]
  have e3 : ∀ H' : Fin n → Sites L → G,
      ∫ h, Φ (Fin.partialProd H' (Fin.last n) * h) ∂(νL L G) = ∫ g, Φ g ∂(νL L G) := fun H' =>
    integral_mul_left_eq_self Φ _
  simp only [e3]
  rw [integral_const, probReal_univ, one_smul]

/-- A lower bound for the mass from a lower bound near the identity. -/
theorem mass_ball (k : (UVLean.Link L → G) → (UVLean.Link L → G) → ℝ)
    (ck : Continuous (fun p : (UVLean.Link L → G) × (UVLean.Link L → G) => k p.1 p.2))
    (k0 : ∀ U V, 0 ≤ k U V) {d : G → ℝ} (cd : Continuous d) (dm : ∀ g h, d (g * h) ≤ d g + d h)
    (di : ∀ g, d g⁻¹ = d g) (d0 : ∀ g, 0 ≤ d g) (n : ℕ) {r κ : ℝ} (r0 : 0 ≤ r) (κ0 : 0 ≤ κ)
    (low : ∀ U V : UVLean.Link L → G, (∀ e, d (U e) ≤ r) → (∀ e, d (V e) ≤ 3 * r) → κ ≤ k U V) :
    κ ^ (n + 1) * ((haarP G).real {g | d g ≤ r}) ^ (Fintype.card (UVLean.Link L) * (n + 1)
        + Fintype.card (Sites L))
      ≤ ∫ g, (∫ S, (∏ t : Fin n, k (S t.castSucc) (S t.succ)) * k (S (Fin.last n)) (gact g (S 0))
          ∂(Measure.pi fun _ : Fin (n + 1) => μL L G)) ∂(νL L G) := by
  set μ : Measure (Fin (n + 1) → UVLean.Link L → G) := Measure.pi fun _ : Fin (n + 1) => μL L G with hμ
  have μP : IsProbabilityMeasure (μL L G) := by unfold μL; infer_instance
  have νP : IsProbabilityMeasure (νL L G) := by unfold νL; infer_instance
  set B : Set G := {g | d g ≤ r} with hB
  set v : ℝ := (haarP G).real B with hv
  have v0 : 0 ≤ v := measureReal_nonneg
  have mB : MeasurableSet B := (isClosed_le cd continuous_const).measurableSet
  set Bg : Set (Sites L → G) := Set.univ.pi fun _ => B with hBg
  set Bl : Set (UVLean.Link L → G) := Set.univ.pi fun _ => B with hBl
  set Bs : Set (Fin (n + 1) → UVLean.Link L → G) := Set.univ.pi fun _ => Bl with hBs
  have mBg : MeasurableSet Bg := MeasurableSet.univ_pi fun _ => mB
  have mBl : MeasurableSet Bl := MeasurableSet.univ_pi fun _ => mB
  have mBs : MeasurableSet Bs := MeasurableSet.univ_pi fun _ => mBl
  have vg : (νL L G).real Bg = v ^ Fintype.card (Sites L) := by
    unfold νL
    rw [measureReal_def, hBg, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ]
    rfl
  have vl : (μL L G).real Bl = v ^ Fintype.card (UVLean.Link L) := by
    unfold μL
    rw [measureReal_def, hBl, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ]
    rfl
  have vs : μ.real Bs = (v ^ Fintype.card (UVLean.Link L)) ^ (n + 1) := by
    rw [hμ, measureReal_def, hBs, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← measureReal_def, vl]
  have ck' : ∀ {X : Type} [TopologicalSpace X] (a b : X → UVLean.Link L → G), Continuous a →
      Continuous b → Continuous (fun x => k (a x) (b x)) := fun a b ha hb =>
    Continuous.comp (g := fun p : (UVLean.Link L → G) × (UVLean.Link L → G) => k p.1 p.2) ck
      (ha.prodMk hb)
  have cg : ∀ {X : Type} [TopologicalSpace X] (a : X → Sites L → G) (b : X → UVLean.Link L → G),
      Continuous a → Continuous b → Continuous (fun x => gact (a x) (b x)) := fun a b ha hb =>
    Continuous.comp (g := fun p : (Sites L → G) × (UVLean.Link L → G) => gact p.1 p.2)
      continuous_gact_pair (ha.prodMk hb)
  set I : (Sites L → G) → (Fin (n + 1) → UVLean.Link L → G) → ℝ := fun g S =>
    (∏ t : Fin n, k (S t.castSucc) (S t.succ)) * k (S (Fin.last n)) (gact g (S 0)) with hI
  have cI : Continuous (fun p : (Sites L → G) × (Fin (n + 1) → UVLean.Link L → G) => I p.1 p.2) := by
    simp only [hI]
    refine (continuous_finsetProd _ fun t _ => ck' _ _ ?_ ?_).mul (ck' _ _ ?_ (cg _ _ ?_ ?_))
    · exact (continuous_apply t.castSucc).comp continuous_snd
    · exact (continuous_apply t.succ).comp continuous_snd
    · exact (continuous_apply (Fin.last n)).comp continuous_snd
    · exact continuous_fst
    · exact (continuous_apply 0).comp continuous_snd
  have cIg : ∀ g, Continuous (I g) := fun g =>
    Continuous.comp (g := fun p : (Sites L → G) × (Fin (n + 1) → UVLean.Link L → G) => I p.1 p.2) cI
      (continuous_const.prodMk continuous_id)
  have I0 : ∀ g S, 0 ≤ I g S := fun g S =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => k0 _ _) (k0 _ _)
  have cΦ : Continuous (fun g => ∫ S, I g S ∂μ) := by
    have := continuous_parametric_integral_of_continuous (μ := μ) (s := Set.univ) (f := I) cI
      isCompact_univ
    simpa [Measure.restrict_univ] using this
  have inner : ∀ g ∈ Bg, κ ^ (n + 1) * (v ^ Fintype.card (UVLean.Link L)) ^ (n + 1) ≤ ∫ S, I g S ∂μ := by
    intro g hg
    have gx : ∀ x, d (g x) ≤ r := fun x => hg x (Set.mem_univ _)
    have pt : ∀ S ∈ Bs, κ ^ (n + 1) ≤ I g S := by
      intro S hS
      have Se : ∀ t e, d (S t e) ≤ r := fun t e => hS t (Set.mem_univ _) e (Set.mem_univ _)
      have S3 : ∀ t e, d (S t e) ≤ 3 * r := fun t e => (Se t e).trans (by linarith)
      have h1 : κ ^ n ≤ ∏ t : Fin n, k (S t.castSucc) (S t.succ) := by
        have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n))) (fun _ _ => κ0)
          (fun t _ => low (S t.castSucc) (S t.succ) (Se _) (S3 _))
        rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      have h2 : κ ≤ k (S (Fin.last n)) (gact g (S 0)) := by
        refine low _ _ (Se _) fun e => ?_
        unfold gact
        have a := dm (g e.1 * S 0 e) (g (shift e.2 e.1))⁻¹
        have b := dm (g e.1) (S 0 e)
        rw [di] at a
        linarith [gx e.1, gx (shift e.2 e.1), Se 0 e]
      rw [pow_succ]
      exact mul_le_mul h1 h2 κ0 (Finset.prod_nonneg fun _ _ => k0 _ _)
    have i1 : Integrable (I g) μ := integral_contG μ (cIg g)
    have h1 := setIntegral_mono_on (integrable_const (κ ^ (n + 1))).integrableOn i1.integrableOn mBs pt
    rw [setIntegral_const, vs, smul_eq_mul, mul_comm] at h1
    exact h1.trans (setIntegral_le_integral i1 (Filter.Eventually.of_forall (I0 g)))
  have i2 : Integrable (fun g => ∫ S, I g S ∂μ) (νL L G) := integral_contG _ cΦ
  have h1 := setIntegral_mono_on (integrable_const (κ ^ (n + 1) *
    (v ^ Fintype.card (UVLean.Link L)) ^ (n + 1))).integrableOn i2.integrableOn mBg inner
  rw [setIntegral_const, vg, smul_eq_mul] at h1
  refine le_trans (le_of_eq ?_) (h1.trans (setIntegral_le_integral i2
    (Filter.Eventually.of_forall fun g => integral_nonneg (I0 g))))
  rw [pow_add v, pow_mul v]
  ring

end Mass

/-! ### 4c -/

theorem den4c_gen {D : Gauge G} {d : G → ℝ} {D0 : ℕ} {hK : KernelFacts D} {hP : PlaqFacts D}
    (hF : HeatFacts D d D0)
    (gauss : ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g,
      D.p t g * Real.exp (d g ^ 2 / (8 * t)) ≤ C * D.p (4 * t) g)
    (hC : PlaqConj D) (hf : ∀ g, D.f g ≤ d g ^ 2) : Den4c D hK hP := by
  obtain ⟨v, v0, v1, ball⟩ := ball_vol hK hF
  obtain ⟨Ck, hCk, step⟩ := kstep_lower hF gauss hK hP hf
  refine ⟨1, one_pos, fun c hc hc1 => ?_⟩
  set C : ℝ := Ck ^ 2 * (v⁻¹) ^ 3 * Real.exp (D0 / c) with hCd
  have Ck0 : 0 < Ck := lt_of_lt_of_le one_pos hCk
  have vi : 1 ≤ v⁻¹ := (one_le_inv₀ v0).2 v1
  have C1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCk) (one_le_pow₀ vi))
    (Real.one_le_exp (by positivity))
  refine ⟨C, C1, fun K L₀ M₀ hL₀ hM₀ _ _ => ⟨1 / 4, by norm_num, ?_⟩⟩
  intro l0 hl0 j ha θ L Nt _ _ hLn hNtn m _ hm σ hσ hσe
  set a := tau c l0 j with had
  have hsq : 0 < Real.sqrt l0 := Real.sqrt_pos.2 (by linarith [hl0.1])
  have a0 : 0 < a := by rw [had]; unfold tau; positivity
  set n0 := j + θ.toNat with hnd
  set τ : ℝ := tau c l0 n0 with hτd
  have τ0 : 0 < τ := by rw [hτd]; unfold tau; positivity
  have τa : τ ≤ a := by
    rw [hτd, had]; unfold tau
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have τ4 : τ ≤ 1 / 4 := τa.trans ha.le
  have hS : 1 ≤ Sfun (2 * K + 14) a := Nat.one_le_two_pow
  set jj := Sfun (2 * K + 14) a - 1 with hjj
  have hjj1 : ((jj : ℝ) + 1) = (Sfun (2 * K + 14) a : ℝ) := by
    rw [hjj, Nat.cast_sub hS]; simp
  have hστ : τ / ((jj : ℝ) + 1) = σ := by rw [hjj1, hσe]
  subst hστ
  have hlam : lam l0 n0 = c ^ 2 / τ ^ 2 := by
    have hl : Real.sqrt l0 ^ 2 = l0 := Real.sq_sqrt (by linarith [hl0.1])
    rw [hτd]; unfold lam tau
    have h4 : (4 : ℝ) ^ n0 = (2 ^ n0) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    field_simp
    rw [hl]
  rw [hlam]
  set N := Fintype.card (Cell m) with hNd
  have hN : N = Nt * L ^ 2 := by
    set cs : Cell m ≃ Lat3.Site (n3 L Nt) := Equiv.piCongrRight fun i => (ZMod.ringEquivCongr (hm i)).toEquiv
      with hcs
    have site_bij : Function.Bijective (fun z : ZMod Nt × Sites L => mk3 L Nt z.2.1 z.2.2 z.1) := by
      constructor
      · rintro ⟨t, x, y⟩ ⟨t', x', y'⟩ h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        have h2 := congrFun h 2
        simp only [mk3] at h0 h1 h2
        subst h0 h1 h2; rfl
      · intro z
        exact ⟨(z 2, (z 0, z 1)), (site_eq L Nt z).symm⟩
    rw [hNd, Fintype.card_congr (cs.trans (Equiv.ofBijective _ site_bij).symm), Fintype.card_prod,
      ZMod.card, Fintype.card_prod, ZMod.card, sq]
  have hNtM : (2 : ℝ) ^ n0 ≤ (Nt : ℝ) := by
    rw [hNtn]; push_cast
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hM₀)
  obtain ⟨k, hk⟩ : ∃ k, Nt = k + 1 := ⟨Nt - 1, by have := NeZero.ne Nt; omega⟩
  subst hk
  set ks : (UVLean.Link L → G) → (UVLean.Link L → G) → ℝ := fun U V =>
    (kStepSym (L := L) D hK hP (c ^ 2 / τ ^ 2) hσ jj).ev (U, V) with hks
  have cks : Continuous (fun p : (UVLean.Link L → G) × (UVLean.Link L → G) => ks p.1 p.2) :=
    Ker.continuous_ev _
  set s : ℝ := τ ^ ((D0 : ℝ) / 2) with hsd
  have s0 : 0 < s := Real.rpow_pos_of_pos τ0 _
  set κ : ℝ := ((Ck * s)⁻¹) ^ (2 * L ^ 2) with hκ
  have κ0 : 0 ≤ κ := pow_nonneg (inv_nonneg.2 (mul_pos Ck0 s0).le) _
  have low : ∀ U V : UVLean.Link L → G, (∀ e, d (U e) ≤ Real.sqrt τ) →
      (∀ e, d (V e) ≤ 3 * Real.sqrt τ) → κ ≤ ks U V := fun U V hU hV =>
    step c hc hc1 τ τ0 τ4 jj L hσ U V hU hV
  have ks0 : ∀ U V, 0 ≤ ks U V := by
    intro U V
    simp only [hks]
    rw [kStepSym_path]
    refine integral_nonneg fun W => ?_
    unfold pathProd
    refine Finset.prod_nonneg fun a _ => ?_
    rw [ev_kSym]
    exact mul_nonneg (mul_nonneg (wf_pos D _ _ _).le
      (Finset.prod_nonneg fun e _ => (hK.pos _ hσ _).le)) (wf_pos D _ _ _).le
  have inv : ∀ h U V, ks (gact h U) (gact h V) = ks U V := by
    intro h U V
    simp only [hks, kStepSym_path]
    have hm' : MeasurePreserving (fun W : Fin jj → UVLean.Link L → G => fun a => gact h (W a))
        (Measure.pi fun _ : Fin jj => μL L G) (Measure.pi fun _ : Fin jj => μL L G) := by
      have μP : IsProbabilityMeasure (μL L G) := by unfold μL; infer_instance
      exact measurePreserving_pi (fun _ : Fin jj => μL L G) (fun _ => μL L G)
        (f := fun _ x => gact h x) (fun _ => mp_gact h)
    have cpp : Continuous (fun W : Fin jj → UVLean.Link L → G =>
        pathProd D hK hP (c ^ 2 / τ ^ 2) hσ jj (gact h U) (gact h V) W) :=
      cont_pathProd D hK hP _ hσ jj (fun _ => gact h U) (fun _ => gact h V) (fun W => W)
        continuous_const continuous_const continuous_id
    conv_lhs => rw [← hm'.map_eq]
    rw [integral_map hm'.measurable.aemeasurable cpp.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    have pa : ∀ a, UVLean.Rp.path (gact h U) (gact h V) (fun b => gact h (W b)) a
        = gact h (UVLean.Rp.path U V W a) := by
      intro a
      unfold UVLean.Rp.path
      cases a using Fin.cases with
      | zero => simp only [Fin.cons_zero]
      | succ b =>
        simp only [Fin.cons_succ]
        cases b using Fin.lastCases with
        | last => simp only [Fin.snoc_last]
        | cast i => simp only [Fin.snoc_castSucc]
    unfold pathProd
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [pa, pa, kSym_gact D hK hP hC]
  -- the mass
  have eq1 : ∫ U, w0 (L := L) D hK hP (c ^ 2 / τ ^ 2) hσ jj U ∂(Lat3.eta (n3 L (k + 1)) G)
      = ∫ z, (∏ t : Fin (k + 1), ks (z.1 t) (gact (z.2 t) (z.1 (t + 1))))
          ∂((Measure.pi fun _ : Fin (k + 1) => μL L G).prod (Measure.pi fun _ : Fin (k + 1) => νL L G)) := by
    have hPsi := mp_Psi (G := G) L (k + 1)
    set F' : (ZMod (k + 1) → UVLean.Link L → G) × (ZMod (k + 1) → Sites L → G) → ℝ :=
      fun z => ∏ t : ZMod (k + 1), ks (z.1 t) (gact (z.2 t) (z.1 (t + 1))) with hF'
    have e2 : ∀ U, w0 (L := L) D hK hP (c ^ 2 / τ ^ 2) hσ jj U = F' (Psi L (k + 1) U) := by
      intro U
      rw [w0_eq_symprod D hK hP hC, Psi_apply]
    simp only [e2]
    exact hPsi.integral_comp' (g := F')
  rw [eq1, mass_gauge ks cks inv k]
  refine le_trans ?_ (mass_ball ks cks ks0 hF.d_cont hF.d_mul hF.d_inv hF.d_nonneg k
    (Real.sqrt_nonneg τ) κ0 low)
  -- the arithmetic
  set w : ℝ := (haarP G).real {g | d g ≤ Real.sqrt τ} with hwd
  have hw : v * s ≤ w := ball τ τ0 τ4
  have cardS : Fintype.card (Sites L) = L ^ 2 := by rw [Fintype.card_prod, ZMod.card, sq]
  have cardL : Fintype.card (UVLean.Link L) = 2 * L ^ 2 := by
    rw [Fintype.card_prod, cardS, Fintype.card_fin, mul_comm]
  rw [cardL, cardS]
  set M : ℕ := 2 * L ^ 2 * (k + 1) with hMd
  have hM : M = 2 * N := by rw [hMd, hN]; ring
  have κM : κ ^ (k + 1) = ((Ck * s)⁻¹) ^ M := by rw [hκ, ← pow_mul]
  rw [κM]
  have h1 : ((Ck * s)⁻¹) ^ M * (v * s) ^ (M + L ^ 2) ≤ ((Ck * s)⁻¹) ^ M * w ^ (M + L ^ 2) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos v0 s0).le hw _)
      (pow_nonneg (inv_nonneg.2 (mul_pos Ck0 s0).le) _)
  refine le_trans ?_ h1
  have e3 : ((Ck * s)⁻¹) ^ M * (v * s) ^ (M + L ^ 2)
      = (Ck⁻¹) ^ M * v ^ (M + L ^ 2) * s ^ (L ^ 2) := by
    have : (s⁻¹) ^ M * s ^ M = 1 := by rw [← mul_pow, inv_mul_cancel₀ s0.ne', one_pow]
    rw [mul_inv, mul_pow, mul_pow v s, pow_add s]
    linear_combination (Ck⁻¹) ^ M * v ^ (M + L ^ 2) * s ^ (L ^ 2) * this
  rw [e3]
  -- `s^{L²}` costs at most `exp(D0 N / c)`
  have sl : (Real.exp (D0 / c) ^ N)⁻¹ ≤ s ^ (L ^ 2) := by
    have e4 : s = (Real.exp ((D0 : ℝ) / 2 * Real.log τ⁻¹))⁻¹ := by
      rw [hsd, Real.rpow_def_of_pos τ0, ← Real.exp_neg, Real.log_inv]; congr 1; ring
    have lg : Real.log τ⁻¹ ≤ τ⁻¹ := (Real.log_le_sub_one_of_pos (inv_pos.2 τ0)).trans (by linarith)
    have ti : τ⁻¹ ≤ 2 * ((k + 1 : ℕ) : ℝ) / c := by
      have e5 : τ⁻¹ = (2 : ℝ) ^ n0 * Real.sqrt l0 / c := by
        rw [hτd]; unfold tau; field_simp
      have sq2 : Real.sqrt l0 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [hl0.2]
      rw [e5]
      refine div_le_div_of_nonneg_right ?_ hc.le
      rw [mul_comm 2]
      exact mul_le_mul hNtM sq2 hsq.le (Nat.cast_nonneg _)
    rw [e4, inv_pow]
    refine inv_anti₀ (pow_pos (Real.exp_pos _) _) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_left (lg.trans ti) (show (0 : ℝ) ≤ (D0 : ℝ) / 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ) by positivity)
    refine h3.trans (le_of_eq ?_)
    rw [hN]; push_cast; ring
  have vl : (v⁻¹ ^ 3) ^ N = (v⁻¹) ^ (3 * N) := by rw [← pow_mul]
  have vle : ((v⁻¹ ^ 3) ^ N)⁻¹ ≤ v ^ (M + L ^ 2) := by
    rw [vl, inv_pow, inv_inv]
    refine pow_le_pow_of_le_one v0.le v1 ?_
    rw [hM, hN]
    have : L ^ 2 ≤ (k + 1) * L ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    omega
  have ck2 : ((Ck ^ 2) ^ N)⁻¹ = (Ck⁻¹) ^ M := by rw [hM, pow_mul, inv_pow, inv_pow]
  rw [hCd, mul_pow, mul_pow, mul_inv, mul_inv, ck2]
  exact mul_le_mul (mul_le_mul_of_nonneg_left vle (pow_nonneg (inv_nonneg.2 Ck0.le) _)) sl
    (inv_nonneg.2 (pow_nonneg (Real.exp_pos _).le _))
    (mul_nonneg (pow_nonneg (inv_nonneg.2 Ck0.le) _) (pow_nonneg v0.le _))

/-- **4c for U(1).** -/
theorem den4c_U1 : Den4c U1 U1k.kernelFacts_U1 U1_plaq :=
  den4c_gen heatFacts_U1 ⟨2, two_pos, fun t ht _ g => gauss_U1 t ht g⟩ U1_plaqConj
    (fun z => by
      have h1 : U1.f z = ‖(z : ℂ) - 1‖ ^ 2 := by
        show 2 - 2 * (z : ℂ).re = ‖(z : ℂ) - 1‖ ^ 2
        have h := Circle.normSq_coe z
        rw [Complex.normSq_apply] at h
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
        linear_combination -h
      rw [h1]
      exact pow_le_pow_left₀ (norm_nonneg _) (Gauss.norm_sub_one_le_dist1 z) 2)

/-- **4c for SU(2).** -/
theorem den4c_SU2 : Den4c SU2 kernel_SU2 SU2_plaq := by
  obtain ⟨C, h⟩ := GaussSU2_true
  refine den4c_gen heatFacts_SU2 ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun t ht ht4 g => (h t ht ht4 g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (kernel_SU2.pos _ (by linarith) g).le)⟩ SU2_plaqConj (fun g => ?_)
  have h1 : SU2.f g = ‖S3.val g - 1‖ ^ 2 := by
    show 2 - 2 * (S3.val g).re = ‖S3.val g - 1‖ ^ 2
    have h := S3.norm_val g
    have h2 : Quaternion.normSq (S3.val g) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, h, one_mul]
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
    rw [Quaternion.normSq_def'] at h2 ⊢
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, sub_zero]
    linear_combination -h2
  rw [h1]
  exact pow_le_pow_left₀ (norm_nonneg _) (Gauss.norm_sub_one_le_dist2 g) 2

end UVLean.Rp
