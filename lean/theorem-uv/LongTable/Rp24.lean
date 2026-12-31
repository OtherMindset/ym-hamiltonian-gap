/- Session C, job C6b: the chain as an image of `ν₀ ⊗ noise`, and its loss of mass as a sum of the
measures of events. -/
import LongTable.Rp23
import LongTable.Meas8a

open MeasureTheory Set
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt UVLean.Stmt2

set_option linter.unusedSectionVars false

/-- Total mass = mass of the good set + the masses of "first failure at step `t`". -/
theorem loss_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : ℕ → Set Ω)
    (mE : ∀ t, MeasurableSet (E t)) (M : ℕ) :
    μ univ = μ (⋂ t, ⋂ (_ : t < M), E t) + ∑ t ∈ Finset.range M, μ ((⋂ s, ⋂ (_ : s < t), E s) \ E t) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : (⋂ t, ⋂ (_ : t < M + 1), E t) = (⋂ t, ⋂ (_ : t < M), E t) ∩ E M := Set.biInter_lt_succ E M
    rw [ih, e, Finset.sum_range_succ,
      ← measure_inter_add_diff (μ := μ) (⋂ t, ⋂ (_ : t < M), E t) (mE M)]
    ac_rfl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

section
variable (θ : Bool) {tl : Tail} (hd : Head tl)

/-- The field on the torus `m i`, as a function of the finest configuration `U` and the noise `ζ`. -/
def field (x : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G) : (i : ℕ) → Lat3.Conf (tl.m i) G
  | 0 => if θ then Lat3.dec hd.N0 hd.h0 x.1 else fun b => Lat3.dec hd.N0 hd.h0 x.1 b * x.2 b
  | i + 1 => Lat3.dec (tl.N i) (tl.h i) (field x i)

/-- The events before the first restriction of the tail: `0`: `U ∈ 𝒟₀`; `1`: the noise is good;
`2`: `dec N₀ U ∈ 𝒟(qh)`; `t + 3`: the field of level `t + 1` is in `𝒟(q(t+1), g(t+1))`.
Theory II has no noise, so events `1`, `2` are everything. -/
def ev (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ) :
    ℕ → Set (Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G)
  | 0 => {x | x.1 ∈ Lat3.Dgood Lg (n3 hd.L hd.Nt) q0 g0}
  | 1 => if θ then univ else {x | x.2 ∈ noiseOK Lg (tl.m 0) qh g1}
  | 2 => if θ then univ else {x | Lat3.dec hd.N0 hd.h0 x.1 ∈ Lat3.Dgood Lg (tl.m 0) qh g1}
  | t + 3 => {x | field θ hd x t ∈ Lat3.Dgood Lg (tl.m t) (q (t + 1)) (g (t + 1))}

/-- The first `M` events hold. -/
def upTo (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ) (M : ℕ) :
    Set (Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G) :=
  ⋂ t, ⋂ (_ : t < M), ev Lg θ hd q0 g0 qh g1 q g t

theorem upTo_succ (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ) (M : ℕ) :
    upTo Lg θ hd q0 g0 qh g1 q g (M + 1)
      = upTo Lg θ hd q0 g0 qh g1 q g M ∩ ev Lg θ hd q0 g0 qh g1 q g M :=
  Set.biInter_lt_succ _ M

theorem meas_field (i : ℕ) : Measurable (fun x => field (G := G) θ hd x i) := by
  induction i with
  | zero =>
    have c : Measurable (fun x : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G =>
        Lat3.dec hd.N0 hd.h0 x.1) := (Lat3.dec_continuous hd.N0 hd.h0).measurable.comp measurable_fst
    unfold field
    cases θ
    · simp only [Bool.false_eq_true, if_false]
      refine measurable_pi_iff.2 fun b => ?_
      exact ((measurable_pi_apply b).comp c).mul ((measurable_pi_apply b).comp measurable_snd)
    · simpa using c
  | succ i ih => exact (Lat3.dec_continuous (tl.N i) (tl.h i)).measurable.comp ih

theorem meas_noiseOK (n : Lat3.Tor) [∀ i, NeZero (n i)] (q g : ℝ) :
    MeasurableSet (noiseOK Lg n q g) := by
  have e : noiseOK Lg n q g = ⋂ b : Lat3.Link n, {ζ : Lat3.Conf n G | ‖Lg.Log (ζ b)‖ ≤ q * g} := by
    ext ζ; simp [noiseOK]
  rw [e]
  exact MeasurableSet.iInter fun b =>
    measurableSet_le (Lg.Log_meas.comp (measurable_pi_apply b)).norm measurable_const

theorem meas_ev (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ) (t : ℕ) :
    MeasurableSet (ev Lg θ hd q0 g0 qh g1 q g t) := by
  match t with
  | 0 => exact (measurableSet_Dgood Lg _ _ _).preimage measurable_fst
  | 1 =>
    unfold ev
    split_ifs
    · exact MeasurableSet.univ
    · exact (meas_noiseOK Lg _ _ _).preimage measurable_snd
  | 2 =>
    unfold ev
    split_ifs
    · exact MeasurableSet.univ
    · exact (measurableSet_Dgood Lg _ _ _).preimage
        ((Lat3.dec_continuous hd.N0 hd.h0).measurable.comp measurable_fst)
  | t + 3 => exact (measurableSet_Dgood Lg _ _ _).preimage (meas_field θ hd t)

theorem meas_upTo (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ) (M : ℕ) :
    MeasurableSet (upTo Lg θ hd q0 g0 qh g1 q g M) :=
  MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => meas_ev Lg θ hd q0 g0 qh g1 q g t

end

theorem prob_noise {D : Gauge G} (hK : KernelFacts D) (n : Lat3.Tor) [∀ i, NeZero (n i)]
    (s : Fin 3 → ℝ) (g : ℝ) (hs : ∀ μ, 0 < s μ * g ^ 2) : IsProbabilityMeasure (noiseLaw D n s g) := by
  have : ∀ b : Lat3.Link n, IsProbabilityMeasure
      ((haarP G).withDensity fun z => ENNReal.ofReal (D.p (s b.2 * g ^ 2) z)) := by
    intro b
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integral_contG _ (cont_heat hK (hs _)))
        (Filter.Eventually.of_forall fun z => (hK.pos _ (hs _) z).le), hK.mass _ (hs _),
      ENNReal.ofReal_one]
  unfold noiseLaw
  infer_instance

/-- **6b.** The chain at level `i` is the image of `ν₀ ⊗ noise`, restricted to the good events. -/
theorem chain_eq_map {D : Gauge G} (hK : KernelFacts D) (θ : Bool) {tl : Tail} (hd : Head tl)
    (s : Fin 3 → ℝ) (q0 g0 qh g1 : ℝ) (hs : ∀ μ, 0 < s μ * g1 ^ 2) (q g : ℕ → ℝ)
    (ν₀ : Measure (Lat3.Conf (n3 hd.L hd.Nt) G)) [IsFiniteMeasure ν₀] (i : ℕ) :
    theoryChain Lg D θ hd s q0 g0 qh g1 q g ν₀ i
      = Measure.map (fun x => field θ hd x i)
          ((ν₀.prod (noiseLaw D (tl.m 0) s g1)).restrict (upTo Lg θ hd q0 g0 qh g1 q g (i + 3))) := by
  have pn := prob_noise hK (tl.m 0) s g1 hs
  set μn := noiseLaw D (tl.m 0) s g1 with hμn
  induction i with
  | zero =>
    have md : Measurable (Lat3.dec (G := G) hd.N0 hd.h0) := (Lat3.dec_continuous _ _).measurable
    have e3 : upTo Lg θ hd q0 g0 qh g1 q g (0 + 3)
        = ev Lg θ hd q0 g0 qh g1 q g 0 ∩ ev Lg θ hd q0 g0 qh g1 q g 1
          ∩ ev Lg θ hd q0 g0 qh g1 q g 2 := by
      rw [upTo_succ, upTo_succ, upTo_succ]
      simp [upTo]
    rw [e3]
    cases θ
    · have eS : ev Lg false hd q0 g0 qh g1 q g 0 ∩ ev Lg false hd q0 g0 qh g1 q g 1
            ∩ ev Lg false hd q0 g0 qh g1 q g 2
          = (Lat3.Dgood Lg (n3 hd.L hd.Nt) q0 g0 ∩ Lat3.dec hd.N0 hd.h0 ⁻¹' Lat3.Dgood Lg (tl.m 0) qh g1)
              ×ˢ noiseOK Lg (tl.m 0) qh g1 := by
        ext x
        simp only [ev, Bool.false_eq_true, if_false, mem_inter_iff, mem_setOf_eq, mem_prod, mem_preimage]
        tauto
      rw [eS, ← Measure.prod_restrict]
      show noiseStep Lg D (tl.m 0) s qh g1 (levelStep Lg hd.N0 hd.h0 q0 g0 ν₀) = _
      unfold noiseStep levelStep
      rw [Measure.restrict_map md (measurableSet_Dgood Lg _ _ _),
        Measure.restrict_restrict ((measurableSet_Dgood Lg _ _ _).preimage md), Set.inter_comm, ← hμn]
      set A := ν₀.restrict (Lat3.Dgood Lg (n3 hd.L hd.Nt) q0 g0 ∩
        Lat3.dec hd.N0 hd.h0 ⁻¹' Lat3.Dgood Lg (tl.m 0) qh g1) with hA
      set B := μn.restrict (noiseOK Lg (tl.m 0) qh g1) with hB
      have e : (Measure.map (Lat3.dec hd.N0 hd.h0) A).prod B
          = Measure.map (Prod.map (Lat3.dec hd.N0 hd.h0) id) (A.prod B) := by
        rw [← Measure.map_prod_map A B md measurable_id, Measure.map_id]
      have mm : Measurable (fun x : Lat3.Conf (tl.m 0) G × Lat3.Conf (tl.m 0) G => fun b => x.1 b * x.2 b) :=
        measurable_pi_iff.2 fun b => ((measurable_pi_apply b).comp measurable_fst).mul
          ((measurable_pi_apply b).comp measurable_snd)
      rw [e, Measure.map_map mm (md.prodMap measurable_id)]
      rfl
    · have eS : ev Lg true hd q0 g0 qh g1 q g 0 ∩ ev Lg true hd q0 g0 qh g1 q g 1
            ∩ ev Lg true hd q0 g0 qh g1 q g 2
          = (Lat3.Dgood Lg (n3 hd.L hd.Nt) q0 g0) ×ˢ (univ : Set (Lat3.Conf (tl.m 0) G)) := by
        ext x
        simp [ev]
      rw [eS, ← Measure.prod_restrict, Measure.restrict_univ]
      show levelStep Lg hd.N0 hd.h0 q0 g0 ν₀ = _
      unfold levelStep
      have e : (fun x : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G => field true hd x 0)
          = Lat3.dec hd.N0 hd.h0 ∘ Prod.fst := rfl
      rw [e, ← Measure.map_map md measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  | succ i ih =>
    have md : Measurable (Lat3.dec (G := G) (tl.N i) (tl.h i)) := (Lat3.dec_continuous _ _).measurable
    have mf := meas_field (G := G) θ hd i
    show levelStep Lg (tl.N i) (tl.h i) (q (i + 1)) (g (i + 1))
      (theoryChain Lg D θ hd s q0 g0 qh g1 q g ν₀ i) = _
    rw [ih]
    unfold levelStep
    rw [Measure.restrict_map mf (measurableSet_Dgood Lg _ _ _),
      Measure.restrict_restrict ((measurableSet_Dgood Lg _ _ _).preimage mf), Measure.map_map md mf,
      Set.inter_comm]
    have e : upTo Lg θ hd q0 g0 qh g1 q g (i + 1 + 3)
        = upTo Lg θ hd q0 g0 qh g1 q g (i + 3) ∩
          (fun x => field θ hd x i) ⁻¹' Lat3.Dgood Lg (tl.m i) (q (i + 1)) (g (i + 1)) := by
      rw [show i + 1 + 3 = (i + 3) + 1 by omega, upTo_succ]
      rfl
    rw [e]
    rfl

/-- **6b, the loss of mass.** `ν₀(all) = ν_{i+1}(𝒟) + Σ_{t < i+4} (ν₀ ⊗ noise)(events < t hold, event t fails)`. -/
theorem chain_loss {D : Gauge G} (hK : KernelFacts D) (θ : Bool) {tl : Tail} (hd : Head tl)
    (s : Fin 3 → ℝ) (q0 g0 qh g1 : ℝ) (hs : ∀ μ, 0 < s μ * g1 ^ 2) (q g : ℕ → ℝ)
    (ν₀ : Measure (Lat3.Conf (n3 hd.L hd.Nt) G)) [IsFiniteMeasure ν₀] (i : ℕ) :
    ν₀ univ = theoryChain Lg D θ hd s q0 g0 qh g1 q g ν₀ i (Lat3.Dgood Lg (tl.m i) (q (i + 1)) (g (i + 1)))
      + ∑ t ∈ Finset.range (i + 4), (ν₀.prod (noiseLaw D (tl.m 0) s g1))
          (upTo Lg θ hd q0 g0 qh g1 q g t \ ev Lg θ hd q0 g0 qh g1 q g t) := by
  have pn := prob_noise hK (tl.m 0) s g1 hs
  have tot : ν₀ univ = (ν₀.prod (noiseLaw D (tl.m 0) s g1)) univ := by
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := noiseLaw D (tl.m 0) s g1), mul_one]
  have fin : theoryChain Lg D θ hd s q0 g0 qh g1 q g ν₀ i (Lat3.Dgood Lg (tl.m i) (q (i + 1)) (g (i + 1)))
      = (ν₀.prod (noiseLaw D (tl.m 0) s g1)) (upTo Lg θ hd q0 g0 qh g1 q g (i + 4)) := by
    rw [chain_eq_map Lg hK θ hd s q0 g0 qh g1 hs q g ν₀ i,
      Measure.map_apply (meas_field θ hd i) (measurableSet_Dgood Lg _ _ _),
      Measure.restrict_apply ((measurableSet_Dgood Lg _ _ _).preimage (meas_field θ hd i))]
    refine congrArg _ ?_
    rw [show i + 4 = (i + 3) + 1 by omega, upTo_succ Lg θ hd q0 g0 qh g1 q g (i + 3)]
    exact Set.inter_comm _ _
  rw [tot, fin]
  exact loss_sum _ _ (meas_ev Lg θ hd q0 g0 qh g1 q g) (i + 4)

/-! ### Decimations compose along the levels -/

/-- The product of the first `i` block sizes of the tail. -/
def Mtot (tl : Tail) : ℕ → ℕ
  | 0 => tl.N 0
  | i + 1 => Mtot tl i * tl.N (i + 1)

theorem Mtot_tori (tl : Tail) (i : ℕ) : ∀ k, tl.m 0 k = Mtot tl i * tl.m (i + 1) k := by
  induction i with
  | zero => exact tl.h 0
  | succ i ih =>
    intro k
    rw [ih k, tl.h (i + 1) k, Mtot, mul_assoc]

/-- The field of level `i + 2` is one decimation of the field of level `1`. -/
theorem field_comp (θ : Bool) {tl : Tail} (hd : Head tl)
    (x : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G) (i : ℕ) :
    field θ hd x (i + 1) = Lat3.dec (Mtot tl i) (Mtot_tori tl i) (field θ hd x 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show Lat3.dec (tl.N (i + 1)) (tl.h (i + 1)) (field θ hd x (i + 1)) = _
    rw [ih]
    exact Lat3.dec_comp (Mtot_tori tl i) (tl.h (i + 1)) (Mtot_tori tl (i + 1)) _

/-- In theory II the field of level `i + 2` is one decimation of the finest configuration. -/
theorem field_finest {tl : Tail} (hd : Head tl)
    (x : Lat3.Conf (n3 hd.L hd.Nt) G × Lat3.Conf (tl.m 0) G) (i : ℕ)
    (h : ∀ k, n3 hd.L hd.Nt k = (hd.N0 * Mtot tl i) * tl.m (i + 1) k) :
    field true hd x (i + 1) = Lat3.dec (hd.N0 * Mtot tl i) h x.1 := by
  rw [field_comp]
  exact Lat3.dec_comp hd.h0 (Mtot_tori tl i) h _

end UVLean.Rp
