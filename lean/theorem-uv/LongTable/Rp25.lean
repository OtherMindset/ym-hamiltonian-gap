/- Session C, job C7: the bad noise (the event `t = 1` of `chain_loss`). No `sorry`. -/
import LongTable.Rp24
import LongTable.Module8Stmts
import LongTable.Gauss
import LongTable.GaussU1
import LongTable.GaussSU2Data
import LongTable.SU2Final
import LongTable.KernelU1
import LongTable.SU2Pos

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt UVLean.Stmt2 UVLean.Gauss

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- Gaussian decay of the heat kernel in a distance `d`, for `0 < t ≤ 1/4`. -/
def GaussTail (D : Gauge G) (d : G → ℝ) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 / 4 → ∀ g : G, D.p t g * Real.exp (d g ^ 2 / (8 * t)) ≤ C * D.p (4 * t) g

/-- How the chart of `Lg` compares with the distance `d`. -/
structure DistBridge (d : G → ℝ) : Prop where
  log_le : ∀ g, Lg.dist1 g < 1 / 4 → ‖Lg.Log g‖ ≤ d g
  chord_le : ∀ g, Lg.dist1 g ≤ d g

/-- The bad noise variables at threshold `r`: `‖Log z‖ > r` or `dist1 z ≥ 1/4`. -/
def badLink (r : ℝ) : Set G := {z | r < ‖Lg.Log z‖ ∨ 1 / 4 ≤ Lg.dist1 z}

theorem meas_badLink (r : ℝ) : MeasurableSet (badLink Lg r) :=
  (measurableSet_lt measurable_const Lg.Log_meas.norm).union
    (measurableSet_le measurable_const Lg.dist1_cont.measurable)

/-- One link: the mass of `{d ≥ r}` under the density `p_t`. -/
theorem tail_one {D : Gauge G} (hK : KernelFacts D) {d : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : GaussTail D d C) {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) {r : ℝ} (hr : 0 ≤ r)
    (A : Set G) (hA : MeasurableSet A) (h : ∀ z ∈ A, r ≤ d z) :
    ((haarP G).withDensity fun z => ENNReal.ofReal (D.p t z)) A
      ≤ ENNReal.ofReal (C * Real.exp (-(r ^ 2 / (8 * t)))) := by
  have h4 : 0 < 4 * t := by linarith
  have c4 : Continuous (D.p (4 * t)) := cont_heat hK h4
  have key : ∀ z ∈ A, D.p t z ≤ C * Real.exp (-(r ^ 2 / (8 * t))) * D.p (4 * t) z := by
    intro z hz
    have h1 := hg t ht ht4 z
    have p0 : 0 ≤ D.p t z := (hK.pos _ ht z).le
    have h2 : Real.exp (r ^ 2 / (8 * t)) ≤ Real.exp (d z ^ 2 / (8 * t)) := by
      have := h z hz
      gcongr
    have h3 := (mul_le_mul_of_nonneg_left h2 p0).trans h1
    have e : Real.exp (-(r ^ 2 / (8 * t))) * Real.exp (r ^ 2 / (8 * t)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc D.p t z = Real.exp (-(r ^ 2 / (8 * t))) * (D.p t z * Real.exp (r ^ 2 / (8 * t))) := by
          rw [mul_left_comm, e, mul_one]
      _ ≤ Real.exp (-(r ^ 2 / (8 * t))) * (C * D.p (4 * t) z) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = _ := by ring
  rw [withDensity_apply _ hA]
  set K := C * Real.exp (-(r ^ 2 / (8 * t))) with hKd
  have K0 : 0 ≤ K := mul_nonneg hC (Real.exp_pos _).le
  have mass : ∫⁻ z, ENNReal.ofReal (D.p (4 * t) z) ∂(haarP G) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (c4.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun z => (hK.pos _ h4 z).le), hK.mass _ h4, ENNReal.ofReal_one]
  calc ∫⁻ z in A, ENNReal.ofReal (D.p t z) ∂(haarP G)
      ≤ ∫⁻ z in A, ENNReal.ofReal K * ENNReal.ofReal (D.p (4 * t) z) ∂(haarP G) := by
        refine setLIntegral_mono
          (ENNReal.measurable_ofReal.comp c4.measurable |>.const_mul _) fun z hz => ?_
        rw [← ENNReal.ofReal_mul K0]
        exact ENNReal.ofReal_le_ofReal (key z hz)
    _ ≤ ∫⁻ z, ENNReal.ofReal K * ENNReal.ofReal (D.p (4 * t) z) ∂(haarP G) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal K := by
        rw [lintegral_const_mul _ (f := fun z => ENNReal.ofReal (D.p (4 * t) z))
          (ENNReal.measurable_ofReal.comp c4.measurable), mass, mul_one]

/-- One link, at the threshold `r`: the two alternatives of `badLink`. -/
theorem badLink_le {D : Gauge G} (hK : KernelFacts D) {d : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : GaussTail D d C) (hb : DistBridge Lg d) {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4)
    {r : ℝ} (hr : 0 ≤ r) :
    ((haarP G).withDensity fun z => ENNReal.ofReal (D.p t z)) (badLink Lg r)
      ≤ ENNReal.ofReal (C * (Real.exp (-(r ^ 2 / (8 * t))) + Real.exp (-(1 / (128 * t))))) := by
  set μ := (haarP G).withDensity fun z => ENNReal.ofReal (D.p t z)
  have m1 : MeasurableSet {z : G | r < ‖Lg.Log z‖ ∧ Lg.dist1 z < 1 / 4} :=
    (measurableSet_lt measurable_const Lg.Log_meas.norm).inter
      (measurableSet_lt Lg.dist1_cont.measurable measurable_const)
  have m2 : MeasurableSet {z : G | 1 / 4 ≤ Lg.dist1 z} :=
    measurableSet_le measurable_const Lg.dist1_cont.measurable
  have sub : badLink Lg r ⊆ {z : G | r < ‖Lg.Log z‖ ∧ Lg.dist1 z < 1 / 4} ∪ {z | 1 / 4 ≤ Lg.dist1 z} := by
    rintro z (h | h)
    · rcases lt_or_ge (Lg.dist1 z) (1 / 4) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr h'
    · exact Or.inr h
  have b1 := tail_one hK hC hg ht ht4 hr _ m1 fun z hz => hz.1.le.trans (hb.log_le z hz.2)
  have b2 := tail_one hK hC hg ht ht4 (r := 1 / 4) (by norm_num) _ m2 fun z hz =>
    le_trans hz (hb.chord_le z)
  have e : -((1 / 4 : ℝ) ^ 2 / (8 * t)) = -(1 / (128 * t)) := by field_simp; ring
  rw [e] at b2
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add b1 b2).trans_eq ?_))
  rw [← ENNReal.ofReal_add (mul_nonneg hC (Real.exp_pos _).le) (mul_nonneg hC (Real.exp_pos _).le),
    mul_add]

/-- The bad noise fields: some link with `‖Log ζ_b‖ > q g` or `dist1 ζ_b ≥ 1/4`. -/
def badNoise (n : Lat3.Tor) [∀ i, NeZero (n i)] (q g : ℝ) : Set (Lat3.Conf n G) :=
  {ζ | ∃ b, ζ b ∈ badLink Lg (q * g)}

theorem meas_badNoise (n : Lat3.Tor) [∀ i, NeZero (n i)] (q g : ℝ) : MeasurableSet (badNoise Lg n q g) := by
  have e : badNoise Lg n q g = ⋃ b : Lat3.Link n, (fun ζ : Lat3.Conf n G => ζ b) ⁻¹' badLink Lg (q * g) := by
    ext ζ; simp [badNoise]
  rw [e]
  exact MeasurableSet.iUnion fun b => measurable_pi_apply b (meas_badLink Lg _)

theorem noiseOK_compl_subset (n : Lat3.Tor) [∀ i, NeZero (n i)] (q g : ℝ) :
    (noiseOK Lg n q g)ᶜ ⊆ badNoise Lg n q g := by
  intro ζ h
  simp only [noiseOK, mem_compl_iff, mem_setOf_eq, not_forall, not_le] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨b, Or.inl hb⟩

theorem noise_prob {D : Gauge G} (hK : KernelFacts D) (n : Lat3.Tor) [∀ i, NeZero (n i)]
    (s : Fin 3 → ℝ) (g : ℝ) (hs : ∀ μ, 0 < s μ * g ^ 2) :
    ∀ b : Lat3.Link n,
      IsProbabilityMeasure ((haarP G).withDensity fun z => ENNReal.ofReal (D.p (s b.2 * g ^ 2) z)) := by
  intro b
  have c : Continuous (D.p (s b.2 * g ^ 2)) := cont_heat hK (hs _)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun z => (hK.pos _ (hs _) z).le), hK.mass _ (hs _), ENNReal.ofReal_one]

/-- **C7, the bound.** With `σ_μ² = s_μ g² ≤ 1/4`, the noise law gives the bad noise fields mass at most
`C Σ_b (exp(-q²/(8 s_b)) + exp(-1/(128 σ_b²)))`. -/
theorem noise_bad {D : Gauge G} (hK : KernelFacts D) {d : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : GaussTail D d C) (hb : DistBridge Lg d) (n : Lat3.Tor) [∀ i, NeZero (n i)]
    (s : Fin 3 → ℝ) (g q : ℝ) (hg0 : 0 < g) (hq : 0 ≤ q) (hs : ∀ μ, 0 < s μ)
    (hs4 : ∀ μ, s μ * g ^ 2 ≤ 1 / 4) :
    noiseLaw D n s g (badNoise Lg n q g) ≤ ENNReal.ofReal (C * ∑ b : Lat3.Link n,
      (Real.exp (-(q ^ 2 / (8 * s b.2))) + Real.exp (-(1 / (128 * (s b.2 * g ^ 2)))))) := by
  have pos : ∀ μ, 0 < s μ * g ^ 2 := fun μ => mul_pos (hs μ) (pow_pos hg0 2)
  haveI := noise_prob hK n s g pos
  have e : badNoise Lg n q g = ⋃ b ∈ (Finset.univ : Finset (Lat3.Link n)),
      Function.eval b ⁻¹' badLink Lg (q * g) := by
    ext ζ; simp [badNoise]
  rw [e, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
    (fun b _ => mul_nonneg hC (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))]
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  unfold noiseLaw
  rw [(measurePreserving_eval (fun b : Lat3.Link n =>
    (haarP G).withDensity fun z => ENNReal.ofReal (D.p (s b.2 * g ^ 2) z)) b).measure_preimage
      (meas_badLink Lg _).nullMeasurableSet]
  have h := badLink_le Lg hK hC hg hb (pos b.2) (hs4 b.2) (mul_nonneg hq hg0.le)
  have e2 : -((q * g) ^ 2 / (8 * (s b.2 * g ^ 2))) = -(q ^ 2 / (8 * s b.2)) := by
    have := (hs b.2).ne'
    have := hg0.ne'
    field_simp
  rwa [e2] at h

/-! ### The numbers -/

theorem card_link (n : Lat3.Tor) [∀ i, NeZero (n i)] :
    Fintype.card (Lat3.Link n) = cells n * 3 := by
  simp [Lat3.Link, Lat3.Site, cells, Fintype.card_prod, Fintype.card_pi, Fin.prod_univ_three]

/-- For small `a`: `exp(-a^{-c}/128) ≤ a^m`. -/
theorem exp_small (c : ℝ) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Real.exp (-(1 / (128 * a ^ c))) ≤ a ^ m := by
  have h : Tendsto (fun x : ℝ => x ^ ((m : ℝ) / c) * Real.exp (-(1 / 128) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by norm_num)
  have h2 : Tendsto (fun a : ℝ => a ^ (-c)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hc)
  filter_upwards [(h.comp h2).eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with a ha ha0
  have a0 : (0 : ℝ) < a := ha0
  have e1 : (a ^ (-c)) ^ ((m : ℝ) / c) = (a ^ m)⁻¹ := by
    rw [← Real.rpow_mul a0.le, show -c * ((m : ℝ) / c) = -(m : ℝ) by field_simp, Real.rpow_neg a0.le,
      Real.rpow_natCast]
  have e2 : -(1 / 128 : ℝ) * a ^ (-c) = -(1 / (128 * a ^ c)) := by
    rw [Real.rpow_neg a0.le]; ring
  simp only [Function.comp_apply, e1, e2] at ha
  have am : 0 < a ^ m := pow_pos a0 m
  rw [inv_mul_lt_iff₀ am, mul_one] at ha
  exact ha.le

/-- **C7, the numbers.** If `q² ≥ 16 (K+5) s_μ log(1/a)` and `s_μ g² ≤ a^c`, the mass of the bad noise is
at most `a^{K+1}` for small `a`; `a₀` depends on `K`, `c`, `C` only. -/
theorem noise_small {D : Gauge G} (hK : KernelFacts D) {d : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : GaussTail D d C) (hb : DistBridge Lg d) (K : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a < a0 → ∀ (n : Lat3.Tor) [∀ i, NeZero (n i)],
      (cells n : ℝ) ≤ a ^ (-4 : ℤ) →
      ∀ (s : Fin 3 → ℝ) (g q : ℝ), 0 < g → 0 ≤ q → (∀ μ, 0 < s μ) → (∀ μ, s μ * g ^ 2 ≤ a ^ c) →
      (∀ μ, 16 * ((K : ℝ) + 5) * s μ * Real.log (1 / a) ≤ q ^ 2) →
      noiseLaw D n s g (badNoise Lg n q g) ≤ ENNReal.ofReal (a ^ (K + 1)) := by
  have h1 : ∀ᶠ a : ℝ in 𝓝[>] 0, a ^ c ≤ 1 / 4 := by
    have : Tendsto (fun a : ℝ => a ^ c) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto
      rw [Real.zero_rpow hc.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact this.eventually (ge_mem_nhds (by norm_num))
  have h3 : ∀ᶠ a : ℝ in 𝓝[>] 0, 6 * C * a ≤ 1 := by
    have : Tendsto (fun a : ℝ => 6 * C * a) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun a : ℝ => 6 * C * a) (𝓝 0) (𝓝 (6 * C * 0)) := tendsto_id.const_mul _
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact this.eventually (ge_mem_nhds zero_lt_one)
  have h4 : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ 1 :=
    (nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one))
  have all := h1.and ((exp_small c hc (K + 6)).and (h3.and h4))
  obtain ⟨a0, ha0, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 all
  refine ⟨a0, ha0, fun a a_pos a_lt n _ hn s g q hg0 hq hs hsc hqs => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := H ⟨a_pos, a_lt⟩
  refine (noise_bad Lg hK hC hg hb n s g q hg0 hq hs fun μ => (hsc μ).trans e1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have term : ∀ b : Lat3.Link n, Real.exp (-(q ^ 2 / (8 * s b.2)))
      + Real.exp (-(1 / (128 * (s b.2 * g ^ 2)))) ≤ 2 * a ^ (K + 6) := by
    intro b
    have t1 : Real.exp (-(q ^ 2 / (8 * s b.2))) ≤ a ^ (K + 6) := by
      have L0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ a_pos]; linarith)
      have h : 2 * ((K : ℝ) + 5) * Real.log (1 / a) ≤ q ^ 2 / (8 * s b.2) := by
        rw [le_div_iff₀ (by linarith [hs b.2])]
        calc 2 * ((K : ℝ) + 5) * Real.log (1 / a) * (8 * s b.2)
            = 16 * ((K : ℝ) + 5) * s b.2 * Real.log (1 / a) := by ring
          _ ≤ q ^ 2 := hqs b.2
      have h' : ((K + 6 : ℕ) : ℝ) * Real.log (1 / a) ≤ q ^ 2 / (8 * s b.2) := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ L0) h
        push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
      have e : a ^ (K + 6) = Real.exp (-(((K + 6 : ℕ) : ℝ) * Real.log (1 / a))) := by
        rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log a_pos]
      rw [e]
      exact Real.exp_le_exp.2 (neg_le_neg h')
    have t2 : Real.exp (-(1 / (128 * (s b.2 * g ^ 2)))) ≤ a ^ (K + 6) := by
      refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) e2
      have p : 0 < s b.2 * g ^ 2 := mul_pos (hs _) (pow_pos hg0 2)
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (hsc _) (by norm_num))
    linarith
  have sumle : ∑ b : Lat3.Link n, (Real.exp (-(q ^ 2 / (8 * s b.2)))
      + Real.exp (-(1 / (128 * (s b.2 * g ^ 2))))) ≤ (cells n : ℝ) * 3 * (2 * a ^ (K + 6)) := by
    refine (Finset.sum_le_sum fun b _ => term b).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, card_link, nsmul_eq_mul]
    push_cast; ring
  have ca : (cells n : ℝ) * a ^ 4 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hn (pow_nonneg a_pos.le 4)
    refine this.trans_eq ?_
    rw [zpow_neg]
    exact inv_mul_cancel₀ (pow_ne_zero _ a_pos.ne')
  calc C * ∑ b : Lat3.Link n, (Real.exp (-(q ^ 2 / (8 * s b.2)))
        + Real.exp (-(1 / (128 * (s b.2 * g ^ 2)))))
      ≤ C * ((cells n : ℝ) * 3 * (2 * a ^ (K + 6))) := mul_le_mul_of_nonneg_left sumle hC
    _ = ((cells n : ℝ) * a ^ 4) * (6 * C * a) * a ^ (K + 1) := by ring
    _ ≤ 1 * 1 * a ^ (K + 1) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ca e3 ?_ zero_le_one) (pow_nonneg a_pos.le _)
        exact mul_nonneg (mul_nonneg (by norm_num) hC) a_pos.le
    _ = a ^ (K + 1) := by rw [one_mul, one_mul]

/-! ### The event `t = 1` of `chain_loss` -/

theorem upTo_one_diff (θ : Bool) {tl : Tail} (hd : Head tl) (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ) :
    upTo Lg θ hd q0 g0 qh g1 q g 1 \ ev Lg θ hd q0 g0 qh g1 q g 1
      ⊆ univ ×ˢ (if θ then ∅ else badNoise Lg (tl.m 0) qh g1) := by
  rintro x ⟨-, h⟩
  refine ⟨mem_univ _, ?_⟩
  cases θ
  · simp only [ev, Bool.false_eq_true, if_false] at h ⊢
    exact noiseOK_compl_subset Lg _ _ _ h
  · simp only [ev, if_true] at h
    exact absurd (mem_univ x) h

/-- The measure of the event `t = 1` under `ν₀ ⊗ noise` is at most `a^{K+1}` times the mass of `ν₀`. -/
theorem event_one {D : Gauge G} (hK : KernelFacts D) {d : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : GaussTail D d C) (hb : DistBridge Lg d) (K : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a < a0 → ∀ (θ : Bool) (tl : Tail) (hd : Head tl),
      (cells (tl.m 0) : ℝ) ≤ a ^ (-4 : ℤ) →
      ∀ (s : Fin 3 → ℝ) (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ), 0 < g1 → 0 ≤ qh → (∀ μ, 0 < s μ) →
      (∀ μ, s μ * g1 ^ 2 ≤ a ^ c) → (∀ μ, 16 * ((K : ℝ) + 5) * s μ * Real.log (1 / a) ≤ qh ^ 2) →
      ∀ ν0 : Measure (Lat3.Conf (n3 hd.L hd.Nt) G),
        (ν0.prod (noiseLaw D (tl.m 0) s g1))
            (upTo Lg θ hd q0 g0 qh g1 q g 1 \ ev Lg θ hd q0 g0 qh g1 q g 1)
          ≤ ENNReal.ofReal (a ^ (K + 1)) * ν0 univ := by
  obtain ⟨a0, ha0, H⟩ := noise_small Lg hK hC hg hb K c hc
  refine ⟨a0, ha0, fun a a_pos a_lt θ tl hd hn s q0 g0 qh g1 q g hg1 hqh hs hsc hqs ν0 => ?_⟩
  have h := H a a_pos a_lt (tl.m 0) hn s g1 qh hg1 hqh hs hsc hqs
  have pos : ∀ μ, 0 < s μ * g1 ^ 2 := fun μ => mul_pos (hs μ) (pow_pos hg1 2)
  haveI := noise_prob hK (tl.m 0) s g1 pos
  haveI : SigmaFinite (noiseLaw D (tl.m 0) s g1) := by unfold noiseLaw; infer_instance
  refine (measure_mono (upTo_one_diff Lg θ hd q0 g0 qh g1 q g)).trans ?_
  rw [Measure.prod_prod, mul_comm]
  refine mul_le_mul_left ?_ (ν0 univ) |>.trans_eq rfl
  cases θ
  · simpa using h
  · simp

/-! ### `U(1)` and `SU(2)` -/

theorem gaussTail_U1 : GaussTail U1 UVLean.Gauss.dist1 2 := fun t ht _ g => gauss_U1 t ht g

theorem gaussTail_SU2 : ∃ C : ℝ, 0 ≤ C ∧ GaussTail SU2 UVLean.Gauss.dist2 C := by
  obtain ⟨C, hC⟩ := GaussSU2_true
  refine ⟨max C 0, le_max_right _ _, fun t ht ht4 g => (hC t ht ht4 g).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (kernel_SU2.pos _ (by linarith) g).le

/-- The bridge for `U(1)`: `‖Log z‖ = |arg z|` everywhere. -/
theorem bridge_U1 : DistBridge Lat3.lieU1 UVLean.Gauss.dist1 where
  log_le g _ := le_of_eq (Real.norm_eq_abs _)
  chord_le g := norm_sub_one_le_dist1 g

/-- The bridge for `SU(2)`: on the chart `‖Log g‖ = 2 arccos (re g)`. -/
theorem bridge_SU2 : DistBridge Lat3.lieSU2 UVLean.Gauss.dist2 where
  log_le g hg := le_of_eq (Lat3.LieSU2.norm_logq hg)
  chord_le g := norm_sub_one_le_dist2 g

end UVLean.Rp
