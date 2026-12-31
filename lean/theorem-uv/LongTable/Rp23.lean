/- Session C, job C6a: reflection positivity of `ν₀ ⊗ noise` for the planes of a coarser lattice. -/
import LongTable.Rp22
import LongTable.Chain4

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt

set_option linter.unusedSectionVars false

/-! ### Decimation commutes with a reflection of the coarse lattice -/

section Dec
variable {n n' : Lat3.Tor} [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ)
  (hN : ∀ i, n' i = N * n i)

/-- The coarse coordinate `a` read in the fine torus, `a ↦ N a`. -/
def emb1 (i : Fin 3) (a : ZMod (n i)) : ZMod (n' i) := ((N * a.val : ℕ) : ZMod (n' i))

include hN in
theorem N_pos : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact absurd (by rw [hN 0, h, zero_mul]) (NeZero.ne (n' 0))
  · exact h

include hN in
theorem emb1_add (i : Fin 3) (a b : ZMod (n i)) :
    emb1 (n' := n') N i (a + b) = emb1 N i a + emb1 N i b := by
  unfold emb1
  rw [← Nat.cast_add, ← ZMod.natCast_mod (N * a.val + N * b.val)]
  congr 1
  rw [← mul_add, hN i, Nat.mul_mod_mul_left, ZMod.val_add]

include hN in
theorem emb1_sub (i : Fin 3) (a b : ZMod (n i)) :
    emb1 (n' := n') N i (a - b) = emb1 N i a - emb1 N i b := by
  rw [eq_sub_iff_add_eq, ← emb1_add N hN, sub_add_cancel]

include hN in
theorem emb1_val (i : Fin 3) (a : ZMod (n i)) : (emb1 (n' := n') N i a).val = N * a.val :=
  ZMod.val_natCast_of_lt (by
    rw [hN i]; exact mul_lt_mul_of_pos_left (ZMod.val_lt a) (N_pos N hN))

theorem embSite_apply (z : Lat3.Site n) (i : Fin 3) :
    Lat3.embSite N n' z i = emb1 N i (z i) := rfl

variable {G : Type} [Group G]

theorem prod_rev_inv (a : ℕ → G) (M : ℕ) :
    ((List.range M).map fun j => (a (M - 1 - j))⁻¹).prod = (((List.range M).map a).prod)⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : (List.range (M + 1)).map (fun j => (a (M + 1 - 1 - j))⁻¹)
        = (a M)⁻¹ :: (List.range M).map (fun j => (a (M - 1 - j))⁻¹) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ _ (by simp) (List.map_congr_left fun j _ => ?_)
      show (a (M + 1 - 1 - (j + 1)))⁻¹ = _
      congr 2; omega
    rw [e, List.prod_cons, ih, List.range_succ, List.map_append, List.prod_append]
    simp [mul_inv_rev]

include hN in
/-- The fine plane that corresponds to the coarse plane `k`. -/
theorem dec_Th (i : Fin 3) (k : ZMod (n i)) (hi : 1 < n i) (U : Lat3.Conf n' G) :
    Lat3.dec N hN (Th (n := n') i (emb1 N i k) U) = Th (n := n) i k (Lat3.dec N hN U) := by
  have : Fact (1 < n i) := ⟨hi⟩
  funext l
  obtain ⟨z, μ⟩ := l
  have two : ∀ a : ZMod (n i), emb1 (n' := n') N i (2 * a) = 2 * emb1 N i a := by
    intro a; rw [two_mul, two_mul, emb1_add N hN]
  have one : emb1 (n := n) (n' := n') N i 1 = (N : ZMod (n' i)) := by
    unfold emb1; rw [ZMod.val_one, mul_one]
  by_cases hμ : μ = i
  · subst hμ
    set z' : Lat3.Site n := Function.update z μ (2 * k - 1 - z μ) with hz'
    set a : ℕ → G := fun j => U (Lat3.embSite N n' z' + j • Lat3.ee n' μ, μ) with ha
    have rhs : Th (n := n) μ k (Lat3.dec N hN U) (z, μ) = (((List.range N).map a).prod)⁻¹ := by
      simp [Th, Refl.Θ, linkRefl, invIf, Lat3.dec, ha, hz']
    rw [rhs, ← prod_rev_inv a N]
    unfold Lat3.dec
    refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
    have jN := List.mem_range.1 hj
    have fine : Th (n := n') μ (emb1 N μ k) U (Lat3.embSite N n' z + j • Lat3.ee n' μ, μ)
        = (U (Function.update (Lat3.embSite N n' z + j • Lat3.ee n' μ) μ
            (2 * emb1 N μ k - 1 - (Lat3.embSite N n' z + j • Lat3.ee n' μ) μ), μ))⁻¹ := by
      simp [Th, Refl.Θ, linkRefl, invIf]
    show Th (n := n') μ (emb1 N μ k) U (Lat3.embSite N n' z + j • Lat3.ee n' μ, μ) = (a (N - 1 - j))⁻¹
    rw [fine]
    simp only [ha]
    refine congrArg (fun w => (U (w, μ))⁻¹) (funext fun b => ?_)
    by_cases hb : b = μ
    · subst hb
      rw [Function.update_self]
      simp only [Pi.add_apply, Pi.smul_apply, Lat3.ee, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Pi.single_eq_same, mul_one,
        embSite_apply, hz', Function.update_self]
      rw [emb1_sub N hN, emb1_sub N hN, two, one, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    · rw [Function.update_of_ne hb]
      simp only [Pi.add_apply, Pi.smul_apply, Lat3.ee, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Pi.single_eq_of_ne hb, mul_zero, add_zero,
        embSite_apply, hz', Function.update_of_ne hb]
  · set z' : Lat3.Site n := Function.update z i (2 * k - z i) with hz'
    have rhs : Th (n := n) i k (Lat3.dec N hN U) (z, μ) = Lat3.dec N hN U (z', μ) := by
      simp [Th, Refl.Θ, linkRefl, invIf, hμ, hz']
    rw [rhs]
    unfold Lat3.dec
    refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
    have fine : Th (n := n') i (emb1 N i k) U (Lat3.embSite N n' z + j • Lat3.ee n' μ, μ)
        = U (Function.update (Lat3.embSite N n' z + j • Lat3.ee n' μ) i
            (2 * emb1 N i k - (Lat3.embSite N n' z + j • Lat3.ee n' μ) i), μ) := by
      simp [Th, Refl.Θ, linkRefl, invIf, hμ]
    show Th (n := n') i (emb1 N i k) U (Lat3.embSite N n' z + j • Lat3.ee n' μ, μ) = _
    rw [fine]
    refine congrArg (fun w => U (w, μ)) (funext fun b => ?_)
    have iμ : i ≠ μ := Ne.symm hμ
    by_cases hb : b = i
    · subst hb
      rw [Function.update_self]
      simp only [Pi.add_apply, Pi.smul_apply, Lat3.ee, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Pi.single_eq_of_ne iμ, mul_zero, add_zero,
        embSite_apply, hz', Function.update_self]
      rw [emb1_sub N hN, two]
    · rw [Function.update_of_ne hb]
      simp only [Pi.add_apply, embSite_apply, hz', Function.update_of_ne hb]

include hN in
/-- The fine links of a coarse link of the closed side are in the fine closed side. -/
theorem closed_fine (i : Fin 3) (k : ZMod (n i)) (h : ℕ) (hn : n i = 2 * h)
    (hn' : n' i = 2 * (N * h)) (l : Lat3.Link n) (hl : (linkPos i k h hn).closed l)
    (j : ℕ) (hj : j < N) :
    (linkPos (n := n') i (emb1 N i k) (N * h) hn').closed
      (Lat3.embSite N n' l.1 + j • Lat3.ee n' l.2, l.2) := by
  obtain ⟨z, μ⟩ := l
  obtain ⟨h1, h2⟩ := hl
  have d : (z i - k).val ≤ h := h1
  have N0 := N_pos N hN
  by_cases hμ : μ = i
  · subst hμ
    have d' : (z μ - k).val < h := h2 (by simp [linkRefl])
    have e : (Lat3.embSite N n' z + j • Lat3.ee n' μ) μ - emb1 N μ k
        = emb1 N μ (z μ - k) + (j : ZMod (n' μ)) := by
      rw [emb1_sub N hN]
      simp only [Pi.add_apply, Pi.smul_apply, Lat3.ee, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Pi.single_eq_same, mul_one,
        embSite_apply]
      ring
    have lt : N * (z μ - k).val + j < N * h := by
      have := Nat.mul_le_mul_left N (show (z μ - k).val + 1 ≤ h by omega)
      rw [mul_add, mul_one] at this; omega
    have v : (emb1 (n' := n') N μ (z μ - k) + (j : ZMod (n' μ))).val = N * (z μ - k).val + j := by
      have e2 : emb1 (n' := n') N μ (z μ - k) + (j : ZMod (n' μ))
          = ((N * (z μ - k).val + j : ℕ) : ZMod (n' μ)) := by
        unfold emb1; push_cast; ring
      rw [e2, ZMod.val_natCast_of_lt (by omega)]
    refine ⟨?_, fun _ => ?_⟩
    · show ((Lat3.embSite N n' z + j • Lat3.ee n' μ) μ - emb1 N μ k).val ≤ N * h
      rw [e, v]; omega
    · show ((Lat3.embSite N n' z + j • Lat3.ee n' μ) μ - emb1 N μ k).val < N * h
      rw [e, v]; exact lt
  · have iμ : i ≠ μ := Ne.symm hμ
    have e : (Lat3.embSite N n' z + j • Lat3.ee n' μ) i - emb1 N i k = emb1 N i (z i - k) := by
      rw [emb1_sub N hN]
      simp only [Pi.add_apply, Pi.smul_apply, Lat3.ee, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Pi.single_eq_of_ne iμ, mul_zero, add_zero,
        embSite_apply]
    refine ⟨?_, fun hf => ?_⟩
    · show ((Lat3.embSite N n' z + j • Lat3.ee n' μ) i - emb1 N i k).val ≤ N * h
      rw [e, emb1_val N hN]; exact Nat.mul_le_mul_left N d
    · exact absurd (of_decide_eq_true hf) hμ

include hN in
theorem dec_closed (i : Fin 3) (k : ZMod (n i)) (h : ℕ) (hn : n i = 2 * h)
    (hn' : n' i = 2 * (N * h)) (U U' : Lat3.Conf n' G)
    (hU : ∀ l, (linkPos (n := n') i (emb1 N i k) (N * h) hn').closed l → U l = U' l)
    (l : Lat3.Link n) (hl : (linkPos i k h hn).closed l) :
    Lat3.dec N hN U l = Lat3.dec N hN U' l := by
  unfold Lat3.dec
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  exact hU _ (closed_fine N hN i k h hn hn' l hl j (List.mem_range.1 hj))

end Dec

/-! ### The noise law as a density -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem cont_heat {D : Gauge G} (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) : Continuous (D.p t) :=
  hK.cont.comp_continuous (f := fun g => (t, g)) (continuous_const.prodMk continuous_id)
    fun g => ⟨ht, mem_univ g⟩

theorem noiseLaw_eq {D : Gauge G} (hK : KernelFacts D) (n : Lat3.Tor) [∀ i, NeZero (n i)]
    (s : Fin 3 → ℝ) (g : ℝ) (hs : ∀ μ, 0 < s μ * g ^ 2) :
    noiseLaw D n s g = (Lat3.eta n G).withDensity
      fun ζ => ENNReal.ofReal (∏ b : Lat3.Link n, D.p (s b.2 * g ^ 2) (ζ b)) := by
  have c : ∀ b : Lat3.Link n, Continuous (D.p (s b.2 * g ^ 2)) := fun b => cont_heat hK (hs _)
  have p0 : ∀ (b : Lat3.Link n) z, 0 ≤ D.p (s b.2 * g ^ 2) z := fun b z => (hK.pos _ (hs _) z).le
  have fin : ∀ b : Lat3.Link n,
      IsFiniteMeasure ((haarP G).withDensity fun z => ENNReal.ofReal (D.p (s b.2 * g ^ 2) z)) :=
    fun b => isFiniteMeasure_withDensity_ofReal (integral_contG _ (c b)).2
  unfold noiseLaw
  refine Measure.pi_eq fun t ht => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht)]
  unfold Lat3.eta
  rw [Measure.restrict_pi_pi]
  have one : ∀ b : Lat3.Link n, ((haarP G).withDensity fun z => ENNReal.ofReal (D.p (s b.2 * g ^ 2) z)) (t b)
      = ENNReal.ofReal (∫ z, D.p (s b.2 * g ^ 2) z ∂((haarP G).restrict (t b))) := by
    intro b
    rw [withDensity_apply _ (ht b), ofReal_integral_eq_lintegral_ofReal
      (integral_contG _ (c b)).restrict (Filter.Eventually.of_forall (p0 b))]
  simp only [one]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun b _ => integral_nonneg (p0 b)),
    ← integral_fintype_prod_eq_prod]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (Filter.Eventually.of_forall
    fun x => Finset.prod_nonneg fun b _ => p0 b _)).symm
  rw [← Measure.restrict_pi_pi]
  have cP : Continuous (fun x : Lat3.Link n → G => ∏ b, D.p (s b.2 * g ^ 2) (x b)) :=
    continuous_finsetProd _ fun b _ => (c b).comp (continuous_apply b)
  exact (cP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict

/-! ### 6a -/

/-- One factor of the joint density of `(U, V)`, `V = W·ζ`: `p_{s g²}(W_b⁻¹ V_b)`. -/
noncomputable def nf (D : Gauge G) {n : Lat3.Tor} (s : Fin 3 → ℝ) (g : ℝ) (W V : Lat3.Conf n G)
    (b : Lat3.Link n) : ℝ :=
  D.p (s b.2 * g ^ 2) ((W b)⁻¹ * V b)

theorem nf_Th {D : Gauge G} (hK : KernelFacts D) {n : Lat3.Tor} [∀ i, NeZero (n i)] (s : Fin 3 → ℝ)
    (g : ℝ) (i : Fin 3) (k : ZMod (n i)) (W V : Lat3.Conf n G) (b : Lat3.Link n) :
    nf D s g (Th i k W) (Th i k V) b = nf D s g W V ((linkRefl i k).σ b) := by
  unfold nf
  have dir : ((linkRefl i k).σ b).2 = b.2 := rfl
  rw [dir]
  show D.p _ ((invIf ((linkRefl i k).flip b) (W ((linkRefl i k).σ b)))⁻¹
    * invIf ((linkRefl i k).flip b) (V ((linkRefl i k).σ b))) = _
  generalize W ((linkRefl i k).σ b) = a
  generalize V ((linkRefl i k).σ b) = c
  cases (linkRefl i k).flip b
  · rfl
  · simp only [invIf, if_true, inv_inv]
    have e : a * c⁻¹ = a * (a⁻¹ * c)⁻¹ * a⁻¹ := by group
    rw [e, hK.conj, hK.symm]

/-- The change of variables `V = W ζ`. -/
theorem noise_change {D : Gauge G} (hK : KernelFacts D) {n : Lat3.Tor} [∀ i, NeZero (n i)]
    (s : Fin 3 → ℝ) (g : ℝ) (hs : ∀ μ, 0 < s μ * g ^ 2) (W : Lat3.Conf n G) (Ψ : Lat3.Conf n G → ℝ) :
    ∫ ζ, Ψ (W * ζ) ∂(noiseLaw D n s g) = ∫ V, (∏ b, nf D s g W V b) * Ψ V ∂(Lat3.eta n G) := by
  have m1 : Measurable (fun ζ : Lat3.Conf n G => ∏ b, D.p (s b.2 * g ^ 2) (ζ b)) :=
    (continuous_finsetProd _ fun b _ => (cont_heat hK (hs _)).comp (continuous_apply b)).measurable
  rw [noiseLaw_eq hK n s g hs, integral_withDensity_eq_integral_toReal_smul m1.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have inv : (Lat3.eta n G).IsMulLeftInvariant := by
    unfold Lat3.eta
    exact inferInstanceAs (Measure.IsMulLeftInvariant (Measure.pi fun _ : Lat3.Link n => haarP G))
  rw [← integral_mul_left_eq_self (μ := Lat3.eta n G)
    (fun V => (∏ b, nf D s g W V b) * Ψ V) W]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  have e : (∏ b, nf D s g W (W * ζ) b) = ∏ b, D.p (s b.2 * g ^ 2) (ζ b) := by
    refine Finset.prod_congr rfl fun b _ => ?_
    unfold nf
    rw [Pi.mul_apply, inv_mul_cancel_left]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun b _ => (hK.pos _ (hs _) _).le), e]

/-- The joint density is (plane factors) × (side factors) × (reflected side factors). -/
theorem split_dens {D : Gauge G} (hK : KernelFacts D) {n : Lat3.Tor} [∀ i, NeZero (n i)]
    (s : Fin 3 → ℝ) (g : ℝ) (i : Fin 3) (k : ZMod (n i)) (sp : Split (linkRefl i k))
    (W V : Lat3.Conf n G) :
    (∏ b, nf D s g W V b)
      = (∏ b ∈ Finset.univ.filter sp.Z, nf D s g W V b)
        * (∏ b ∈ Finset.univ.filter sp.Q, nf D s g W V b)
        * ∏ b ∈ Finset.univ.filter sp.Q, nf D s g (Th i k W) (Th i k V) b := by
  classical
  have e3 : (∏ b ∈ Finset.univ.filter sp.Q, nf D s g (Th i k W) (Th i k V) b)
      = ∏ b ∈ Finset.univ.filter (fun b => ¬ sp.Z b ∧ ¬ sp.Q b), nf D s g W V b := by
    simp only [nf_Th hK]
    refine Finset.prod_nbij' (linkRefl i k).σ (linkRefl i k).σ ?_ ?_ ?_ ?_ ?_
    · intro b hb
      have hb' := (Finset.mem_filter.1 hb).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, sp.swap b hb'⟩
    · intro b hb
      have hb' := (Finset.mem_filter.1 hb).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, sp.cover b hb'.1 hb'.2⟩
    · intro b _; exact (linkRefl i k).invol b
    · intro b _; exact (linkRefl i k).invol b
    · intro b _; rfl
  rw [e3, ← Finset.prod_filter_mul_prod_filter_not Finset.univ sp.Z, mul_assoc]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun b => ¬ sp.Z b) sp.Q]
  congr 1
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun x => x.2, fun x => ⟨fun z => sp.disj b z x, x⟩⟩
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem cont_nfprod {D : Gauge G} (hK : KernelFacts D) {n : Lat3.Tor} [∀ i, NeZero (n i)]
    (s : Fin 3 → ℝ) (g : ℝ) (hs : ∀ μ, 0 < s μ * g ^ 2) (S : Finset (Lat3.Link n)) :
    Continuous (fun q : Lat3.Conf n G × Lat3.Conf n G => ∏ b ∈ S, nf D s g q.1 q.2 b) := by
  refine continuous_finsetProd _ fun b _ => ?_
  unfold nf
  exact (cont_heat hK (hs _)).comp (((continuous_apply b).comp continuous_fst).inv.mul
    ((continuous_apply b).comp continuous_snd))

/-- Splitting the coarse variables `V` into the planes and the two sides. -/
theorem coarse_split {D : Gauge G} (hK : KernelFacts D) {n : Lat3.Tor} [∀ i, NeZero (n i)]
    (s : Fin 3 → ℝ) (g : ℝ) (hs : ∀ μ, 0 < s μ * g ^ 2) (i : Fin 3) (k : ZMod (n i)) (h : ℕ)
    (hn : n i = 2 * h) (W : Lat3.Conf n G) (F1 F2 : Lat3.Conf n G → ℝ) (m1 : Measurable F1)
    (m2 : Measurable F2) (c : ℝ) (b1 : ∀ V, |F1 V| ≤ c) (b2 : ∀ V, |F2 V| ≤ c)
    (s1 : ∀ V V', (∀ l, (linkPos i k h hn).closed l → V l = V' l) → F1 V = F1 V')
    (s2 : ∀ V V', (∀ l, (linkPos i k h hn).closed l → V l = V' l) → F2 V = F2 V') :
    ∫ V, (∏ b, nf D s g W V b) * (F1 V * F2 (Th i k V)) ∂(Lat3.eta n G)
      = ∫ z : {v // (linkPos i k h hn).split.Z v} → G,
          (∏ b ∈ Finset.univ.filter (linkPos i k h hn).split.Z,
              nf D s g W (extS (linkPos i k h hn).split z 1) b)
          * ((∫ q, (∏ b ∈ Finset.univ.filter (linkPos i k h hn).split.Q,
                  nf D s g W (extS (linkPos i k h hn).split z q) b)
                * F1 (extS (linkPos i k h hn).split z q) ∂(Measure.pi fun _ => haarP G))
            * ∫ q, (∏ b ∈ Finset.univ.filter (linkPos i k h hn).split.Q,
                  nf D s g (Th i k W) (extS (linkPos i k h hn).split z q) b)
                * F2 (extS (linkPos i k h hn).split z q) ∂(Measure.pi fun _ => haarP G))
          ∂(Measure.pi fun _ => haarP G) := by
  classical
  have cZ := cont_nfprod (G := G) hK s g hs (Finset.univ.filter (linkPos i k h hn).split.Z)
  have cQ := cont_nfprod (G := G) hK s g hs (Finset.univ.filter (linkPos i k h hn).split.Q)
  have pcl : ∀ l, (linkPos i k h hn).split.Z l ∨ (linkPos i k h hn).split.Q l →
      (linkPos i k h hn).split.Z l ∨ (linkPos i k h hn).split.Q l := fun _ x => x
  have cl := fun l => (linkPos i k h hn).closed_of (v := l)
  have SD := fun V => split_dens hK s g i k (linkPos i k h hn).split W V
  have mext := meas_extS (G := G) (linkPos i k h hn).split
  have mp := mp_Φ (G := G) (linkPos i k h hn).split
  revert cZ cQ cl SD mext mp
  generalize (linkPos i k h hn).split = sp
  intro cZ cQ cl SD mext mp
  set ρZ : Lat3.Conf n G → Lat3.Conf n G → ℝ :=
    fun W V => ∏ b ∈ Finset.univ.filter sp.Z, nf D s g W V b with hρZ
  set ρQ : Lat3.Conf n G → Lat3.Conf n G → ℝ :=
    fun W V => ∏ b ∈ Finset.univ.filter sp.Q, nf D s g W V b with hρQ
  change Continuous (fun q : Lat3.Conf n G × Lat3.Conf n G => ρZ q.1 q.2) at cZ
  change Continuous (fun q : Lat3.Conf n G × Lat3.Conf n G => ρQ q.1 q.2) at cQ
  change ∀ V, (∏ b, nf D s g W V b) = ρZ W V * ρQ W V * ρQ (Th i k W) (Th i k V) at SD
  change _ = ∫ z, ρZ W (extS sp z 1) * ((∫ q, ρQ W (extS sp z q) * F1 (extS sp z q) ∂_)
    * ∫ q, ρQ (Th i k W) (extS sp z q) * F2 (extS sp z q) ∂_) ∂_
  set TW : Lat3.Conf n G := Th i k W with hTW
  set H : ({v // sp.Z v} → G) × ({v // sp.Q v} → G) × ({v // sp.Q v} → G) → ℝ := fun t =>
    ρZ W (extS sp t.1 1) * ((ρQ W (extS sp t.1 t.2.1) * F1 (extS sp t.1 t.2.1))
      * (ρQ TW (extS sp t.1 t.2.2) * F2 (extS sp t.1 t.2.2))) with hH
  have key : ∀ V : Lat3.Conf n G,
      (∏ b, nf D s g W V b) * (F1 V * F2 (Th i k V)) = H (Φ sp V) := by
    intro V
    set z := (Φ (G := G) sp V).1 with hz
    set q := (Φ (G := G) sp V).2.1 with hq
    set q' := (Φ (G := G) sp V).2.2 with hq'
    have e1 : ∀ v, sp.Z v ∨ sp.Q v → V v = extS sp z q v := by
      intro v hv
      unfold extS
      by_cases a : sp.Z v
      · simp [a, hz, Φ]
      · have b := hv.resolve_left a
        simp [a, b, hq, Φ]
    have e2 : ∀ v, sp.Z v ∨ sp.Q v → Th i k V v = extS sp z q' v := by
      intro v hv
      unfold extS
      by_cases a : sp.Z v
      · have fx := sp.fixed v a
        simp only [a, dif_pos, hz, Φ]
        show invIf ((linkRefl i k).flip v) (V ((linkRefl i k).σ v)) = V v
        rw [fx.1, fx.2]; rfl
      · have b := hv.resolve_left a
        simp [a, b, hq', Φ, Th]
    have a1 : ρZ W V = ρZ W (extS sp z 1) := by
      refine Finset.prod_congr rfl fun b hb => ?_
      have hb' := (Finset.mem_filter.1 hb).2
      unfold nf
      have a0 : extS sp z q b = extS sp z 1 b := by simp only [extS, dif_pos hb']
      rw [e1 b (Or.inl hb'), a0]
    have a2 : ρQ W V = ρQ W (extS sp z q) := by
      refine Finset.prod_congr rfl fun b hb => ?_
      unfold nf
      rw [e1 b (Or.inr (Finset.mem_filter.1 hb).2)]
    have a3 : ρQ TW (Th i k V) = ρQ TW (extS sp z q') := by
      refine Finset.prod_congr rfl fun b hb => ?_
      unfold nf
      rw [e2 b (Or.inr (Finset.mem_filter.1 hb).2)]
    have a4 : F1 V = F1 (extS sp z q) := s1 _ _ (fun l hl => e1 l (cl l hl))
    have a5 : F2 (Th i k V) = F2 (extS sp z q') := s2 _ _ (fun l hl => e2 l (cl l hl))
    rw [SD, a1, a2, a3, a4, a5]
    show _ = ρZ W (extS sp z 1) * _
    ring
  have mH : Measurable H := by
    have p2 : Measurable (fun t : ({v // sp.Z v} → G) × ({v // sp.Q v} → G) × ({v // sp.Q v} → G) =>
        extS sp t.1 t.2.1) := mext.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have p3 : Measurable (fun t : ({v // sp.Z v} → G) × ({v // sp.Q v} → G) × ({v // sp.Q v} → G) =>
        extS sp t.1 t.2.2) := mext.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have p1 : Measurable (fun t : ({v // sp.Z v} → G) × ({v // sp.Q v} → G) × ({v // sp.Q v} → G) =>
        extS sp t.1 (1 : {v // sp.Q v} → G)) := mext.comp (measurable_fst.prodMk measurable_const)
    have mZ : Measurable (fun t : ({v // sp.Z v} → G) × ({v // sp.Q v} → G) × ({v // sp.Q v} → G) =>
        ρZ W (extS sp t.1 1)) := cZ.measurable.comp (measurable_const.prodMk p1)
    have mf : ∀ (W0 : Lat3.Conf n G) (F : Lat3.Conf n G → ℝ), Measurable F →
        ∀ (e : ({v // sp.Z v} → G) × ({v // sp.Q v} → G) × ({v // sp.Q v} → G) → Lat3.Conf n G),
        Measurable e → Measurable (fun t => ρQ W0 (e t) * F (e t)) := by
      intro W0 F mF e me
      exact (cQ.measurable.comp (measurable_const.prodMk me)).mul (mF.comp me)
    exact mZ.mul ((mf W F1 m1 _ p2).mul (mf TW F2 m2 _ p3))
  obtain ⟨cQb, hQb⟩ := (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn
    (f := fun q : Lat3.Conf n G × Lat3.Conf n G => ρQ q.1 q.2) cQ.continuousOn
  obtain ⟨cZb, hZb⟩ := (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn
    (f := fun q : Lat3.Conf n G × Lat3.Conf n G => ρZ q.1 q.2) cZ.continuousOn
  have bQ : ∀ U V, ‖ρQ U V‖ ≤ cQb := fun U V => hQb (U, V) ⟨mem_univ _, mem_univ _⟩
  have bZ : ∀ U V, ‖ρZ U V‖ ≤ cZb := fun U V => hZb (U, V) ⟨mem_univ _, mem_univ _⟩
  have cQ0 : 0 ≤ cQb := (norm_nonneg _).trans (bQ W W)
  have cZ0 : 0 ≤ cZb := (norm_nonneg _).trans (bZ W W)
  have c0 : 0 ≤ c := (abs_nonneg _).trans (b1 W)
  have bH : ∀ t, ‖H t‖ ≤ cZb * ((cQb * c) * (cQb * c)) := by
    intro t
    have one : ∀ (W0 V : Lat3.Conf n G) (F : Lat3.Conf n G → ℝ), (∀ V, |F V| ≤ c) →
        ‖ρQ W0 V * F V‖ ≤ cQb * c := fun W0 V F bF => by
      rw [norm_mul]
      exact mul_le_mul (bQ _ _) (bF _) (norm_nonneg _) cQ0
    simp only [hH]
    rw [norm_mul, norm_mul]
    exact mul_le_mul (bZ _ _) (mul_le_mul (one _ _ F1 b1) (one _ _ F2 b2) (norm_nonneg _)
      (by positivity)) (by positivity) cZ0
  have e3 : ∫ V, H (Φ sp V) ∂(Lat3.eta n G) = ∫ t, H t ∂((Measure.pi fun _ => haarP G).prod
      ((Measure.pi fun _ => haarP G).prod (Measure.pi fun _ => haarP G))) := by
    unfold Lat3.eta
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mH.aestronglyMeasurable]
  have iH : Integrable H ((Measure.pi fun _ => haarP G).prod
      ((Measure.pi fun _ => haarP G).prod (Measure.pi fun _ => haarP G))) :=
    Integrable.of_bound mH.aestronglyMeasurable _ (Filter.Eventually.of_forall bH)
  simp only [key]
  rw [e3, integral_prod _ iH]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [hH]
  rw [integral_const_mul, integral_prod_mul
    (f := fun q => ρQ W (extS sp z q) * F1 (extS sp z q))
    (g := fun q => ρQ TW (extS sp z q) * F2 (extS sp z q))]

/-- Positivity passes through an integral over the plane variables `z`. -/
theorem rp_glue {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] (μ : Measure X) (ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (T : X → X) (mT : Measurable T) (w : X → ℝ) (mw : Measurable w)
    (cw : ℝ) (bw : ∀ x, ‖w x‖ ≤ cw) (Side : (X → ℝ) → Prop)
    (R : ∀ A : X → ℝ, Measurable A → (∃ a, ∀ x, |A x| ≤ a) → Side A → 0 ≤ ∫ x, A x * A (T x) * w x ∂μ)
    (B G : Ω → X → ℝ) (mB : Measurable (fun q : X × Ω => B q.2 q.1))
    (mG : Measurable (fun q : X × Ω => G q.2 q.1)) (B0 : ∀ z x, 0 ≤ B z x)
    (cB cG : ℝ) (bB : ∀ z x, ‖B z x‖ ≤ cB) (bG : ∀ z x, ‖G z x‖ ≤ cG)
    (BT : ∀ z x, B z (T x) = B z x)
    (side : ∀ z, Side (fun x => Real.sqrt (B z x) * G z x)) :
    0 ≤ ∫ x, (∫ z, B z x * (G z x * G z (T x)) ∂ν) * w x ∂μ := by
  simp only [← integral_mul_const]
  have mGT : Measurable (fun q : X × Ω => G q.2 (T q.1)) :=
    mG.comp ((mT.comp measurable_fst).prodMk measurable_snd)
  have iS : Integrable (Function.uncurry fun x z => B z x * (G z x * G z (T x)) * w x) (μ.prod ν) := by
    have m : Measurable (fun q : X × Ω => B q.2 q.1 * (G q.2 q.1 * G q.2 (T q.1)) * w q.1) :=
      (mB.mul (mG.mul mGT)).mul (mw.comp measurable_fst)
    refine Integrable.of_bound m.aestronglyMeasurable (cB * (cG * cG) * cw)
      (Filter.Eventually.of_forall fun q => ?_)
    obtain ⟨x, z⟩ := q
    simp only [Function.uncurry]
    rw [norm_mul, norm_mul, norm_mul]
    have c1 : 0 ≤ cG := (norm_nonneg _).trans (bG z x)
    have c2 : 0 ≤ cB := (norm_nonneg _).trans (bB z x)
    exact mul_le_mul (mul_le_mul (bB z x) (mul_le_mul (bG z x) (bG z _) (norm_nonneg _) c1)
      (by positivity) c2) (bw x) (norm_nonneg _) (by positivity)
  rw [integral_integral_swap iS]
  refine integral_nonneg fun z => ?_
  have mA : Measurable (fun x => Real.sqrt (B z x) * G z x) :=
    ((mB.comp (measurable_id.prodMk measurable_const)).sqrt).mul
      (mG.comp (measurable_id.prodMk measurable_const))
  have bA : ∀ x, |Real.sqrt (B z x) * G z x| ≤ Real.sqrt cB * cG := by
    intro x
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt ((le_abs_self _).trans (bB z x))) (bG z x) (abs_nonneg _)
      (Real.sqrt_nonneg _)
  refine (R _ mA ⟨_, bA⟩ (side z)).trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  have sq := Real.mul_self_sqrt (B0 z x)
  simp only [BT]
  linear_combination (G z x * G z (T x) * w x) * sq

/-- **6a**, the statement, for coupling data `lam, τ, j` of `ν₀`. `W = dec N U` and `V = W·ζ`. `F` depends on
the fine links and the coarse links of one closed side. -/
def RpNoise (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) : Prop :=
  ∀ (L Nt N : ℕ) [NeZero L] [NeZero Nt] (n : Lat3.Tor) [∀ i, NeZero (n i)]
    (hN : ∀ i, n3 L Nt i = N * n i) (lam τ : ℝ) (hτ : 0 < τ) (j : ℕ) (s : Fin 3 → ℝ) (g : ℝ),
    (∀ μ, 0 < s μ * g ^ 2) →
    ∀ (i : Fin 3) (k : ZMod (n i)) (h : ℕ) (hn : n i = 2 * h)
      (F : Lat3.Conf (n3 L Nt) G → Lat3.Conf n G → ℝ),
      Measurable (fun p : Lat3.Conf (n3 L Nt) G × Lat3.Conf n G => F p.1 p.2) →
      (∃ c : ℝ, ∀ U V, |F U V| ≤ c) →
      (∀ (hn' : n3 L Nt i = 2 * (N * h)) U U' V V',
        (∀ l, (linkPos (n := n3 L Nt) i (emb1 N i k) (N * h) hn').closed l → U l = U' l) →
        (∀ l, (linkPos i k h hn).closed l → V l = V' l) → F U V = F U' V') →
      0 ≤ ∫ U, (∫ ζ, F U (fun b => Lat3.dec N hN U b * ζ b)
            * F (Th (n := n3 L Nt) i (emb1 N i k) U)
                (Th i k (fun b => Lat3.dec N hN U b * ζ b)) ∂(noiseLaw D n s g))
          * w0 D hK hP lam hτ j U ∂(Lat3.eta (n3 L Nt) G)

theorem rp_noise (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
    (hfi : ∀ g, D.f g⁻¹ = D.f g) : RpNoise D hK hP := by
  intro L Nt N _ _ n _ hN lam τ hτ j s g hs i k h hn F mF bF sF
  classical
  obtain ⟨c, hc⟩ := bF
  have h0 : 0 < h := by have := NeZero.ne (n i); omega
  have hi : 1 < n i := by omega
  have hn' : n3 L Nt i = 2 * (N * h) := by rw [hN i, hn]; ring
  have pη : ∀ m : Lat3.Tor, ∀ [∀ i, NeZero (m i)], IsProbabilityMeasure (Lat3.eta m G) := by
    intro m _; unfold Lat3.eta; infer_instance
  set W : Lat3.Conf (n3 L Nt) G → Lat3.Conf n G := fun U => Lat3.dec N hN U with hW
  have cW : Continuous W := Lat3.dec_continuous N hN
  set p := linkPos i k h hn with hp
  have cnfW : ∀ b, Continuous (fun q : Lat3.Conf (n3 L Nt) G × Lat3.Conf n G => nf D s g (W q.1) q.2 b) := by
    intro b
    unfold nf
    exact (cont_heat hK (hs _)).comp (((continuous_apply b).comp (cW.comp continuous_fst)).inv.mul
      ((continuous_apply b).comp continuous_snd))
  have cZ0' : Continuous (fun q : Lat3.Conf (n3 L Nt) G × Lat3.Conf n G =>
      ∏ b ∈ Finset.univ.filter p.split.Z, nf D s g (W q.1) q.2 b) :=
    continuous_finsetProd _ fun b _ => cnfW b
  have cQ0' : Continuous (fun q : Lat3.Conf (n3 L Nt) G × Lat3.Conf n G =>
      ∏ b ∈ Finset.univ.filter p.split.Q, nf D s g (W q.1) q.2 b) :=
    continuous_finsetProd _ fun b _ => cnfW b
  set TU : Lat3.Conf (n3 L Nt) G → Lat3.Conf (n3 L Nt) G :=
    fun U => Th (n := n3 L Nt) i (emb1 N i k) U with hTU
  have WT : ∀ U, W (TU U) = Th i k (W U) := fun U => dec_Th N hN i k hi U
  have cT : Continuous TU := by
    refine continuous_pi fun l => ?_
    show Continuous fun U : Lat3.Conf (n3 L Nt) G => invIf _ (U _)
    unfold invIf
    split_ifs
    · exact (continuous_apply _).inv
    · exact continuous_apply _
  have W_closed : ∀ U U', (∀ l, (linkPos (n := n3 L Nt) i (emb1 N i k) (N * h) hn').closed l → U l = U' l) →
      ∀ b, p.closed b → W U b = W U' b := fun U U' hU b hb =>
    dec_closed N hN i k h hn hn' U U' hU b hb
  have Zcl : ∀ b, p.split.Z b → p.closed b := by
    intro b hb
    refine ⟨?_, fun hf => ?_⟩
    · rcases hb.2 with e | e <;> omega
    · exact absurd (hb.1.symm.trans hf) Bool.false_ne_true
  have Qcl : ∀ b, p.split.Q b → p.closed b := by
    intro b hb
    exact ⟨le_of_lt hb.1, fun _ => hb.1⟩
  -- steps 1 and 2: change of variables and splitting
  have step12 : ∀ U, (∫ ζ, F U (fun b => W U b * ζ b) * F (TU U) (Th i k (fun b => W U b * ζ b))
        ∂(noiseLaw D n s g))
      = ∫ z : {v // p.split.Z v} → G,
          (∏ b ∈ Finset.univ.filter p.split.Z, nf D s g (W U) (extS p.split z 1) b)
          * ((∫ q, (∏ b ∈ Finset.univ.filter p.split.Q, nf D s g (W U) (extS p.split z q) b)
                * F U (extS p.split z q) ∂(Measure.pi fun _ => haarP G))
            * ∫ q, (∏ b ∈ Finset.univ.filter p.split.Q, nf D s g (W (TU U)) (extS p.split z q) b)
                * F (TU U) (extS p.split z q) ∂(Measure.pi fun _ => haarP G))
          ∂(Measure.pi fun _ => haarP G) := by
    intro U
    have e := noise_change hK s g hs (W U) (fun V => F U V * F (TU U) (Th i k V))
    refine e.trans ?_
    rw [WT]
    exact coarse_split hK s g hs i k h hn (W U) (F U) (F (TU U))
      (mF.comp (measurable_const.prodMk measurable_id))
      (mF.comp (measurable_const.prodMk measurable_id)) c (hc U) (hc (TU U))
      (fun V V' x => sF hn' U U V V' (fun _ _ => rfl) x)
      (fun V V' x => sF hn' _ _ V V' (fun _ _ => rfl) x)
  have mext := meas_extS (G := G) p.split
  revert step12 cZ0' cQ0' Zcl Qcl mext
  generalize p.split = sp
  intro cZ0' cQ0' Zcl Qcl step12 mext
  set ρZ : Lat3.Conf (n3 L Nt) G → Lat3.Conf n G → ℝ :=
    fun U V => ∏ b ∈ Finset.univ.filter sp.Z, nf D s g (W U) V b with hρZ
  set ρQ : Lat3.Conf (n3 L Nt) G → Lat3.Conf n G → ℝ :=
    fun U V => ∏ b ∈ Finset.univ.filter sp.Q, nf D s g (W U) V b with hρQ
  have cZ : Continuous (fun q : Lat3.Conf (n3 L Nt) G × Lat3.Conf n G => ρZ q.1 q.2) := cZ0'
  have cQ : Continuous (fun q : Lat3.Conf (n3 L Nt) G × Lat3.Conf n G => ρQ q.1 q.2) := cQ0'
  have nf0 : ∀ U V b, 0 ≤ nf D s g (W U) V b := fun U V b => (hK.pos _ (hs _) _).le
  have Z0 : ∀ U V, 0 ≤ ρZ U V := fun U V => Finset.prod_nonneg fun b _ => nf0 U V b
  set Gz : ({v // sp.Z v} → G) → Lat3.Conf (n3 L Nt) G → ℝ := fun z U =>
    ∫ q, ρQ U (extS sp z q) * F U (extS sp z q) ∂(Measure.pi fun _ => haarP G) with hGz
  set Bz : ({v // sp.Z v} → G) → Lat3.Conf (n3 L Nt) G → ℝ := fun z U => ρZ U (extS sp z 1) with hBz
  have step2 : ∀ U, (∫ ζ, F U (fun b => W U b * ζ b) * F (TU U) (Th i k (fun b => W U b * ζ b))
        ∂(noiseLaw D n s g)) = ∫ z, Bz z U * (Gz z U * Gz z (TU U)) ∂(Measure.pi fun _ => haarP G) :=
    step12
  -- step 3: apply reflection positivity of `ν₀` for each value of the plane variables
  have mGz : Measurable (fun q : Lat3.Conf (n3 L Nt) G × ({v // sp.Z v} → G) => Gz q.2 q.1) := by
    have m : Measurable (fun t : (Lat3.Conf (n3 L Nt) G × ({v // sp.Z v} → G)) × ({v // sp.Q v} → G) =>
        ρQ t.1.1 (extS sp t.1.2 t.2) * F t.1.1 (extS sp t.1.2 t.2)) := by
      have me : Measurable (fun t : (Lat3.Conf (n3 L Nt) G × ({v // sp.Z v} → G)) × ({v // sp.Q v} → G) =>
          extS sp t.1.2 t.2) := mext.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have m1 : Measurable (fun t : (Lat3.Conf (n3 L Nt) G × ({v // sp.Z v} → G)) × ({v // sp.Q v} → G) =>
          (t.1.1, extS sp t.1.2 t.2)) := (measurable_fst.comp measurable_fst).prodMk me
      exact (cQ.measurable.comp m1).mul (mF.comp m1)
    exact (m.stronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : {v // sp.Q v} => haarP G)).measurable
  have mBz : Measurable (fun q : Lat3.Conf (n3 L Nt) G × ({v // sp.Z v} → G) => Bz q.2 q.1) :=
    cZ.measurable.comp (measurable_fst.prodMk
      (mext.comp (measurable_snd.prodMk measurable_const)))
  have B0 : ∀ z U, 0 ≤ Bz z U := fun z U => Z0 _ _
  obtain ⟨cQb, hQb⟩ := (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn
    (f := fun q : Lat3.Conf (n3 L Nt) G × Lat3.Conf n G => ρQ q.1 q.2) cQ.continuousOn
  obtain ⟨cZb, hZb⟩ := (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn
    (f := fun q : Lat3.Conf (n3 L Nt) G × Lat3.Conf n G => ρZ q.1 q.2) cZ.continuousOn
  have cw := cont_w0 (L := L) (Nt := Nt) D hK hP lam hτ j (G := G)
  obtain ⟨cwb, hwb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun U : Lat3.Conf (n3 L Nt) G => w0 D hK hP lam hτ j U) cw.continuousOn
  have bGz : ∀ z U, ‖Gz z U‖ ≤ cQb * c := by
    intro z U
    have h1 := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : {v // sp.Q v} => haarP G)
      (f := fun q => ρQ U (extS sp z q) * F U (extS sp z q)) (C := cQb * c)
      (Filter.Eventually.of_forall fun q => by
        rw [norm_mul]
        have a := hQb (U, extS sp z q) ⟨mem_univ _, mem_univ _⟩
        exact mul_le_mul a (hc _ _) (norm_nonneg _) ((norm_nonneg _).trans a))
    simpa [hGz] using h1
  have bBz : ∀ z U, ‖Bz z U‖ ≤ cZb := fun z U => hZb (U, extS sp z 1) ⟨mem_univ _, mem_univ _⟩
  have Gside : ∀ z U U', (∀ l, (linkPos (n := n3 L Nt) i (emb1 N i k) (N * h) hn').closed l → U l = U' l) →
      Gz z U = Gz z U' := by
    intro z U U' hU
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    have a1 : ρQ U (extS sp z q) = ρQ U' (extS sp z q) := by
      refine Finset.prod_congr rfl fun b hb => ?_
      unfold nf
      rw [W_closed U U' hU b (Qcl b (Finset.mem_filter.1 hb).2)]
    have a2 : F U (extS sp z q) = F U' (extS sp z q) := sF hn' _ _ _ _ hU (fun _ _ => rfl)
    show ρQ U _ * F U _ = ρQ U' _ * F U' _
    rw [a1, a2]
  have Bside : ∀ z U U', (∀ l, (linkPos (n := n3 L Nt) i (emb1 N i k) (N * h) hn').closed l → U l = U' l) →
      Bz z U = Bz z U' := by
    intro z U U' hU
    refine Finset.prod_congr rfl fun b hb => ?_
    unfold nf
    rw [W_closed U U' hU b (Zcl b (Finset.mem_filter.1 hb).2)]
  have BT : ∀ z U, Bz z (TU U) = Bz z U := by
    intro z U
    refine Finset.prod_congr rfl fun b hb => ?_
    have fx := sp.fixed b (Finset.mem_filter.1 hb).2
    have e : W (TU U) b = W U b := by
      rw [WT]
      show invIf ((linkRefl i k).flip b) (W U ((linkRefl i k).σ b)) = W U b
      rw [fx.1, fx.2]; rfl
    unfold nf; rw [e]
  have pμ := pη (n3 L Nt)
  show 0 ≤ ∫ U, (∫ ζ, F U (fun b => W U b * ζ b) * F (TU U) (Th i k (fun b => W U b * ζ b))
      ∂(noiseLaw D n s g)) * w0 D hK hP lam hτ j U ∂(Lat3.eta (n3 L Nt) G)
  simp only [step2]
  refine rp_glue (Lat3.eta (n3 L Nt) G) (Measure.pi fun _ : {v // sp.Z v} => haarP G) TU cT.measurable
    (fun U => w0 D hK hP lam hτ j U) cw.measurable cwb (fun U => hwb U (mem_univ _))
    (fun A => ∀ U U', (∀ l, (linkPos (n := n3 L Nt) i (emb1 N i k) (N * h) hn').closed l → U l = U' l) →
      A U = A U')
    (fun A mA bA sA => ?_) Bz Gz mBz mGz B0 cZb (cQb * c) bBz bGz BT (fun z U U' hU => ?_)
  · obtain ⟨a, ha⟩ := bA
    exact rp_nu0 D hK hP hC hfi lam hτ j i (emb1 N i k) (N * h) hn' A mA ha sA
  · show Real.sqrt (Bz z U) * Gz z U = Real.sqrt (Bz z U') * Gz z U'
    rw [Bside z U U' hU, Gside z U U' hU]

theorem rp_noise_U1 : RpNoise U1 U1k.kernelFacts_U1 U1_plaq :=
  rp_noise U1 _ _ U1_plaqConj U1_f_inv

theorem rp_noise_SU2 : RpNoise SU2 kernel_SU2 SU2_plaq :=
  rp_noise SU2 _ _ SU2_plaqConj SU2_f_inv

end UVLean.Rp
