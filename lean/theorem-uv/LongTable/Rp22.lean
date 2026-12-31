/- Session C, job C5b: the lower bound for a gauge-invariant integral (maximal comb tree),
and the instances of 5a and 5b for U(1) and SU(2). -/
import LongTable.Rp21
import LongTable.LieU1
import LongTable.LieSU2

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain

set_option linter.unusedSectionVars false

theorem mp_update {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun p : X × (ι → X) => Function.update p.2 i p.1)
      (μ.prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) := by
  have m : Measurable (fun p : X × (ι → X) => Function.update p.2 i p.1) :=
    measurable_update'.comp measurable_swap
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  have e : (fun p : X × (ι → X) => Function.update p.2 i p.1) ⁻¹' (Set.univ.pi s)
      = s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
    ext ⟨u, x⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h1
      · simpa [hj] using h2 j
  rw [e, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun j => μ (s j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => μ (Function.update s i Set.univ j))
      (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem mp_latgact (n : Lat3.Tor) [∀ i, NeZero (n i)] (h : Lat3.Site n → G) :
    MeasurePreserving (Lat3.gact h) (Lat3.eta n G) (Lat3.eta n G) := by
  unfold Lat3.eta
  refine measurePreserving_pi (fun _ : Lat3.Link n => haarP G) (fun _ : Lat3.Link n => haarP G)
    (f := fun l x => h l.1 * x * (h (Lat3.shift l.2 l.1))⁻¹) fun l => ?_
  exact (measurePreserving_mul_right (haarP G) _).comp (measurePreserving_mul_left (haarP G) _)

/-- The links of the comb tree. -/
def combTree (n : Lat3.Tor) [∀ i, NeZero (n i)] : Finset (Lat3.Link n) :=
  Finset.univ.filter fun l =>
    (l.2 = 0 ∧ (l.1 0).val + 1 < n 0) ∨
    (l.2 = 1 ∧ (l.1 0).val = 0 ∧ (l.1 1).val + 1 < n 1) ∨
    (l.2 = 2 ∧ (l.1 0).val = 0 ∧ (l.1 1).val = 0 ∧ (l.1 2).val + 1 < n 2)

/-- Set the links of `E` to `1`. -/
def cut {n : Lat3.Tor} (E : Finset (Lat3.Link n)) [DecidablePred (· ∈ E)] (U : Lat3.Conf n G) :
    Lat3.Conf n G := fun l => if l ∈ E then 1 else U l

section Tree
variable (n : Lat3.Tor) [∀ i, NeZero (n i)]

def height (z : Lat3.Site n) : ℕ := (z 0).val + (z 1).val + (z 2).val

theorem val_succ (μ : Fin 3) (z : Lat3.Site n) (h : (z μ).val + 1 < n μ) :
    ((Lat3.shift μ z) μ).val = (z μ).val + 1 := by
  have : Fact (1 < n μ) := ⟨by omega⟩
  have e : (Lat3.shift μ z) μ = z μ + 1 := by simp [Lat3.shift, Lat3.ee]
  rw [e, ZMod.val_add_of_lt (by rw [ZMod.val_one]; exact h), ZMod.val_one]

theorem shift_other (μ ν : Fin 3) (h : ν ≠ μ) (z : Lat3.Site n) : (Lat3.shift μ z) ν = z ν := by
  simp [Lat3.shift, Lat3.ee, h]

theorem tree_height (l : Lat3.Link n) (hl : l ∈ combTree n) :
    height n (Lat3.shift l.2 l.1) = height n l.1 + 1 := by
  obtain ⟨z, μ⟩ := l
  have h := (Finset.mem_filter.1 hl).2
  have key : (z μ).val + 1 < n μ := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, _, h2⟩
    all_goals (simp only at h1; subst h1; exact h2)
  have a := val_succ n μ z key
  unfold height
  fin_cases μ
  all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at a ⊢
  · rw [a, shift_other n 0 1 (by decide), shift_other n 0 2 (by decide)]; omega
  · rw [a, shift_other n 1 0 (by decide), shift_other n 1 2 (by decide)]; omega
  · rw [a, shift_other n 2 0 (by decide), shift_other n 2 1 (by decide)]; omega

/-- Every vertex is the head of at most one tree link. -/
theorem tree_parent (a b : Lat3.Link n) (ha : a ∈ combTree n) (hb : b ∈ combTree n)
    (h : Lat3.shift a.2 a.1 = Lat3.shift b.2 b.1) : a = b := by
  have dir : ∀ c ∈ combTree n, ((Lat3.shift c.2 c.1) c.2).val ≠ 0 ∧
      (∀ ν : Fin 3, ν < c.2 → ((Lat3.shift c.2 c.1) ν).val = 0) := by
    intro c hc
    have h := (Finset.mem_filter.1 hc).2
    have key : (c.1 c.2).val + 1 < n c.2 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, _, h2⟩
      all_goals (rw [h1]; exact h2)
    refine ⟨by rw [val_succ n _ _ key]; omega, fun ν hν => ?_⟩
    rw [shift_other n _ _ (ne_of_lt hν)]
    rcases h with ⟨h1, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _⟩
    · rw [h1] at hν; exact absurd hν (Fin.not_lt_zero ν)
    · rw [h1] at hν
      have : ν = 0 := by omega
      rw [this]; exact h2
    · rw [h1] at hν
      have : ν = 0 ∨ ν = 1 := by omega
      rcases this with e | e
      · rw [e]; exact h2
      · rw [e]; exact h3
  have A := dir a ha
  have B := dir b hb
  rw [h] at A
  have d : a.2 = b.2 := by
    rcases lt_trichotomy a.2 b.2 with c | c | c
    · exact absurd (B.2 _ c) A.1
    · exact c
    · exact absurd (A.2 _ c) B.1
  rw [d] at h
  refine Prod.ext ?_ d
  exact add_right_cancel (b := Lat3.ee n b.2) h

/-- Integrating a gauge-invariant function, the tree links can be set to `1`. -/
theorem tree_fix (φ : Lat3.Conf n G → ℝ≥0∞) (mφ : Measurable φ)
    (inv : ∀ (h : Lat3.Site n → G) U, φ (Lat3.gact h U) = φ U)
    (E : Finset (Lat3.Link n)) (hE : E ⊆ combTree n) :
    ∫⁻ U, φ U ∂(Lat3.eta n G) = ∫⁻ U, φ (cut E U) ∂(Lat3.eta n G) := by
  classical
  have hp : IsProbabilityMeasure (Lat3.eta n G) := by unfold Lat3.eta; infer_instance
  have mcut : ∀ F : Finset (Lat3.Link n), Measurable (cut (G := G) F) := by
    intro F
    refine measurable_pi_iff.2 fun l => ?_
    unfold cut
    split_ifs
    · exact measurable_const
    · exact measurable_pi_apply l
  induction E using Finset.strongInduction with
  | H E ih =>
    rcases E.eq_empty_or_nonempty with h | h
    · subst h
      refine lintegral_congr fun U => congrArg φ ?_
      funext l
      show U l = if l ∈ (∅ : Finset (Lat3.Link n)) then 1 else U l
      rw [if_neg (Finset.notMem_empty l)]
    obtain ⟨e, he, hmax⟩ := E.exists_max_image (fun l => height n (Lat3.shift l.2 l.1)) h
    set E' := E.erase e with hE'
    rw [ih E' (Finset.erase_ssubset he) ((Finset.erase_subset _ _).trans hE)]
    set v : Lat3.Site n := Lat3.shift e.2 e.1 with hv
    have eT := hE he
    have hv1 := tree_height n e eT
    have tail : e.1 ≠ v := by
      intro c
      rw [← hv, ← c] at hv1
      omega
    set H : G → Lat3.Site n → G := fun u => Pi.mulSingle v u with hH
    have away : ∀ a ∈ E', a.1 ≠ v ∧ Lat3.shift a.2 a.1 ≠ v := by
      intro a ha
      obtain ⟨ne, aE⟩ := Finset.mem_erase.1 ha
      refine ⟨fun c => ?_, fun c => ne (tree_parent n a e (hE aE) eT (by rw [c]))⟩
      have h1 := hmax a aE
      have h2 := tree_height n a (hE aE)
      rw [c] at h2 h1
      change height n (Lat3.shift a.2 _) ≤ height n v at h1
      omega
    -- one gauge step
    have step : ∀ (U : Lat3.Conf n G), φ (cut E' U) = φ (cut E (Lat3.gact (H (U e)) U)) := by
      intro U
      rw [← inv (H (U e)) (cut E' U)]
      refine congrArg φ (funext fun l => ?_)
      by_cases c : l ∈ E'
      · have lE := Finset.mem_of_mem_erase c
        have a := away l c
        simp [Lat3.gact, cut, c, lE, hH, Pi.mulSingle_eq_of_ne a.1, Pi.mulSingle_eq_of_ne a.2]
      · by_cases d : l = e
        · subst d
          simp only [Lat3.gact, cut, if_neg c, if_pos he, hH]
          rw [Pi.mulSingle_eq_of_ne tail, ← hv, Pi.mulSingle_eq_same]
          group
        · have lE : l ∉ E := fun x => c (Finset.mem_erase.2 ⟨d, x⟩)
          simp [Lat3.gact, cut, c, lE]
    set ψ : Lat3.Conf n G → ℝ≥0∞ := fun U => φ (cut E U) with hψ
    have mψ : Measurable ψ := mφ.comp (mcut E)
    have ind : ∀ (h : Lat3.Site n → G) (U : Lat3.Conf n G) (u : G),
        ψ (Lat3.gact h (Function.update U e u)) = ψ (Lat3.gact h U) := by
      intro h U u
      refine congrArg φ (funext fun l => ?_)
      unfold cut
      split_ifs with c
      · rfl
      · have : l ≠ e := fun x => c (x ▸ he)
        simp [Lat3.gact, Function.update_of_ne this]
    have mF : Measurable (fun U => φ (cut E' U)) := mφ.comp (mcut E')
    have MP := mp_update (haarP G) (ι := Lat3.Link n) e
    have split : ∫⁻ U, φ (cut E' U) ∂(Lat3.eta n G)
        = ∫⁻ u, ∫⁻ U, φ (cut E' (Function.update U e u)) ∂(Lat3.eta n G) ∂(haarP G) := by
      have a := MP.lintegral_comp mF
      unfold Lat3.eta at *
      exact a.symm.trans (lintegral_prod _ ((mF.comp MP.measurable).aemeasurable))
    have inner : ∀ u, ∫⁻ U, φ (cut E' (Function.update U e u)) ∂(Lat3.eta n G)
        = ∫⁻ U, ψ U ∂(Lat3.eta n G) := by
      intro u
      have : (fun U => φ (cut E' (Function.update U e u))) = fun U => ψ (Lat3.gact (H u) U) := by
        funext U
        rw [step (Function.update U e u), Function.update_self]
        exact ind _ _ _
      rw [this]
      exact (mp_latgact n (H u)).lintegral_comp mψ
    rw [split]
    simp only [inner, lintegral_const, measure_univ, mul_one]

theorem card_tree_compl (n : Lat3.Tor) [∀ i, NeZero (n i)] :
    (combTree n)ᶜ.card = 2 * Fintype.card (Lat3.Site n) + 1 := by
  classical
  have inj : Set.InjOn (fun l => Lat3.shift l.2 l.1) (combTree n : Set (Lat3.Link n)) :=
    fun a ha b hb h => tree_parent n a b ha hb h
  have img : (combTree n).image (fun l => Lat3.shift l.2 l.1) = Finset.univ.erase 0 := by
    ext z
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨l, hl, rfl⟩ c
      have h := tree_height n l hl
      rw [c] at h
      simp [height] at h
    · intro hz
      -- the parent of `z`: go back along the first nonzero coordinate
      have key : ∀ μ : Fin 3, (z μ).val ≠ 0 → (∀ ν : Fin 3, ν < μ → (z ν).val = 0) →
          ∃ l ∈ combTree n, Lat3.shift l.2 l.1 = z := by
        intro μ h1 h2
        have h3 := ZMod.val_lt (z μ)
        have : Fact (1 < n μ) := ⟨by omega⟩
        set w : Lat3.Site n := z - Lat3.ee n μ with hw
        have wμ : (w μ).val + 1 = (z μ).val := by
          have e : w μ = z μ - 1 := by simp [hw, Lat3.ee]
          rw [e, ZMod.val_sub (by rw [ZMod.val_one]; omega), ZMod.val_one]; omega
        have wν : ∀ ν : Fin 3, ν ≠ μ → w ν = z ν := by
          intro ν hν; simp [hw, Lat3.ee, hν]
        refine ⟨(w, μ), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp [Lat3.shift, hw]⟩
        have lt : (w μ).val + 1 < n μ := by omega
        fin_cases μ
        · exact Or.inl ⟨rfl, lt⟩
        · refine Or.inr (Or.inl ⟨rfl, ?_, lt⟩)
          show (w 0).val = 0
          rw [wν 0 (show (0 : Fin 3) ≠ 1 by decide)]
          exact h2 0 (show (0 : Fin 3) < 1 by decide)
        · refine Or.inr (Or.inr ⟨rfl, ?_, ?_, lt⟩)
          · show (w 0).val = 0
            rw [wν 0 (show (0 : Fin 3) ≠ 2 by decide)]
            exact h2 0 (show (0 : Fin 3) < 2 by decide)
          · show (w 1).val = 0
            rw [wν 1 (show (1 : Fin 3) ≠ 2 by decide)]
            exact h2 1 (show (1 : Fin 3) < 2 by decide)
      by_cases a : (z 0).val = 0
      · by_cases b : (z 1).val = 0
        · by_cases c : (z 2).val = 0
          · refine absurd (funext fun i => ?_) hz
            rw [ZMod.val_eq_zero] at a b c
            fin_cases i
            exacts [a, b, c]
          · refine key 2 c fun ν hν => ?_
            have : ν = 0 ∨ ν = 1 := by omega
            rcases this with e | e
            · rw [e]; exact a
            · rw [e]; exact b
        · refine key 1 b fun ν hν => ?_
          have : ν = 0 := by omega
          rw [this]; exact a
      · exact key 0 a fun ν hν => absurd hν (Fin.not_lt_zero ν)
  have c1 : (combTree n).card = Fintype.card (Lat3.Site n) - 1 := by
    rw [← Finset.card_image_of_injOn inj, img, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  have pos : 0 < Fintype.card (Lat3.Site n) := Fintype.card_pos
  rw [Finset.card_compl, c1, Fintype.card_prod, Fintype.card_fin]
  omega

end Tree

/-! ### 5b -/

/-- **5b**, the statement. `d` is the geodesic distance to `1`. -/
def Vol5b (d : G → ℝ) (D0 : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : Lat3.Tor) [∀ i, NeZero (n i)], ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    ∀ (f : Lat3.Conf n G → ℝ) (m : ℝ), Integrable f (Lat3.eta n G) → Measurable f → (∀ U, 0 ≤ f U) →
      (∀ (h : Lat3.Site n → G) U, f (Lat3.gact h U) = f U) →
      (∀ U : Lat3.Conf n G, (∀ l, d (U l) ≤ σ) → m ≤ f U) →
      m * (σ ^ D0 / C) ^ (2 * Fintype.card (Lat3.Site n) + 1) ≤ ∫ U, f U ∂(Lat3.eta n G)

theorem vol5b_gen {D : Gauge G} {d : G → ℝ} {D0 : ℕ} (hK : KernelFacts D) (hF : HeatFacts D d D0) :
    Vol5b d D0 := by
  obtain ⟨v, v0, v1, ball⟩ := ball_vol hK hF
  set C : ℝ := 2 ^ D0 / v with hC
  have C1 : 1 ≤ C := by
    rw [hC, one_le_div v0]
    exact v1.trans (one_le_pow₀ (by norm_num))
  refine ⟨C, C1, fun n _ σ σp σ1 f m iF mf f0 inv low => ?_⟩
  classical
  have hp : IsProbabilityMeasure (Lat3.eta n G) := by unfold Lat3.eta; infer_instance
  have I0 : 0 ≤ ∫ U, f U ∂(Lat3.eta n G) := integral_nonneg f0
  by_cases m0 : m ≤ 0
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg m0 (pow_nonneg ?_ _)) I0
    exact div_nonneg (pow_nonneg σp.le _) (le_trans zero_le_one C1)
  have mpos : 0 ≤ m := (not_le.1 m0).le
  set φ : Lat3.Conf n G → ℝ≥0∞ := fun U => ENNReal.ofReal (f U) with hφ
  have mφ : Measurable φ := mf.ennreal_ofReal
  have T := tree_fix n φ mφ (fun h U => by simp only [hφ, inv]) (combTree n) (Finset.Subset.refl _)
  -- the ball
  set B : Set G := {g | d g ≤ σ} with hB
  have mB : MeasurableSet B := (isClosed_le hF.d_cont continuous_const).measurableSet
  have bvol : σ ^ D0 / C ≤ (haarP G).real B := by
    have τ0 : 0 < σ ^ 2 / 4 := by positivity
    have τ4 : σ ^ 2 / 4 ≤ 1 / 4 := by
      have : σ ^ 2 ≤ 1 := pow_le_one₀ σp.le σ1
      linarith
    have h := ball (σ ^ 2 / 4) τ0 τ4
    have sq : Real.sqrt (σ ^ 2 / 4) = σ / 2 := by
      rw [show σ ^ 2 / 4 = (σ / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    have pw : (σ ^ 2 / 4) ^ ((D0 : ℝ) / 2) = (σ / 2) ^ D0 := by
      rw [← sq, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((σ ^ 2 / 4) ^ (1 / 2 : ℝ)) D0, ← Real.rpow_mul τ0.le]
      congr 1; ring
    rw [pw, sq] at h
    have e : σ ^ D0 / C = v * (σ / 2) ^ D0 := by rw [hC, div_pow]; field_simp
    rw [e]
    refine h.trans (measureReal_mono (fun g (hg : d g ≤ σ / 2) => ?_) (measure_ne_top _ _))
    exact le_trans hg (by linarith)
  set W : Set (Lat3.Conf n G) := Set.univ.pi fun l => if l ∈ combTree n then Set.univ else B with hW
  have mW : MeasurableSet W := MeasurableSet.univ_pi fun l => by
    split_ifs
    exacts [MeasurableSet.univ, mB]
  have ηW : Lat3.eta n G W = (haarP G B) ^ (2 * Fintype.card (Lat3.Site n) + 1) := by
    rw [hW]
    unfold Lat3.eta
    rw [Measure.pi_pi, ← card_tree_compl n, ← Finset.prod_mul_prod_compl (combTree n)]
    rw [Finset.prod_eq_one (fun l hl => by rw [if_pos hl, measure_univ]), one_mul,
      Finset.prod_congr rfl (fun l hl => by rw [if_neg (Finset.mem_compl.1 hl)]),
      Finset.prod_const]
  have onW : ∀ U ∈ W, ENNReal.ofReal m ≤ φ (cut (combTree n) U) := by
    intro U hU
    refine ENNReal.ofReal_le_ofReal (low _ fun l => ?_)
    unfold cut
    split_ifs with c
    · rw [hF.d_one]; exact σp.le
    · have h := hU l (Set.mem_univ _)
      simp only [if_neg c] at h
      exact h
  have L : ENNReal.ofReal m * (haarP G B) ^ (2 * Fintype.card (Lat3.Site n) + 1)
      ≤ ∫⁻ U, φ U ∂(Lat3.eta n G) := by
    rw [T, ← ηW, ← setLIntegral_const]
    exact (setLIntegral_mono' mW onW).trans (setLIntegral_le_lintegral _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal iF (Filter.Eventually.of_forall f0)] at L
  have b : haarP G B = ENNReal.ofReal ((haarP G).real B) := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [b, ← ENNReal.ofReal_pow measureReal_nonneg, ← ENNReal.ofReal_mul mpos,
    ENNReal.ofReal_le_ofReal_iff I0] at L
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ bvol _) mpos) L
  exact div_nonneg (pow_nonneg σp.le _) (le_trans zero_le_one C1)

/-! ### U(1) and SU(2) -/

theorem vol5b_U1 : Vol5b Gauss.dist1 1 := vol5b_gen U1k.kernelFacts_U1 heatFacts_U1

theorem vol5b_SU2 : Vol5b Gauss.dist2 3 := vol5b_gen kernel_SU2 heatFacts_SU2

/-- geodesic ≤ (π/2)·chord on U(1). -/
theorem dist1_le_chord (z : Circle) : Gauss.dist1 z ≤ Real.pi / 2 * ‖(z : ℂ) - 1‖ := by
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  set a := Complex.arg (z : ℂ) with ha
  have c : ‖(z : ℂ) - 1‖ = 2 * |Real.sin (a / 2)| := by
    rw [← h, mul_comm (a : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_two]
  have a1 : |a| ≤ Real.pi := Complex.abs_arg_le_pi _
  have j := Real.mul_le_sin (x := |a| / 2) (by positivity) (by linarith)
  have s : Real.sin (|a| / 2) ≤ |Real.sin (a / 2)| := by
    rcases le_total 0 a with p | p
    · rw [abs_of_nonneg p]; exact le_abs_self _
    · rw [abs_of_nonpos p, neg_div, Real.sin_neg]; exact neg_le_abs _
  have e : 2 / Real.pi * (|a| / 2) = |a| / Real.pi := by
    field_simp
  rw [e, div_le_iff₀ Real.pi_pos] at j
  show |a| ≤ _
  rw [c]
  have := mul_le_mul_of_nonneg_left s Real.pi_pos.le
  linarith

/-- geodesic ≤ π·chord on SU(2). -/
theorem dist2_le_chord (g : S3) : Gauss.dist2 g ≤ Real.pi * ‖S3.val g - 1‖ := by
  set x : ℝ := (S3.val g).re with hx
  have hn : ‖S3.val g‖ = 1 := S3.norm_val g
  have h1 : ‖S3.val g - 1‖ ^ 2 = 2 - 2 * x := by
    have := SU2k.sq_norm_sub_one (S3.val g)
    rw [hn] at this
    rw [this]; ring
  have xb : |x| ≤ 1 := by
    have h2 : Quaternion.normSq (S3.val g) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hn, one_mul]
    rw [Quaternion.normSq_def'] at h2
    refine abs_le_of_sq_le_sq' (by
      nlinarith [sq_nonneg (S3.val g).imI, sq_nonneg (S3.val g).imJ, sq_nonneg (S3.val g).imK])
      zero_le_one |> abs_le.2
  set θ := Real.arccos x with hθ
  have θ0 : 0 ≤ θ := Real.arccos_nonneg x
  have θπ : θ ≤ Real.pi := Real.arccos_le_pi x
  have cθ : Real.cos θ = x := Real.cos_arccos (abs_le.1 xb).1 (abs_le.1 xb).2
  have s0 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [Real.pi_pos])
  have c : ‖S3.val g - 1‖ = 2 * Real.sin (θ / 2) := by
    have e : (2 * Real.sin (θ / 2)) ^ 2 = 2 - 2 * x := by
      have h3 := Real.cos_two_mul (θ / 2)
      have h4 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, cθ] at h3
      linear_combination 2 * h3 + 4 * h4
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (h1.trans e.symm)
  have j := Real.mul_le_sin (x := θ / 2) (by positivity) (by linarith)
  have e : 2 / Real.pi * (θ / 2) = θ / Real.pi := by field_simp
  rw [e, div_le_iff₀ Real.pi_pos] at j
  show 2 * θ ≤ _
  rw [c]
  linarith

theorem vol5a_U1 : Vol5a Lat3.lieU1 1 :=
  vol5a_gen U1k.kernelFacts_U1 heatFacts_U1 Lat3.lieU1 (Real.pi / 2) (by positivity) dist1_le_chord

theorem vol5a_SU2 : Vol5a Lat3.lieSU2 3 :=
  vol5a_gen kernel_SU2 heatFacts_SU2 Lat3.lieSU2 Real.pi Real.pi_pos dist2_le_chord

end UVLean.Rp
