/- Session C, job C5a: the volume of the set where every plaquette cost is small. -/
import LongTable.Rp18

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain

set_option linter.unusedSectionVars false

/-! ### A triangular system of factors -/

theorem lintegral_triangular {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (r : ι → ℕ) (f : ι → (ι → X) → ℝ≥0∞)
    (hf : ∀ e, Measurable (f e)) (K : ℝ≥0∞) (S : Finset ι)
    (hdep : ∀ e ∈ S, ∀ x y : ι → X, x e = y e → (∀ i, i ∉ S ∨ r i < r e → x i = y i) → f e x = f e y)
    (hint : ∀ e ∈ S, ∀ x : ι → X, ∫⁻ u, f e (Function.update x e u) ∂μ ≤ K) :
    ∫⁻ x, ∏ e ∈ S, f e x ∂(Measure.pi fun _ : ι => μ) ≤ K ^ S.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨e, he, hmax⟩ := S.exists_max_image r h
    set S' := S.erase e with hS'
    have mS : ∀ T : Finset ι, Measurable (fun x => ∏ e ∈ T, f e x) := fun T =>
      Finset.measurable_prod T fun i _ => hf i
    have indep : ∀ e' ∈ S', ∀ (x : ι → X) (u : X), f e' (Function.update x e u) = f e' x := by
      intro e' he' x u
      obtain ⟨ne, heS⟩ := Finset.mem_erase.1 he'
      refine hdep e' heS _ _ (Function.update_of_ne ne _ _) fun i hi => ?_
      refine Function.update_of_ne ?_ _ _
      rintro rfl
      rcases hi with hi | hi
      · exact hi he
      · exact absurd (hmax e' heS) (not_le.2 hi)
    set g : (ι → X) → ℝ≥0∞ := fun x => ∏ e ∈ S, f e x with hg
    set G : (ι → X) → ℝ≥0∞ := fun x => ∫⁻ u, g (Function.update x e u) ∂μ with hG
    have mg : Measurable g := mS S
    have mG : Measurable G := by
      have : Measurable (fun p : (ι → X) × X => g (Function.update p.1 e p.2)) :=
        mg.comp measurable_update'
      exact this.lintegral_prod_right'
    have Gi : ∀ (x : ι → X) (u : X), G (Function.update x e u) = G x := by
      intro x u
      simp only [hG, Function.update_idem]
    have eq : ∫⁻ x, g x ∂(Measure.pi fun _ : ι => μ) = ∫⁻ x, G x ∂(Measure.pi fun _ : ι => μ) := by
      have x0 : ι → X := by
        have : Nonempty X := nonempty_of_isProbabilityMeasure μ
        exact fun _ => Classical.choice this
      rw [lintegral_eq_lmarginal_univ x0, lintegral_eq_lmarginal_univ x0,
        lmarginal_erase' (μ := fun _ : ι => μ) g mg (Finset.mem_univ e),
        lmarginal_erase' (μ := fun _ : ι => μ) G mG (Finset.mem_univ e)]
      have : (fun x : ι → X => ∫⁻ u, G (Function.update x e u) ∂μ) = G := by
        funext x
        simp only [Gi, lintegral_const, measure_univ, mul_one]
      rw [this]
    have Gle : ∀ x, G x ≤ K * ∏ e' ∈ S', f e' x := by
      intro x
      have e1 : ∀ u, g (Function.update x e u) = (∏ e' ∈ S', f e' x) * f e (Function.update x e u) := by
        intro u
        simp only [hg]
        rw [← Finset.prod_erase_mul S _ he, ← hS',
          Finset.prod_congr rfl fun e' he' => indep e' he' x u]
      simp only [hG, e1]
      rw [lintegral_const_mul _ (f := fun u => f e (Function.update x e u))
        ((hf e).comp (measurable_update x)), mul_comm K]
      exact mul_le_mul_right (hint e he x) _ |>.trans_eq rfl
    have ih' := ih S' (Finset.erase_ssubset he) (fun e' he' x y h1 h2 => by
      refine hdep e' (Finset.mem_of_mem_erase he') x y h1 fun i hi => h2 i ?_
      rcases hi with hi | hi
      · exact Or.inl fun h => hi (Finset.mem_of_mem_erase h)
      · exact Or.inr hi) (fun e' he' x => hint e' (Finset.mem_of_mem_erase he') x)
    have card : S.card = S'.card + 1 := (Finset.card_erase_add_one he).symm
    calc ∫⁻ x, g x ∂(Measure.pi fun _ : ι => μ)
        ≤ ∫⁻ x, K * ∏ e' ∈ S', f e' x ∂(Measure.pi fun _ : ι => μ) := by
          rw [eq]; exact lintegral_mono Gle
      _ = K * ∫⁻ x, ∏ e' ∈ S', f e' x ∂(Measure.pi fun _ : ι => μ) := lintegral_const_mul _ (mS S')
      _ ≤ K * K ^ S'.card := mul_le_mul_right ih' _ |>.trans_eq rfl
      _ = K ^ S.card := by rw [card, pow_succ']

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-! ### The one-link integral -/

/-- `∫ exp(-ρ² ‖g - 1‖²/σ²) ≤ C σ^{D₀}` for `σ ≤ 1`. -/
theorem link_gauss {D : Gauge G} {d : G → ℝ} {D0 : ℕ} (hK : KernelFacts D) (hF : HeatFacts D d D0)
    (Lg : Lat3.LieData G) (Kd : ℝ) (Kd0 : 0 < Kd) (hd : ∀ g, d g ≤ Kd * Lg.dist1 g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      ∫ g, Real.exp (-(Lg.ρ ^ 2 * Lg.dist1 g ^ 2 / σ ^ 2)) ∂(haarP G) ≤ C * σ ^ D0 := by
  obtain ⟨Ce, hCe, he⟩ := hF.two_sided
  obtain ⟨Cf0, hCf0, hf⟩ := hF.diag
  have ρ0 := Lg.ρ_pos
  set A : ℝ := max 1 (Ce * max 1 Cf0 * (32 * Ce) ^ ((D0 : ℝ) / 2)) with hAd
  have A1 : 1 ≤ A := le_max_left _ _
  set k : ℝ := Kd ^ 2 / (32 * Lg.ρ ^ 2) with hk
  have k0 : 0 < k := by positivity
  set σ0 : ℝ := min 1 (min (1 / (4 * k)) (1 / (128 * Ce * k))) with hσ0
  have σ00 : 0 < σ0 := lt_min one_pos (lt_min (by positivity) (by positivity))
  set C : ℝ := max (max 1 (A * (Real.sqrt k) ^ D0)) ((σ0⁻¹) ^ D0) with hC
  refine ⟨C, (le_max_left _ _).trans (le_max_left _ _), fun σ σp σ1 => ?_⟩
  have cφ : Continuous (fun g => Real.exp (-(Lg.ρ ^ 2 * Lg.dist1 g ^ 2 / σ ^ 2))) :=
    (((continuous_const.mul (Lg.dist1_cont.pow 2)).div_const _).neg).rexp
  by_cases h : σ ≤ σ0
  · set τ : ℝ := k * σ ^ 2 with hτ
    have τ0 : 0 < τ := by positivity
    have s2 : σ ^ 2 ≤ σ0 := by
      have : σ ^ 2 ≤ σ := by
        rw [sq]; exact mul_le_of_le_one_left σp.le σ1
      exact this.trans h
    have τ4 : τ ≤ 1 / 4 := by
      have h1 : σ0 ≤ 1 / (4 * k) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ (by positivity)).1 (s2.trans h1)
      rw [hτ]; linarith
    have t4 : 32 * Ce * τ ≤ 1 / 4 := by
      have h1 : σ0 ≤ 1 / (128 * Ce * k) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity)).1 (s2.trans h1)
      rw [hτ]; linarith [show σ ^ 2 * (128 * Ce * k) = 4 * (32 * Ce * (k * σ ^ 2)) by ring]
    have I := (heat_sizes hK hF.d_cont hCe hCf0 τ0 τ4 t4 he hf).1
    have cd := hF.d_cont
    have pt : ∀ g, Real.exp (-(Lg.ρ ^ 2 * Lg.dist1 g ^ 2 / σ ^ 2)) ≤ Real.exp (-(d g ^ 2 / (32 * τ))) := by
      intro g
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h1 := pow_le_pow_left₀ (hF.d_nonneg g) (hd g) 2
      rw [div_le_iff₀ (by positivity)]
      have e : Lg.ρ ^ 2 * Lg.dist1 g ^ 2 / σ ^ 2 * (32 * τ) = (Kd * Lg.dist1 g) ^ 2 := by
        rw [hτ, hk]; field_simp
      rw [e]; exact h1
    have cψ : Continuous (fun g => Real.exp (-(d g ^ 2 / (32 * τ)))) := by fun_prop
    refine (integral_mono (integral_contG _ cφ) (integral_contG _ cψ) pt).trans (I.trans ?_)
    have e : τ ^ ((D0 : ℝ) / 2) = (Real.sqrt k) ^ D0 * σ ^ D0 := by
      have e1 : τ ^ ((D0 : ℝ) / 2) = (Real.sqrt τ) ^ D0 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul τ0.le]; congr 1; ring
      rw [e1, hτ, Real.sqrt_mul k0.le, Real.sqrt_sq σp.le, mul_pow]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right 1 _).trans (le_max_left _ _)) (by positivity)
  · have h' : σ0 < σ := not_le.1 h
    have le1 : ∫ g, Real.exp (-(Lg.ρ ^ 2 * Lg.dist1 g ^ 2 / σ ^ 2)) ∂(haarP G) ≤ 1 := by
      have := integral_mono (integral_contG (haarP G) cφ) (integrable_const (1 : ℝ))
        (fun g => Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      simpa using this
    refine le1.trans ?_
    have h1 : 1 ≤ σ0⁻¹ * σ := by
      rw [inv_mul_eq_div, one_le_div σ00]; exact h'.le
    have h2 : 1 ≤ (σ0⁻¹) ^ D0 * σ ^ D0 := by rw [← mul_pow]; exact one_le_pow₀ h1
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### 5a -/

/-- **5a**, the statement. `n 0, n 1, n 2` are `ℓ₁, ℓ₂, ℓ₃`; `#` is the number of sites. -/
def Vol5a (Lg : Lat3.LieData G) (D0 : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : Lat3.Tor) [∀ i, NeZero (n i)], (∀ i, 2 ≤ n i) → ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    ∫ U in {U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4},
        Real.exp (-(σ ^ 2)⁻¹ * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2) ∂(Lat3.eta n G)
      ≤ (C * σ ^ D0) ^ (2 * Fintype.card (Lat3.Site n) - 2 * n 1 * n 2)

theorem vol5a_gen {D : Gauge G} {d : G → ℝ} {D0 : ℕ} (hK : KernelFacts D) (hF : HeatFacts D d D0)
    (Lg : Lat3.LieData G) (Kd : ℝ) (Kd0 : 0 < Kd) (hd : ∀ g, d g ≤ Kd * Lg.dist1 g) :
    Vol5a Lg D0 := by
  obtain ⟨C, C1, link⟩ := link_gauss hK hF Lg Kd Kd0 hd
  refine ⟨C, C1, fun n _ hn σ σp σ1 => ?_⟩
  classical
  have ρ0 := Lg.ρ_pos
  set φ : G → ℝ := fun g => Real.exp (-(Lg.ρ ^ 2 * Lg.dist1 g ^ 2 / σ ^ 2)) with hφ
  have cφ : Continuous φ := (((continuous_const.mul (Lg.dist1_cont.pow 2)).div_const _).neg).rexp
  have φ0 : ∀ g, 0 ≤ φ g := fun g => (Real.exp_pos _).le
  -- the chosen links and their plaquettes
  set S : Finset (Lat3.Link n) := Finset.univ.filter (fun l => l.2 ≠ 0 ∧ (l.1 0).val ≠ 0) with hS
  set base : Lat3.Link n → Lat3.Site n := fun l => l.1 - Lat3.ee n 0 with hbase
  set plane : Lat3.Link n → Fin 3 := fun l => if l.2 = 1 then 0 else 1 with hplane
  set f : Lat3.Link n → Lat3.Conf n G → ℝ≥0∞ := fun l U =>
    ENNReal.ofReal (φ (Lat3.hol U (base l) (plane l))) with hf
  have ch : ∀ (z : Lat3.Site n) (I : Fin 3), Continuous (fun U : Lat3.Conf n G => Lat3.hol U z I) := by
    intro z I
    unfold Lat3.hol
    fun_prop
  have mf : ∀ l, Measurable (f l) := fun l => ((cφ.comp (ch _ _)).measurable).ennreal_ofReal
  have n0 : Fact (1 < n 0) := ⟨by have := hn 0; omega⟩
  have up : ∀ l : Lat3.Link n, l.2 ≠ 0 → Lat3.planeDirs (plane l) = (0, l.2) := by
    intro l h
    obtain ⟨z, μ⟩ := l
    fin_cases μ
    · exact absurd rfl h
    · rfl
    · rfl
  have back : ∀ l : Lat3.Link n, Lat3.shift 0 (base l) = l.1 := by
    intro l; simp [Lat3.shift, hbase]
  have rank : ∀ l ∈ S, ((base l) 0).val < (l.1 0).val := by
    intro l hl
    have h := (Finset.mem_filter.1 hl).2.2
    have e : (base l) 0 = l.1 0 - 1 := by simp [hbase, Lat3.ee]
    rw [e, ZMod.val_sub (by rw [ZMod.val_one]; omega), ZMod.val_one]
    omega
  have holf : ∀ (U : Lat3.Conf n G), ∀ l ∈ S, Lat3.hol U (base l) (plane l)
      = U (base l, 0) * U l * (U (Lat3.shift l.2 (base l), 0))⁻¹ * (U (base l, l.2))⁻¹ := by
    intro U l hl
    have h := (Finset.mem_filter.1 hl).2.1
    unfold Lat3.hol
    simp only [up l h]
    rw [back]
  have hdep : ∀ l ∈ S, ∀ x y : Lat3.Conf n G, x l = y l →
      (∀ i, i ∉ S ∨ (i.1 0).val < (l.1 0).val → x i = y i) → f l x = f l y := by
    intro l hl x y h1 h2
    have a : ∀ w : Lat3.Site n, x (w, 0) = y (w, 0) := fun w =>
      h2 _ (Or.inl fun h => (Finset.mem_filter.1 h).2.1 rfl)
    have b : x (base l, l.2) = y (base l, l.2) := h2 _ (Or.inr (rank l hl))
    simp only [hf]
    rw [holf x l hl, holf y l hl, a, a, b, h1]
  have hint : ∀ l ∈ S, ∀ x : Lat3.Conf n G,
      ∫⁻ u, f l (Function.update x l u) ∂(haarP G) ≤ ENNReal.ofReal (C * σ ^ D0) := by
    intro l hl x
    have hl' := (Finset.mem_filter.1 hl).2
    have o0 : ∀ w : Lat3.Site n, (w, (0 : Fin 3)) ≠ l := by
      intro w h
      exact hl'.1 (by rw [← h])
    have o1 : (base l, l.2) ≠ l := by
      intro h
      have h1 := congrArg (fun p : Lat3.Link n => (p.1 0).val) h
      exact absurd h1 (ne_of_lt (rank l hl))
    have e : ∀ u, f l (Function.update x l u) = ENNReal.ofReal (φ (x (base l, 0) * u *
        ((x (Lat3.shift l.2 (base l), 0))⁻¹ * (x (base l, l.2))⁻¹))) := by
      intro u
      simp only [hf]
      rw [holf _ l hl, Function.update_self, Function.update_of_ne (o0 _), Function.update_of_ne (o0 _),
        Function.update_of_ne o1]
      simp only [mul_assoc]
    simp only [e]
    set a := x (base l, 0) with ha
    set b := (x (Lat3.shift l.2 (base l), 0))⁻¹ * (x (base l, l.2))⁻¹ with hb
    have c : Continuous (fun u => φ (a * u * b)) := cφ.comp ((continuous_const.mul continuous_id).mul
      continuous_const)
    rw [← ofReal_integral_eq_lintegral_ofReal (integral_contG _ c)
      (Filter.Eventually.of_forall fun _ => φ0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have inv : ∫ u, φ (a * u * b) ∂(haarP G) = ∫ u, φ u ∂(haarP G) := by
      rw [integral_mul_left_eq_self (fun v => φ (v * b)) a, integral_mul_right_eq_self φ b]
    rw [inv]
    exact link σ σp σ1
  have tri := lintegral_triangular (haarP G) (fun l : Lat3.Link n => (l.1 0).val) f mf
    (ENNReal.ofReal (C * σ ^ D0)) S hdep hint
  -- the number of chosen links
  have : IsProbabilityMeasure (Lat3.eta n G) := by unfold Lat3.eta; infer_instance
  have card : S.card = 2 * Fintype.card (Lat3.Site n) - 2 * n 1 * n 2 := by
    have e1 : S = (Finset.univ.filter (fun z : Lat3.Site n => (z 0).val ≠ 0)) ×ˢ
        (Finset.univ.filter (fun μ : Fin 3 => μ ≠ 0)) := by
      ext ⟨z, μ⟩
      simp [hS, and_comm]
    have e2 : (Finset.univ.filter (fun μ : Fin 3 => μ ≠ 0)).card = 2 := by decide
    have e3 : (Finset.univ.filter (fun z : Lat3.Site n => ¬ (z 0).val ≠ 0)).card = n 1 * n 2 := by
      have : (Finset.univ.filter (fun z : Lat3.Site n => ¬ (z 0).val ≠ 0))
          = Fintype.piFinset (fun i => if i = 0 then {0} else Finset.univ) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Fintype.mem_piFinset,
          ZMod.val_eq_zero]
        constructor
        · intro h i
          split_ifs with hi
          · subst hi; simpa using h
          · exact Finset.mem_univ _
        · intro h
          simpa using h 0
      rw [this, Fintype.card_piFinset, Fin.prod_univ_three]
      simp [ZMod.card, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
    have e4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Lat3.Site n)))
      (fun z => (z 0).val ≠ 0)
    rw [e3, Finset.card_univ] at e4
    rw [e1, Finset.card_product, e2, ← e4]
    have : 2 * n 1 * n 2 = 2 * (n 1 * n 2) := by ring
    omega
  rw [card] at tri
  -- compare the integrand with the chosen factors
  set A : Set (Lat3.Conf n G) := {U | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4} with hA
  have mA : MeasurableSet A := by
    have e : A = ⋂ z, ⋂ I, {U | Lg.dist1 (Lat3.hol U z I) < 1 / 4} := by
      ext U; simp [hA]
    rw [e]
    exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun I =>
      (isOpen_lt (Lg.dist1_cont.comp (ch z I)) continuous_const).measurableSet
  set P : Lat3.Conf n G → ℝ := fun U => ∏ l ∈ S, φ (Lat3.hol U (base l) (plane l)) with hP
  have cP : Continuous P := continuous_finsetProd _ fun l _ => cφ.comp (ch _ _)
  have P0 : ∀ U, 0 ≤ P U := fun U => Finset.prod_nonneg fun _ _ => φ0 _
  have le : ∀ U ∈ A, Real.exp (-(σ ^ 2)⁻¹ * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2) ≤ P U := by
    intro U hU
    have low : ∀ z I, Lg.ρ ^ 2 * Lg.dist1 (Lat3.hol U z I) ^ 2 ≤ ‖Lat3.Fch Lg U z I‖ ^ 2 := by
      intro z I
      have h := hU z I
      have e : Lat3.Fch Lg U z I = Lg.Log (Lat3.hol U z I) := by
        unfold Lat3.Fch Lat3.Fhol
        rw [if_pos h]
      rw [e, ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg ρ0.le (Lg.dist1_nonneg _)) ?_ 2
      have h1 := Lg.norm_Log _ h
      have x0 : 0 ≤ ‖Lg.Log (Lat3.hol U z I)‖ / (2 * Lg.ρ) := by positivity
      have h2 := Real.sin_le x0
      have h3 : Lg.dist1 (Lat3.hol U z I) ≤ ‖Lg.Log (Lat3.hol U z I)‖ / Lg.ρ := by
        have e2 : ‖Lg.Log (Lat3.hol U z I)‖ / Lg.ρ
            = 2 * (‖Lg.Log (Lat3.hol U z I)‖ / (2 * Lg.ρ)) := by field_simp
        rw [e2]; linarith
      rw [le_div_iff₀ ρ0] at h3
      linarith [mul_comm Lg.ρ (Lg.dist1 (Lat3.hol U z I))]
    -- each chosen link has its own plaquette
    have inj : Set.InjOn (fun l => (base l, plane l)) (S : Set (Lat3.Link n)) := by
      intro a ha b hb h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have pa := up a (Finset.mem_filter.1 ha).2.1
      have pb := up b (Finset.mem_filter.1 hb).2.1
      have h2' : plane a = plane b := h2
      rw [h2', pb] at pa
      have e1 : a.1 = b.1 := sub_left_inj.1 h1
      exact Prod.ext e1 (congrArg Prod.snd pa).symm
    set c : Lat3.Site n × Fin 3 → ℝ := fun p => ‖Lat3.Fch Lg U p.1 p.2‖ ^ 2 with hc
    have s1 : ∑ l ∈ S, c (base l, plane l) ≤ ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2 := by
      rw [← Fintype.sum_prod_type (f := c), ← Finset.sum_image inj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have e : P U = Real.exp (-(σ ^ 2)⁻¹ *
        ∑ l ∈ S, Lg.ρ ^ 2 * Lg.dist1 (Lat3.hol U (base l) (plane l)) ^ 2) := by
      simp only [hP, hφ]
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun l _ => ?_
      congr 1
      ring
    rw [e]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 (by positivity)))
    exact (Finset.sum_le_sum fun l _ => low _ _).trans s1
  have intP : ∫ U, P U ∂(Lat3.eta n G)
      ≤ (C * σ ^ D0) ^ (2 * Fintype.card (Lat3.Site n) - 2 * n 1 * n 2) := by
    have b0 : 0 ≤ C * σ ^ D0 := mul_nonneg (le_trans zero_le_one C1) (by positivity)
    have h : ∫⁻ U, ENNReal.ofReal (P U) ∂(Lat3.eta n G)
        ≤ ENNReal.ofReal ((C * σ ^ D0) ^ (2 * Fintype.card (Lat3.Site n) - 2 * n 1 * n 2)) := by
      rw [ENNReal.ofReal_pow b0]
      refine le_trans (le_of_eq (lintegral_congr fun U => ?_)) tri
      simp only [hP, hf]
      rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => φ0 _]
    rw [← ofReal_integral_eq_lintegral_ofReal (integral_contG _ cP) (Filter.Eventually.of_forall P0)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg b0 _)).1 h
  have iP : Integrable P (Lat3.eta n G) := integral_contG _ cP
  have h1 : ∫ U in A, Real.exp (-(σ ^ 2)⁻¹ * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2) ∂(Lat3.eta n G)
      ≤ ∫ U in A, P U ∂(Lat3.eta n G) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      iP.integrableOn ?_
    exact (ae_restrict_iff' mA).2 (Filter.Eventually.of_forall le)
  exact h1.trans ((setIntegral_le_integral iP (Filter.Eventually.of_forall P0)).trans intP)

end UVLean.Rp
