/- Job Eb5: 5b, the good event. -/
import LongTable.Eb5d
import LongTable.Eb2d

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 UVLean.Chain MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G} {d : G → ℝ} {D0 : ℕ}

/-- one term of the martingale -/
noncomputable def term (Lg : LieData G) (τ r R : ℝ) (w : Lg.𝔤) (y a : G) : ℝ :=
  open Classical in
  if ‖Lg.Log a‖ ≤ r ∧ ‖Lg.Log y‖ ≤ R then 1 / τ * ⟪Dodd Lg (Lg.Log a) (Lg.Log y), w⟫ else 0
where Dodd (Lg : LieData G) (a y : Lg.𝔤) : Lg.𝔤 := Step.Dodd Lg a y

theorem meas_Dodd {α : Type*} [MeasurableSpace α] (f g : α → Lg.𝔤) (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => Step.Dodd Lg (f x) (g x) := by
  have me : Measurable Lg.expo := Lg.expo_cont.measurable
  have h : ∀ f' : α → Lg.𝔤, Measurable f' → Measurable fun x => Dg Lg (f' x) (g x) := by
    intro f' hf'
    unfold Dg
    exact ((Lg.Log_meas.comp ((me.comp hf').mul (me.comp hg))).sub hf').sub hg
  unfold Step.Dodd
  exact ((h f hf).sub (h _ hf.neg)).const_smul _

theorem meas_term (τ r R : ℝ) (w : Lg.𝔤) :
    Measurable (Function.uncurry (term Lg τ r R w)) := by
  have l1 : Measurable fun z : G × G => Lg.Log z.1 := Lg.Log_meas.comp measurable_fst
  have l2 : Measurable fun z : G × G => Lg.Log z.2 := Lg.Log_meas.comp measurable_snd
  unfold Function.uncurry term term.Dodd
  refine Measurable.ite ((measurableSet_le l2.norm measurable_const).inter
    (measurableSet_le l1.norm measurable_const)) ?_ measurable_const
  exact ((meas_Dodd _ _ l2 l1).inner measurable_const).const_mul _

theorem Dodd_neg (a y : Lg.𝔤) : Step.Dodd Lg (-a) y = -Step.Dodd Lg a y := by
  unfold Step.Dodd
  rw [neg_neg, ← smul_neg, neg_sub]

theorem term_odd (hLi : ∀ g : G, ‖Lg.Log g‖ ≤ 1 / 100 → Lg.Log g⁻¹ = -Lg.Log g)
    (hLn : ∀ g : G, ‖Lg.Log g⁻¹‖ = ‖Lg.Log g‖) (τ r R : ℝ) (hr : r ≤ 1 / 100) (w : Lg.𝔤)
    (y a : G) : term Lg τ r R w y a⁻¹ = -term Lg τ r R w y a := by
  unfold term term.Dodd
  rw [hLn]
  by_cases h : ‖Lg.Log a‖ ≤ r ∧ ‖Lg.Log y‖ ≤ R
  · rw [if_pos h, if_pos h, hLi a (h.1.trans hr), Dodd_neg, inner_neg_left, mul_neg]
  · rw [if_neg h, if_neg h, neg_zero]

theorem term_le {C3 : ℝ} (hC3 : 0 ≤ C3)
    (h3b : ∀ α y : Lg.𝔤, ‖α‖ ≤ 1 / 100 → ‖y‖ ≤ 1 / 100 → ‖Dg Lg α y‖ ≤ C3 * ‖α‖ * ‖y‖)
    (τ r R W : ℝ) (hτ : 0 < τ) (hr0 : 0 ≤ r) (hR0 : 0 ≤ R) (hr : r ≤ 1 / 100) (hR : R ≤ 1 / 100)
    (hW : 0 ≤ W) (w : Lg.𝔤) (hw : ‖w‖ ≤ W) (y a : G) :
    |term Lg τ r R w y a| ≤ 1 / τ * (C3 * r * R * W) := by
  unfold term term.Dodd
  split
  · rename_i h
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / τ)]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by positivity)
    have b1 : ∀ α : Lg.𝔤, ‖α‖ ≤ r → ‖Dg Lg α (Lg.Log y)‖ ≤ C3 * r * R := by
      intro α hα
      refine (h3b α _ (hα.trans hr) (h.2.trans hR)).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hα hC3) h.2 (norm_nonneg _) (by positivity)
    have b2 : ‖Step.Dodd Lg (Lg.Log a) (Lg.Log y)‖ ≤ C3 * r * R := by
      unfold Step.Dodd
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have t := norm_sub_le (Dg Lg (Lg.Log a) (Lg.Log y)) (Dg Lg (-Lg.Log a) (Lg.Log y))
      have u := b1 _ h.1
      have v := b1 (-Lg.Log a) (by rw [norm_neg]; exact h.1)
      linarith
    exact mul_le_mul b2 hw (norm_nonneg _) (by positivity)
  · rw [abs_zero]
    have : (0 : ℝ) ≤ C3 * r * R * W := by positivity
    positivity

/-! ### one link -/

theorem uext_app {L j : ℕ} [NeZero L] (u : Fin j → (Link L → G)) (e : Link L) (i : ℕ) :
    uext (fun k => u k e) i = uext u i e := by
  cases i with
  | zero => rfl
  | succ k =>
    simp only [uext]
    split <;> rfl

theorem U_castAdd {k m : ℕ} (g : Fin (k + m) → G) (i : ℕ) (hi : i ≤ k) :
    U (fun l => g (Fin.castAdd m l)) i = U g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 : i < k := by omega
    have h2 : i < k + m := by omega
    simp only [U, dite_eq_left h1, dite_eq_left h2]
    rw [ih h1.le]
    rfl

/-- the walk read backwards is the bridge read from its end -/
theorem U_back_walk (k : ℕ) (g : Fin (k + 1 + k) → G) (l : ℕ) (hl : l ≤ k + 1) :
    U (back k g) l = uext (Tu g) (k + 1 + k + 1 - l) := by
  induction l with
  | zero => simp [U, uext]
  | succ l ih =>
    have hl' : l < k + 1 := by omega
    simp only [U, dite_eq_left hl']
    rw [ih (by omega)]
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h
      have e1 : uext (Tu g) (k + 1 + k + 1 - 0) = 1 := by simp [uext]
      have e2 : uext (Tu g) (k + 1 + k + 1 - (0 + 1)) = U g (k + 1 + k) := by
        rw [show k + 1 + k + 1 - (0 + 1) = k + 1 + k by omega, uext_Tu g _ le_rfl]
      rw [e1, e2, mul_one]
      rfl
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      have hp : p < k := by omega
      rw [uext_Tu g (k + 1 + k + 1 - (p + 1)) (by omega),
        uext_Tu g (k + 1 + k + 1 - (p + 1 + 1)) (by omega)]
      have ez : back k g ⟨p + 1, hl'⟩
          = (g ⟨k + 1 + k + 1 - (p + 1 + 1), by omega⟩)⁻¹ := by
        have : (⟨p + 1, hl'⟩ : Fin (k + 1)) = Fin.succ ⟨p, hp⟩ := rfl
        rw [this]
        unfold back
        rw [Fin.cons_succ]
        unfold rv
        refine congrArg (fun x => (g x)⁻¹) (Fin.ext ?_)
        simp [Fin.val_rev]
        omega
      rw [ez]
      have hidx : k + 1 + k + 1 - (p + 1) = (k + 1 + k + 1 - (p + 1 + 1)) + 1 := by omega
      rw [hidx]
      have hlt : k + 1 + k + 1 - (p + 1 + 1) < k + 1 + k := by omega
      conv_lhs => rw [show U g (k + 1 + k + 1 - (p + 1 + 1) + 1)
        = g ⟨k + 1 + k + 1 - (p + 1 + 1), hlt⟩ * U g (k + 1 + k + 1 - (p + 1 + 1)) by
          simp only [U, dite_eq_left hlt]]
      rw [inv_mul_cancel_left]

open Step

set_option maxHeartbeats 1600000 in
-- the elaborator's time limit only; the kernel is unaffected
theorem s5b (hK : KernelFacts D) (hH : HeatFacts D d D0) (hG : GaussBound D d)
    (hLog : ∀ g, ‖Lg.Log g‖ ≤ d g) (hch : ∀ g, Lg.dist1 g ≤ d g)
    (hLi : ∀ g : G, ‖Lg.Log g‖ ≤ 1 / 100 → Lg.Log g⁻¹ = -Lg.Log g)
    (hLn : ∀ g : G, ‖Lg.Log g⁻¹‖ = ‖Lg.Log g‖)
    (h3b : ∃ C : ℝ, 0 ≤ C ∧ ∀ α y : Lg.𝔤, ‖α‖ ≤ 1 / 100 → ‖y‖ ≤ 1 / 100 →
      ‖Dg Lg α y‖ ≤ C * ‖α‖ * ‖y‖)
    (hchart : ∃ C : ℝ, Chart Lg C) : S5b D Lg := by
  obtain ⟨C3', C3'0, h3'⟩ := h3b
  set C3 := max C3' 1 with hC3d
  have hC31 : 1 ≤ C3 := le_max_right _ _
  have hC30 : 0 ≤ C3 := le_trans zero_le_one hC31
  have h3 : ∀ α y : Lg.𝔤, ‖α‖ ≤ 1 / 100 → ‖y‖ ≤ 1 / 100 → ‖Dg Lg α y‖ ≤ C3 * ‖α‖ * ‖y‖ := by
    intro α y hα hy
    refine (h3' α y hα hy).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨Cc, hC⟩ := hchart
  have hCc := hC.C_nonneg
  obtain ⟨C2, hC2, h2e⟩ := two_e hK hH hG
  obtain ⟨C4, hC4, h2f⟩ := two_f hK hH
  have hρ := Lg.ρ_pos
  set Cs : ℝ := max 8 (18 * C3 ^ 2) with hCs
  set C : ℝ := max Cs (2 * C2 + 4 * C4) with hCd
  have hCs8 : 8 ≤ Cs := le_max_left _ _
  have hCsC : Cs ≤ C := le_max_left _ _
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) (hCs8.trans hCsC)
  refine ⟨C, Lg.ρ / 4, 1, hC0, by positivity, le_rfl, ?_⟩
  intro K p0 hp c hc hc1
  obtain ⟨a0, ha0, hsm⟩ := small_a p0 hp (min (1 / 300) (1 / (8 * Cc + 1)))
    (lt_min (by norm_num) (by positivity))
  refine ⟨a0, ha0, ?_⟩
  intro a ha haa L _ hL s hsc hAt p hSF e he Λ hΛ hΛτ
  obtain ⟨ha4, hp1, hpa⟩ := hsm a ha haa
  obtain ⟨hτa, hj, hm⟩ := hAt
  have hτ : 0 < s.τ := by rcases hτa with h | h <;> rw [h] <;> linarith
  have hτle : s.τ ≤ a := by rcases hτa with h | h <;> rw [h]; linarith
  have hτ4 : s.τ ≤ 1 / 4 := by linarith
  obtain ⟨k, hk⟩ := jOf_even K ha (by linarith : a < 1)
  have hjk : s.j = k + 1 + k := by rw [hj, hk]
  obtain ⟨U0, U1', c', τ, j, m⟩ := s
  dsimp only at hsc hj hm hτ hτle hτ4 hjk
  subst hjk
  set s : Step G L := ⟨U0, U1', c', τ, k + 1 + k, m⟩ with hs
  have hsτ : s.τ = τ := rfl
  have hsS : s.S = k + 1 + k + 1 := rfl
  set δ : ℝ := s.δ with hδd
  have hδ : 0 < δ := by rw [hδd]; unfold Step.δ; rw [hsτ]; positivity
  have hτS : τ = (k + 1 + k + 1 : ℕ) * δ := by
    have : δ = τ / (k + 1 + k + 1 : ℕ) := rfl
    rw [this]; field_simp
  have hτS' : (((k + 1 + k : ℕ) : ℝ) + 1) * δ = τ := by rw [hτS]; push_cast; ring
  have hhalf : ((k : ℝ) + 1) * δ = τ / 2 := by rw [hτS]; push_cast; ring
  have hδτ : δ ≤ τ := by
    rw [hτS]
    exact le_mul_of_one_le_left hδ.le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
  set M : ℝ := p0 a * Real.sqrt τ with hMd
  have hsτ0 : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hsδ0 : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hM0 : 0 < M := by rw [hMd]; exact mul_pos (lt_of_lt_of_le one_pos hp1) hsτ0
  have hMle : M ≤ min (1 / 300) (1 / (8 * Cc + 1)) :=
    le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτle) (by linarith)) hpa
  have hM1 : M ≤ 1 / 300 := hMle.trans (min_le_left _ _)
  have hM2 : 8 * Cc * M ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Cc + 1)).1 (hMle.trans (min_le_right _ _))
    nlinarith
  have hκ0 : 0 ≤ s.κ Lg := by unfold Step.κ; positivity
  have hκ1 : s.κ Lg ≤ 1 / 16 := by
    have hsc' : s.c = c := hsc
    unfold Step.κ
    rw [hsc', div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ hc.le hc1 2
    nlinarith
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  set r : ℝ := Λ * Real.sqrt δ with hr
  set R : ℝ := Λ * Real.sqrt τ with hR
  have hr0 : 0 < r := mul_pos hΛ0 hsδ0
  have hR0 : 0 < R := mul_pos hΛ0 hsτ0
  have hrR : r ≤ R := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδτ) hΛ0.le
  have hR1 : R ≤ 1 / 100 := hΛτ
  have hr1 : r ≤ 1 / 100 := hrR.trans hR1
  set lam : ℝ := Λ ^ 3 * M with hlam
  have hsm' := small_of_SF s hSF e he
  have hxi : ∀ i, i + 1 ≤ s.S → ‖s.ξ Lg i e‖ ≤ 3 * M :=
    fun i hi => xi_le hC s hκ0 hκ1 hM0.le hM1 hM2 e hsm' i hi
  set wf : ℕ → Lg.𝔤 := fun i => if i + 1 ≤ s.S then s.ξ Lg i e else 0 with hwf
  set wb : ℕ → Lg.𝔤 := fun i => s.ξ Lg (k + 1 + k - i) e with hwb
  have hwf' : ∀ i, ‖wf i‖ ≤ 3 * M := by
    intro i; rw [hwf]; simp only []
    split
    · exact hxi i ‹_›
    · rw [norm_zero]; positivity
  have hwb' : ∀ i, ‖wb i‖ ≤ 3 * M := fun i => hxi _ (by rw [hsS]; omega)
  set b : ℝ := 3 * C3 * Λ ^ 2 * p0 a * Real.sqrt δ with hbd
  have hb0 : 0 < b := by
    have : 0 < p0 a := lt_of_lt_of_le one_pos hp1
    have : 0 < C3 := lt_of_lt_of_le one_pos hC31
    positivity
  have hbe : 1 / τ * (C3 * r * R * (3 * M)) = b := by
    have h2 : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
    rw [hr, hR, hMd, hbd]
    field_simp
    rw [Real.sq_sqrt hτ.le]
  set φf : ℕ → G → G → ℝ := fun i => term Lg τ r R (wf i) with hφf
  set φb : ℕ → G → G → ℝ := fun i => term Lg τ r R (wb i) with hφb
  have tb : ∀ (w : Lg.𝔤), ‖w‖ ≤ 3 * M → ∀ y a, |term Lg τ r R w y a| ≤ b := by
    intro w hw y a
    rw [← hbe]
    exact term_le hC30 h3 τ r R (3 * M) hτ hr0.le hR0.le hr1 hR1 (by positivity) w hw y a
  -- the one-link functions
  set up : (Fin (k + 1 + k) → G) → Fin (k + 1 + k) → (Link L → G) := fun v i _ => v i with hup
  set Mfv : (Fin (k + 1 + k) → G) → ℝ := fun v => s.Mf Lg Λ (up v) e with hMfv
  set Mbv : (Fin (k + 1 + k) → G) → ℝ := fun v => s.Mb Lg Λ (up v) e with hMbv
  have hx : ∀ (u : Fin (k + 1 + k) → (Link L → G)) i,
      uext (up (fun k => u k e)) i e = uext u i e := by
    intro u i
    rw [← uext_app (up _) e i, ← uext_app u e i]
  have hMfe : ∀ u, s.Mf Lg Λ u e = Mfv (fun k => u k e) := by
    intro u
    rw [hMfv]
    unfold Step.Mf Step.α yF
    dsimp only []
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [hx]
  have hMbe : ∀ u, s.Mb Lg Λ u e = Mbv (fun k => u k e) := by
    intro u
    rw [hMbv]
    unfold Step.Mb Step.α yF
    dsimp only []
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [hx]
  -- the walk forms
  have huv : ∀ (v : Fin (k + 1 + k) → G) i, uext (up v) i e = uext v i := by
    intro v i
    rw [← uext_app (up v) e i]
  have hS2 : s.S / 2 = k + 1 := by rw [hsS]; omega
  have hf : ∀ g : Fin (k + 1 + k) → G,
      Mfv (Tu g) = Zw φf (k + 1) (fun i => g (Fin.castAdd k i)) := by
    intro g
    rw [hMfv]
    unfold Step.Mf Step.α yF Zw
    dsimp only []
    rw [hS2, ← Fin.sum_univ_eq_sum_range, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < k + 1 := i.isLt
    have hij : (i : ℕ) < k + 1 + k := by omega
    have u1 : uext (Tu g) ((i : ℕ) + 1) = g ⟨i, hij⟩ * U g i := by
      rw [uext_Tu g _ (by omega)]
      simp only [U, dite_eq_left hij]
    have u0 : uext (Tu g) (i : ℕ) = U g i := uext_Tu g _ (by omega)
    have gi : g (Fin.castAdd k i) = g ⟨i, hij⟩ := rfl
    have hw : wf i = s.ξ Lg i e := by
      rw [hwf]; simp only []
      rw [if_pos (by rw [hsS]; omega)]
    have hD : ∀ a y : Lg.𝔤, Step.Dodd Lg a y = term.Dodd Lg a y := fun _ _ => rfl
    simp only [huv, u1, u0, mul_inv_cancel_right, hφf, term, U_castAdd g _ hi.le, gi, hw, hsτ,
      hD, ← hr, ← hR, ← hδd]
    split
    · rfl
    · rw [mul_zero]
  have hbk : ∀ g : Fin (k + 1 + k) → G, Mbv (Tu g) = Zw φb (k + 1) (back k g) := by
    intro g
    rw [hMbv]
    unfold Step.Mb Step.α yF Zw
    dsimp only []
    rw [hS2, hsS, sum_Ico_eq_sum_range, show k + 1 + k + 1 - (k + 1) = k + 1 by omega,
      ← sum_range_reflect, ← Fin.sum_univ_eq_sum_range, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have hl : (l : ℕ) < k + 1 := l.isLt
    have hidx : k + 1 + (k + 1 - 1 - (l : ℕ)) = k + 1 + k - l := by omega
    rw [hidx]
    have U1 := U_back_walk k g l hl.le
    have U2 := U_back_walk k g (l + 1) hl
    have hz : back k g l * U (back k g) l = U (back k g) (l + 1) := by
      simp only [U, dite_eq_left hl]
    have e1 : k + 1 + k - (l : ℕ) + 1 = k + 1 + k + 1 - l := by omega
    have e0 : k + 1 + k - (l : ℕ) = k + 1 + k + 1 - (l + 1) := by omega
    have hz' : back k g l = uext (Tu g) (k + 1 + k - l) * (uext (Tu g) (k + 1 + k - l + 1))⁻¹ := by
      rw [e1, ← U1, e0, ← U2, ← hz, mul_inv_cancel_right]
    have hinc : uext (Tu g) (k + 1 + k - l + 1) * (uext (Tu g) (k + 1 + k - l))⁻¹
        = (back k g l)⁻¹ := by
      rw [hz', mul_inv_rev, inv_inv]
    have hy : uext (Tu g) (k + 1 + k - l + 1) = U (back k g) l := by rw [e1, U1]
    have hD : ∀ a y : Lg.𝔤, Step.Dodd Lg a y = term.Dodd Lg a y := fun _ _ => rfl
    simp only [huv]
    rw [hinc, hy]
    simp only [hLn, hφb, term, hwb, hsτ, ← hr, ← hR, ← hδd]
    split
    · rename_i h
      have hn : ‖Lg.Log (back k g l)⁻¹‖ ≤ 1 / 100 := by rw [hLn]; exact h.1.trans hr1
      have := hLi _ hn
      rw [inv_inv] at this
      rw [← hD, this]
    · rw [mul_zero]
  -- the good event of one link
  have hgood : ∀ u : Fin (k + 1 + k) → (Link L → G),
      s.Good Lg Λ M e u ↔ s.Good Lg Λ M e (up (fun k => u k e)) := by
    intro u
    unfold Step.Good Step.α yF
    rw [hMfe u, hMbe u, hMfe (up _), hMbe (up _)]
    dsimp only []
    simp only [hx]
    rfl
  set Gd : (Fin (k + 1 + k) → G) → Prop := fun v => s.Good Lg Λ M e (up v) with hGd
  have me : ∀ i, Measurable fun v : Fin (k + 1 + k) → G => uext v i := fun i => meas_uext i
  have mMf : Measurable Mfv := by
    have : Mfv = fun v => Zw φf (k + 1) (fun i => (gof v) (Fin.castAdd k i)) := by
      funext v
      rw [← hf]
      congr 1
      funext i
      have : ∀ n, n ≤ k + 1 + k → U (gof v) n = uext v n := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hn
          have hn' : n < k + 1 + k := by omega
          simp only [U, dite_eq_left hn']
          rw [ih (by omega)]
          simp [gof]
      unfold Tu
      rw [this _ (by omega)]
      simp [uext]
    rw [this]
    have mg : Measurable fun v : Fin (k + 1 + k) → G => gof v :=
      measurable_pi_iff.2 fun i => (me (i + 1)).mul (me i).inv
    exact (meas_Zw (fun i => meas_term _ _ _ _) _).comp
      (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp mg)
  have hTg : ∀ v : Fin (k + 1 + k) → G, Tu (gof v) = v := by
    intro v
    funext i
    have : ∀ n, n ≤ k + 1 + k → U (gof v) n = uext v n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have hn' : n < k + 1 + k := by omega
        simp only [U, dite_eq_left hn']
        rw [ih (by omega)]
        simp [gof]
    unfold Tu
    rw [this _ (by omega)]
    simp [uext]
  have mg : Measurable fun v : Fin (k + 1 + k) → G => gof v :=
    measurable_pi_iff.2 fun i => (me (i + 1)).mul (me i).inv
  have mMb : Measurable Mbv := by
    have : Mbv = fun v => Zw φb (k + 1) (back k (gof v)) := by
      funext v; rw [← hbk, hTg]
    rw [this]
    exact (meas_Zw (fun i => meas_term _ _ _ _) _).comp ((meas_back k).comp mg)
  have mGd : MeasurableSet {v | Gd v} := by
    have m1 : ∀ i, Measurable fun v : Fin (k + 1 + k) → G => uext v (i + 1) * (uext v i)⁻¹ :=
      fun i => (me (i + 1)).mul (me i).inv
    have e0 : {v | Gd v} =
        (⋂ i ∈ range s.S, {v | Lg.dist1 (uext v (i + 1) * (uext v i)⁻¹) < 1 / 4}
          ∩ {v | ‖Lg.Log (uext v (i + 1) * (uext v i)⁻¹)‖ ≤ r})
        ∩ (⋂ i ∈ range (s.S + 1), {v | Lg.dist1 (uext v i) < 1 / 4} ∩ {v | ‖Lg.Log (uext v i)‖ ≤ R})
        ∩ ({v | |Mfv v| ≤ lam} ∩ {v | |Mbv v| ≤ lam}) := by
      ext v
      simp only [hGd, Step.Good, Step.α, yF, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
        mem_range, Nat.lt_succ_iff, huv, hsτ, ← hr, ← hR, ← hδd, ← hlam, hMfv, hMbv]
      tauto
    rw [e0]
    refine ((MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_).inter
      (MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_)).inter
      ((measurableSet_le mMf.abs measurable_const).inter
        (measurableSet_le mMb.abs measurable_const))
    · exact (measurableSet_lt (Lg.dist1_cont.measurable.comp (m1 i)) measurable_const).inter
        (measurableSet_le (Lg.Log_meas.comp (m1 i)).norm measurable_const)
    · exact (measurableSet_lt (Lg.dist1_cont.measurable.comp (me i)) measurable_const).inter
        (measurableSet_le (Lg.Log_meas.comp (me i)).norm measurable_const)
  set bad : (Fin (k + 1 + k) → G) → ℝ≥0∞ := Set.indicator {v | ¬ Gd v} 1 with hbad
  have mbad : Measurable bad := measurable_one.indicator mGd.compl
  -- the union bound
  set z : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(Λ ^ 2 / 8))) with hz
  set E1 : ℕ → (Fin (k + 1 + k) → G) → ℝ≥0∞ := fun i v =>
    z * ENNReal.ofReal (Real.exp (d (uext v (i + 1) * (uext v i)⁻¹) ^ 2 / (8 * δ))) with hE1
  set E2 : ℕ → (Fin (k + 1 + k) → G) → ℝ≥0∞ := fun i v =>
    z * ENNReal.ofReal (Real.exp (1 / 8 * d (uext v i) ^ 2 / τ)) with hE2
  set E3 : (Fin (k + 1 + k) → G) → ℝ≥0∞ := Set.indicator {v | lam < |Mfv v|} 1 with hE3
  set E4 : (Fin (k + 1 + k) → G) → ℝ≥0∞ := Set.indicator {v | lam < |Mbv v|} 1 with hE4
  have md : Measurable d := hH.d_cont.measurable
  have mE1 : ∀ i, Measurable (E1 i) := fun i =>
    ((Real.measurable_exp.comp (((md.comp ((me (i + 1)).mul (me i).inv)).pow_const 2).div_const
      _)).ennreal_ofReal).const_mul _
  have mE2 : ∀ i, Measurable (E2 i) := fun i =>
    ((Real.measurable_exp.comp ((((md.comp (me i)).pow_const 2).const_mul _).div_const
      _)).ennreal_ofReal).const_mul _
  have mE3 : Measurable E3 := measurable_one.indicator (measurableSet_lt measurable_const mMf.abs)
  have mE4 : Measurable E4 := measurable_one.indicator (measurableSet_lt measurable_const mMb.abs)
  have one_le : ∀ x : ℝ, Λ ^ 2 / 8 ≤ x → (1 : ℝ≥0∞) ≤ z * ENNReal.ofReal (Real.exp x) := by
    intro x hx'
    rw [hz, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
  have union : ∀ v, bad v ≤ (∑ i ∈ range s.S, E1 i v) + (∑ i ∈ Ioo 0 s.S, E2 i v) + E3 v + E4 v := by
    intro v
    by_cases hv : Gd v
    · rw [hbad, Set.indicator_of_notMem (by simpa using hv)]; exact zero_le'
    rw [hbad, Set.indicator_of_mem (by exact hv), Pi.one_apply]
    by_cases c1 : ∀ i < s.S, Lg.dist1 (uext v (i + 1) * (uext v i)⁻¹) < 1 / 4 ∧
        ‖Lg.Log (uext v (i + 1) * (uext v i)⁻¹)‖ ≤ r
    swap
    · push Not at c1
      obtain ⟨i, hi, hfail⟩ := c1
      have hd : r ≤ d (uext v (i + 1) * (uext v i)⁻¹) := by
        by_contra hlt
        rw [not_le] at hlt
        have h1 := lt_of_le_of_lt (hch _) hlt
        have h2 := hfail (lt_of_lt_of_le h1 (by linarith))
        exact absurd (lt_of_lt_of_le h2 (hLog _)) (not_lt.2 hlt.le)
      have : 1 ≤ E1 i v := by
        refine one_le _ ?_
        have h2 := pow_le_pow_left₀ hr0.le hd 2
        rw [hr, mul_pow, Real.sq_sqrt hδ.le] at h2
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      exact this.trans ((single_le_sum (f := fun i => E1 i v) (fun _ _ => zero_le') (mem_range.2 hi)).trans
        (le_trans le_self_add (le_trans le_self_add le_self_add)))
    by_cases c2 : ∀ i ≤ s.S, Lg.dist1 (uext v i) < 1 / 4 ∧ ‖Lg.Log (uext v i)‖ ≤ R
    swap
    · push Not at c2
      obtain ⟨i, hi, hfail⟩ := c2
      have hd : R ≤ d (uext v i) := by
        by_contra hlt
        rw [not_le] at hlt
        have h1 := lt_of_le_of_lt (hch _) hlt
        have h2 := hfail (lt_of_lt_of_le h1 (by linarith))
        exact absurd (lt_of_lt_of_le h2 (hLog _)) (not_lt.2 hlt.le)
      have h1 : uext v 0 = 1 := rfl
      have h2 : uext v s.S = 1 := by rw [hsS]; simp [uext]
      have hd0 : d (1 : G) = 0 := hH.d_one
      have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · rw [h, h1, hd0] at hd; linarith
        · exact h
      have hiS : i < s.S := by
        rcases lt_or_eq_of_le hi with h | h
        · exact h
        · rw [h, h2, hd0] at hd; linarith
      have : 1 ≤ E2 i v := by
        refine one_le _ ?_
        have h3 := pow_le_pow_left₀ hR0.le hd 2
        rw [hR, mul_pow, Real.sq_sqrt hτ.le] at h3
        rw [show 1 / 8 * d (uext v i) ^ 2 / τ = d (uext v i) ^ 2 / (8 * τ) by ring,
          div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      exact this.trans ((single_le_sum (f := fun i => E2 i v) (fun _ _ => zero_le') (mem_Ioo.2 ⟨hi0, hiS⟩)).trans
        (le_trans le_add_self (le_trans le_self_add le_self_add)))
    by_cases c3 : |Mfv v| ≤ lam
    swap
    · have : E3 v = 1 := by
        rw [hE3, Set.indicator_of_mem (by exact not_le.1 c3), Pi.one_apply]
      rw [this]
      exact le_trans le_add_self le_self_add
    by_cases c4 : |Mbv v| ≤ lam
    swap
    · have : E4 v = 1 := by
        rw [hE4, Set.indicator_of_mem (by exact not_le.1 c4), Pi.one_apply]
      rw [this]
      exact le_add_self
    refine absurd ?_ hv
    have : v ∈ {v | Gd v} := by
      simp only [hGd, Step.Good, Step.α, yF, Set.mem_setOf_eq, huv, hsτ, ← hr, ← hR, ← hδd,
        ← hlam]
      exact ⟨c1, c2, c3, c4⟩
    exact this
  -- the four expectations, under the bridge
  set B : ((Fin (k + 1 + k) → G) → ℝ≥0∞) → ℝ≥0∞ := fun φ =>
    brE D δ (k + 1 + k) (fun g => φ (Tu g)) with hB
  have mT : Measurable fun g : Fin (k + 1 + k) → G => Tu g := (mp_Tu (G := G) _).measurable
  have mpe : Measurable fun x : Fin (k + 1 + k) → G => pE D δ (U x (k + 1 + k)) :=
    (meas_pE hK hδ).comp (meas_U _)
  have Badd : ∀ φ ψ : (Fin (k + 1 + k) → G) → ℝ≥0∞, Measurable φ →
      B (fun v => φ v + ψ v) = B φ + B ψ := by
    intro φ ψ hφ
    simp only [hB]
    unfold brE
    rw [← ENNReal.add_div, ← lintegral_add_left
      (f := fun x => φ (Tu x) * pE D δ (U x (k + 1 + k))) ((hφ.comp mT).mul mpe)]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [add_mul]
  have Bsum : ∀ (I : Finset ℕ) (φ : ℕ → (Fin (k + 1 + k) → G) → ℝ≥0∞), (∀ i, Measurable (φ i)) →
      B (fun v => ∑ i ∈ I, φ i v) = ∑ i ∈ I, B (φ i) := by
    intro I φ hφ
    simp only [hB]
    unfold brE
    simp only [div_eq_mul_inv]
    rw [← sum_mul, ← lintegral_finsetSum I (f := fun i x => φ i (Tu x) * pE D δ (U x (k + 1 + k)))
      (fun i _ => ((hφ i).comp mT).mul mpe)]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [sum_mul]
  have hn1 : 1 ≤ k + 1 + k := by omega
  obtain ⟨e2a, e2b, e2c⟩ := h2e δ (k + 1 + k) hδ hn1 (by rw [hτS']; exact hτ4)
  obtain ⟨f1, f2⟩ := h2f δ k hδ (by rw [show (((k + 1 + k : ℕ) : ℝ) + 1) * δ = τ from hτS']; exact hτ4)
  have Bconst : ∀ φ : (Fin (k + 1 + k) → G) → ℝ≥0∞, Measurable φ → B (fun v => z * φ v) = z * B φ := by
    intro φ hφ
    simp only [hB]
    unfold brE
    rw [← mul_div_assoc, ← lintegral_const_mul' _ _ (by rw [hz]; exact ENNReal.ofReal_ne_top)]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [mul_assoc]
  have b1 : ∀ i ∈ range s.S, B (E1 i) ≤ z * ENNReal.ofReal C2 := by
    intro i hi
    rw [mem_range, hsS] at hi
    rw [hE1]
    simp only []
    have mm : Measurable fun v : Fin (k + 1 + k) → G =>
        ENNReal.ofReal (Real.exp (d (uext v (i + 1) * (uext v i)⁻¹) ^ 2 / (8 * δ))) :=
      (Real.measurable_exp.comp (((md.comp ((me (i + 1)).mul (me i).inv)).pow_const
        2).div_const _)).ennreal_ofReal
    rw [Bconst _ mm]
    refine mul_le_mul_right ?_ _
    simp only [hB]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | h
    · refine le_trans (le_of_eq ?_) (e2b ⟨i, h⟩)
      congr 1
      funext g
      have u1 : uext (Tu g) (i + 1) = g ⟨i, h⟩ * U g i := by
        rw [uext_Tu g _ (by omega)]
        simp only [U, dite_eq_left h]
      rw [u1, uext_Tu g i h.le, mul_inv_cancel_right]
    · refine le_trans (le_of_eq ?_) e2c
      congr 1
      funext g
      have u1 : uext (Tu g) (i + 1) = 1 := by rw [h]; simp [uext]
      rw [u1, uext_Tu g i h.le, h, one_mul]
  have b2 : ∀ i ∈ Ioo 0 s.S, B (E2 i) ≤ z * ENNReal.ofReal C2 := by
    intro i hi
    rw [mem_Ioo, hsS] at hi
    have hij : i ≤ k + 1 + k := by omega
    rw [hE2]
    simp only []
    have mm : Measurable fun v : Fin (k + 1 + k) → G =>
        ENNReal.ofReal (Real.exp (1 / 8 * d (uext v i) ^ 2 / τ)) :=
      (Real.measurable_exp.comp ((((md.comp (me i)).pow_const 2).const_mul _).div_const
        _)).ennreal_ofReal
    rw [Bconst _ mm]
    refine mul_le_mul_right ?_ _
    simp only [hB]
    have h := e2a i hi.1 hij (1 / 8) le_rfl
    rw [hτS'] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    funext g
    rw [uext_Tu g i hij]
  have tail : ∀ φ : ℕ → G → G → ℝ, (∀ i, Measurable (Function.uncurry (φ i))) →
      (∀ i y a, φ i y a⁻¹ = -φ i y a) → (∀ i y a, |φ i y a| ≤ b) →
      ∫⁻ x, Set.indicator {x | lam < |Zw φ (k + 1) x|} 1 x ∂(fw D δ (k + 1))
        ≤ ENNReal.ofReal (2 * Real.exp (-(Λ ^ 2 / (9 * C3 ^ 2)))) := by
    intro φ hm ho hbb
    refine (odd_tail hK hδ φ hm ho b lam hb0 (by positivity) hbb (k + 1) (by omega)).trans
      (le_of_eq ?_)
    congr 4
    have hp0 : p0 a ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
    have hC3n : C3 ≠ 0 := (lt_of_lt_of_le one_pos hC31).ne'
    have key : b ^ 2 * ((k + 1 : ℕ) : ℝ) = 9 * C3 ^ 2 * Λ ^ 4 * p0 a ^ 2 * (τ / 2) := by
      rw [hbd, ← hhalf, mul_pow, Real.sq_sqrt hδ.le]; push_cast; ring
    have hl2 : lam ^ 2 = Λ ^ 6 * p0 a ^ 2 * τ := by
      rw [hlam, hMd, mul_pow, mul_pow, Real.sq_sqrt hτ.le]; ring
    rw [mul_assoc, key, hl2]
    field_simp
  have b3 : B E3 ≤ ENNReal.ofReal C4 * ENNReal.ofReal (2 * Real.exp (-(Λ ^ 2 / (9 * C3 ^ 2)))) := by
    have mset : MeasurableSet {x : Fin (k + 1) → G | lam < |Zw φf (k + 1) x|} :=
      measurableSet_lt measurable_const (meas_Zw (fun i => meas_term _ _ _ _) _).abs
    have e : B E3 = brE D δ (k + 1 + k) (fun g =>
        Set.indicator {x | lam < |Zw φf (k + 1) x|} 1 (fun i => g (Fin.castAdd k i))) := by
      simp only [hB]
      congr 1
      funext g
      rw [hE3]
      simp only [Set.indicator_apply, Set.mem_setOf_eq, hf, Pi.one_apply]
    rw [e]
    refine (f2 _ (measurable_one.indicator mset)).trans (mul_le_mul_right ?_ _)
    exact tail φf (fun i => meas_term _ _ _ _)
      (fun i y a => term_odd hLi hLn τ r R hr1 _ y a) (fun i y a => tb _ (hwf' i) y a)
  have b4 : B E4 ≤ ENNReal.ofReal C4 * ENNReal.ofReal (2 * Real.exp (-(Λ ^ 2 / (18 * C3 ^ 2)))) := by
    set A : Set (Fin (k + 1) → G) := {x | lam < |Zw φb (k + 1) x|} with hA
    have mset : MeasurableSet A :=
      measurableSet_lt measurable_const (meas_Zw (fun i => meas_term _ _ _ _) _).abs
    have e : B E4 = brE D δ (k + 1 + k) (fun g =>
        (fun _ => (1 : ℝ≥0∞)) (fun i => g (Fin.castAdd k i)) * Set.indicator A 1 (back k g)) := by
      simp only [hB]
      congr 1
      funext g
      rw [hE4, hA]
      simp only [Set.indicator_apply, Set.mem_setOf_eq, hbk, Pi.one_apply, one_mul]
    rw [e]
    refine (f1 (fun _ => 1) (Set.indicator A 1) measurable_const
      (measurable_one.indicator mset)).trans ?_
    have h1 : ∫⁻ _ : Fin (k + 1) → G, (1 : ℝ≥0∞) ^ 2 ∂(fw D δ (k + 1)) = 1 := by
      have := nu_prob hK hδ
      have : IsProbabilityMeasure (fw D δ (k + 1)) := by unfold fw; infer_instance
      simp
    have h2 : ∀ x, (Set.indicator A (1 : (Fin (k + 1) → G) → ℝ≥0∞) x) ^ 2 = Set.indicator A 1 x := by
      intro x
      by_cases hx' : x ∈ A
      · simp [Set.indicator_of_mem hx']
      · simp [Set.indicator_of_notMem hx']
    simp_rw [h2]
    rw [h1, ENNReal.one_rpow, mul_one]
    refine mul_le_mul_right ?_ _
    have t := tail φb (fun i => meas_term _ _ _ _)
      (fun i y a => term_odd hLi hLn τ r R hr1 _ y a) (fun i y a => tb _ (hwb' i) y a)
    refine (ENNReal.rpow_le_rpow t (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * -(Λ ^ 2 / (18 * C3 ^ 2)) = -(Λ ^ 2 / (9 * C3 ^ 2)) := by
      push_cast; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  -- assemble
  have hind : ∀ u : Fin (k + 1 + k) → (Link L → G),
      Set.indicator {u | ¬ s.Good Lg Λ M e u} (1 : (Fin (k + 1 + k) → (Link L → G)) → ℝ) u
        = Set.indicator {v | ¬ Gd v} 1 (fun k => u k e) := by
    intro u
    by_cases hg : s.Good Lg Λ M e u
    · rw [Set.indicator_of_notMem (by exact fun h => h hg),
        Set.indicator_of_notMem (by exact fun h => h ((hgood u).1 hg))]
    · rw [Set.indicator_of_mem (by exact hg),
        Set.indicator_of_mem (by exact fun h => hg ((hgood u).2 h))]
      rfl
  have mG : MeasurableSet {u : Fin (k + 1 + k) → (Link L → G) | ¬ s.Good Lg Λ M e u} := by
    have : {u | ¬ s.Good Lg Λ M e u} = (fun u => fun k => u k e) ⁻¹' {v | Gd v}ᶜ := by
      ext u
      exact not_congr (hgood u)
    rw [this]
    exact mGd.compl.preimage (measurable_pi_iff.2 fun i =>
      (measurable_pi_apply e).comp (measurable_pi_apply i))
  change s.Mom D (Set.indicator {u | ¬ s.Good Lg Λ M e u} 1) (C * ((s.S : ℕ) : ℝ) * Real.exp (-Λ / C))
  refine mom_of_lintegral hK s hτ _ _ (measurable_one.indicator mG)
    (fun u => Set.indicator_nonneg (fun _ _ => zero_le_one) u) (by positivity) ?_
  have e1 : ∀ u : Fin (k + 1 + k) → (Link L → G),
      ENNReal.ofReal (Set.indicator {u | ¬ s.Good Lg Λ M e u} (1 : (Fin (k + 1 + k) → (Link L → G)) → ℝ) u) = bad (fun k => u k e) := by
    intro u
    rw [hind, hbad]
    by_cases h : (fun k => u k e) ∈ {v | ¬ Gd v}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
  change ∫⁻ u : Fin (k + 1 + k) → (Link L → G),
    ENNReal.ofReal (Set.indicator {u | ¬ s.Good Lg Λ M e u} (1 : (Fin (k + 1 + k) → (Link L → G)) → ℝ) u) * ENNReal.ofReal (dens D δ τ u)
      ∂(Measure.pi fun _ : Fin (k + 1 + k) => μL L G) ≤ _
  simp_rw [e1]
  rw [marg hK hδ hτS e bad mbad]
  change B bad ≤ _
  have mono : B bad ≤ B (fun v => (∑ i ∈ range s.S, E1 i v) + (∑ i ∈ Ioo 0 s.S, E2 i v) + E3 v + E4 v) := by
    simp only [hB]
    unfold brE
    refine ENNReal.div_le_div_right (lintegral_mono fun x => mul_le_mul_left (union _) _) _
  refine mono.trans ?_
  have m1 : Measurable fun v => ∑ i ∈ range s.S, E1 i v := Finset.measurable_sum _ fun i _ => mE1 i
  have m2 : Measurable fun v => ∑ i ∈ Ioo 0 s.S, E2 i v := Finset.measurable_sum _ fun i _ => mE2 i
  rw [Badd (fun v => (∑ i ∈ range s.S, E1 i v) + (∑ i ∈ Ioo 0 s.S, E2 i v) + E3 v) E4
      ((m1.add m2).add mE3),
    Badd (fun v => (∑ i ∈ range s.S, E1 i v) + (∑ i ∈ Ioo 0 s.S, E2 i v)) E3 (m1.add m2),
    Badd (fun v => ∑ i ∈ range s.S, E1 i v) (fun v => ∑ i ∈ Ioo 0 s.S, E2 i v) m1, Bsum _ _ mE1, Bsum _ _ mE2]
  have s1 : ∑ i ∈ range s.S, B (E1 i) ≤ (s.S : ℝ≥0∞) * (z * ENNReal.ofReal C2) := by
    refine (sum_le_sum b1).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have s2 : ∑ i ∈ Ioo 0 s.S, B (E2 i) ≤ (s.S : ℝ≥0∞) * (z * ENNReal.ofReal C2) := by
    refine (sum_le_sum b2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast (show (Ioo 0 s.S).card ≤ s.S by simp)) _
  refine (add_le_add (add_le_add (add_le_add s1 s2) b3) b4).trans ?_
  have hex : ∀ X : ℝ, 0 < X → X ≤ Cs → Real.exp (-(Λ ^ 2 / X)) ≤ Real.exp (-Λ / C) := by
    intro X hX0 hX
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
    have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
    exact div_le_div₀ (sq_nonneg _) hΛ2 hX0 (hX.trans hCsC)
  set x : ℝ := Real.exp (-Λ / C) with hxd
  have hx0 : 0 < x := Real.exp_pos _
  have x1 : Real.exp (-(Λ ^ 2 / 8)) ≤ x := hex 8 (by norm_num) hCs8
  have x3 : Real.exp (-(Λ ^ 2 / (9 * C3 ^ 2))) ≤ x :=
    hex _ (by have : 0 < C3 := lt_of_lt_of_le one_pos hC31; positivity)
      (le_trans (by nlinarith) (le_max_right _ _))
  have x4 : Real.exp (-(Λ ^ 2 / (18 * C3 ^ 2))) ≤ x :=
    hex _ (by have : 0 < C3 := lt_of_lt_of_le one_pos hC31; positivity) (le_max_right _ _)
  have hSr : ((s.S : ℕ) : ℝ≥0∞) = ENNReal.ofReal (s.S : ℝ) := (ENNReal.ofReal_natCast _).symm
  have hS1 : (1 : ℝ) ≤ (s.S : ℝ) := by rw [hsS]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  rw [hz, hSr]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul hC4.le, ← ENNReal.ofReal_mul hC4.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have t1 : (s.S : ℝ) * (Real.exp (-(Λ ^ 2 / 8)) * C2) ≤ (s.S : ℝ) * (x * C2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right x1 hC2.le) (Nat.cast_nonneg _)
  have t3 : C4 * (2 * Real.exp (-(Λ ^ 2 / (9 * C3 ^ 2)))) ≤ (s.S : ℝ) * (C4 * (2 * x)) := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x3 (by norm_num)) hC4.le) ?_
    exact le_mul_of_one_le_left (by positivity) hS1
  have t4 : C4 * (2 * Real.exp (-(Λ ^ 2 / (18 * C3 ^ 2)))) ≤ (s.S : ℝ) * (C4 * (2 * x)) := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x4 (by norm_num)) hC4.le) ?_
    exact le_mul_of_one_le_left (by positivity) hS1
  have fin : (2 * C2 + 4 * C4) * ((s.S : ℝ) * x) ≤ C * ((s.S : ℝ) * x) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  nlinarith

end

end UVLean.Eb
