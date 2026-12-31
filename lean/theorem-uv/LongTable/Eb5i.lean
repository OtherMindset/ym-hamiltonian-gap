/- Job Eb5: 5e, moments of `𝒜_e` and `ℬ_p` up to order 32.  No `sorry`. -/
import LongTable.Eb5h

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 UVLean.Chain MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G} {L : ℕ} [NeZero L]
variable {d : G → ℝ} {D0 : ℕ}

/-! ### tools for the bridge expectation -/

theorem brE_mono {δ : ℝ} {n : ℕ} {φ ψ : (Fin n → G) → ℝ≥0∞} (h : ∀ x, φ x ≤ ψ x) :
    brE D δ n φ ≤ brE D δ n ψ := by
  unfold brE
  exact ENNReal.div_le_div_right (lintegral_mono fun x => mul_le_mul_left (h x) _) _

theorem brE_cmul {δ : ℝ} {n : ℕ} (c : ℝ≥0∞) (hc : c ≠ ∞) (φ : (Fin n → G) → ℝ≥0∞) :
    brE D δ n (fun x => c * φ x) = c * brE D δ n φ := by
  unfold brE
  rw [← mul_div_assoc, ← lintegral_const_mul' c _ hc]
  congr 1
  exact lintegral_congr fun x => by ring

theorem meas_pU (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} :
    Measurable fun x : Fin n → G => pE D δ (U x n) :=
  (meas_pE hK hδ).comp (meas_U n)

theorem brE_sum (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → (Fin n → G) → ℝ≥0∞) (hφ : ∀ i ∈ s, Measurable (φ i)) :
    brE D δ n (fun x => ∑ i ∈ s, φ i x) = ∑ i ∈ s, brE D δ n (φ i) := by
  unfold brE
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  congr 1
  have h := lintegral_finsetSum (μ := fw D δ n) s (f := fun i x => φ i x * pE D δ (U x n))
    (fun i hi => (hφ i hi).mul (meas_pU hK hδ))
  refine Eq.trans ?_ h
  exact lintegral_congr fun x => sum_mul _ _ _

/-- Cauchy–Schwarz under the bridge -/
theorem brE_CS (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (P Q : (Fin n → G) → ℝ≥0∞)
    (hP : Measurable P) (hQ : Measurable Q) :
    brE D δ n (fun x => P x * Q x)
      ≤ brE D δ n (fun x => P x ^ 2) ^ (1 / 2 : ℝ) * brE D δ n (fun x => Q x ^ 2) ^ (1 / 2 : ℝ) := by
  set c : ℝ≥0∞ := pE D ((n + 1) * δ) 1 with hc
  set w : (Fin n → G) → ℝ≥0∞ := fun x => pE D δ (U x n) / c with hw
  have mw : Measurable w := (meas_pU hK hδ).div_const _
  have e : ∀ φ : (Fin n → G) → ℝ≥0∞, Measurable φ →
      brE D δ n φ = ∫⁻ x, φ x ∂((fw D δ n).withDensity w) := by
    intro φ hφ
    rw [lintegral_withDensity_eq_lintegral_mul _ mw hφ]
    unfold brE
    rw [← hc, div_eq_mul_inv, ← lintegral_mul_const]
    · refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply, hw, div_eq_mul_inv]
      ring
    · exact hφ.mul (meas_pU hK hδ)
  rw [e (fun x => P x * Q x) (hP.mul hQ), e (fun x => P x ^ 2) (hP.pow_const 2),
    e (fun x => Q x ^ 2) (hQ.pow_const 2)]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ((fw D δ n).withDensity w)
    (show Real.HolderConjugate 2 2 from Real.HolderConjugate.two_two) hP.aemeasurable
    hQ.aemeasurable
  simp only [Pi.mul_apply] at h
  refine h.trans (le_of_eq ?_)
  simp only [ENNReal.rpow_two]

/-- `exp` of an average is at most the average of `exp` -/
theorem exp_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    Real.exp (1 / (s.card : ℝ) * ∑ i ∈ s, f i)
      ≤ 1 / (s.card : ℝ) * ∑ i ∈ s, Real.exp (f i) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h := convexOn_exp.map_sum_le (t := s) (w := fun _ => 1 / (s.card : ℝ)) (p := f)
    (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at h
  exact h

/-- the weight used for both Young inequalities: the average of `exp(d(u_i)²/8τ)` -/
noncomputable def Gd8 (d : G → ℝ) (τ : ℝ) (n : ℕ) (x : Fin n → G) : ℝ :=
  1 / ((n + 1 : ℕ) : ℝ) * ∑ i ∈ range (n + 1), Real.exp (d (U x i) ^ 2 / (8 * τ))

theorem Gd8_nonneg (d : G → ℝ) (τ : ℝ) (n : ℕ) (x : Fin n → G) : 0 ≤ Gd8 d τ n x :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem meas_Gd8 (hd : Continuous d) (τ : ℝ) (n : ℕ) : Measurable (Gd8 d τ n) := by
  unfold Gd8
  refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
  exact Real.measurable_exp.comp (((hd.measurable.comp (meas_U i)).pow_const 2).div_const _)

theorem gd_mom (hK : KernelFacts D) (hH : HeatFacts D d D0) (hG : GaussBound D d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (δ τ : ℝ) (n : ℕ), 0 < δ → τ = (n + 1 : ℕ) * δ → τ ≤ 1 / 4 → 1 ≤ n →
      brE D δ n (fun x => ENNReal.ofReal (Gd8 d τ n x)) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := two_e hK hH hG
  refine ⟨max C 1, le_max_right _ _, fun δ τ n hδ hτ hτ4 hn => ?_⟩
  have hτ' : ((n : ℝ) + 1) * δ = τ := by rw [hτ]; push_cast; ring
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have each : ∀ i ∈ range (n + 1), brE D δ n
      (fun x => ENNReal.ofReal (Real.exp (d (U x i) ^ 2 / (8 * τ)))) ≤ ENNReal.ofReal (max C 1) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have : (fun x : Fin n → G => ENNReal.ofReal (Real.exp (d (U x 0) ^ 2 / (8 * τ))))
          = fun _ => 1 := by
        funext x
        rw [show U x 0 = 1 from rfl, hH.d_one]
        simp
      rw [this, brE_one hK hδ]
      exact ENNReal.one_le_ofReal.2 (le_max_right _ _)
    · have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have hb := (h δ n hδ hn (by rw [hτ']; exact hτ4)).1 i h0 hin (1 / 8) le_rfl
      rw [hτ'] at hb
      have e : (fun x : Fin n → G => ENNReal.ofReal (Real.exp (d (U x i) ^ 2 / (8 * τ))))
          = fun x => ENNReal.ofReal (Real.exp (1 / 8 * d (U x i) ^ 2 / τ)) := by
        funext x; congr 2; ring
      rw [e]
      exact hb.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have split : (fun x : Fin n → G => ENNReal.ofReal (Gd8 d τ n x))
      = fun x => ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ i ∈ range (n + 1), ENNReal.ofReal (Real.exp (d (U x i) ^ 2 / (8 * τ))) := by
    funext x
    unfold Gd8
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
  rw [split, brE_cmul _ ENNReal.ofReal_ne_top, brE_sum hK hδ]
  swap
  · exact fun i _ => (Real.measurable_exp.comp
      (((hH.d_cont.measurable.comp (meas_U i)).pow_const 2).div_const _)).ennreal_ofReal
  refine (mul_le_mul_right (sum_le_sum each) _).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast (n + 1),
    ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hN.ne', ENNReal.ofReal_one, one_mul]

/-- the average of `exp(‖y_i‖²/8τ)` over the path of one link -/
noncomputable def Ge (Lg : LieData G) (τ : ℝ) {j : ℕ} (u : Fin j → (Link L → G)) (l : Link L) : ℝ :=
  1 / ((j + 1 : ℕ) : ℝ) * ∑ i ∈ range (j + 1), Real.exp (‖yF Lg u i l‖ ^ 2 / (8 * τ))

/-- `Ge` in terms of the increments of one link -/
theorem Ge_Tu (hLog : ∀ g, ‖Lg.Log g‖ ≤ d g) {τ : ℝ} (hτ : 0 < τ) {j : ℕ}
    (u : Fin j → (Link L → G)) (l : Link L) (x : Fin j → G) (hx : (fun k => u k l) = Tu x) :
    Ge Lg τ u l ≤ Gd8 d τ j x := by
  unfold Ge Gd8
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have e : uext u i l = U x i := by
    rw [← uext_app u l i, hx, uext_Tu x i hi']
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  show ‖Lg.Log (uext u i l)‖ ≤ d (U x i)
  rw [e]; exact hLog _

theorem meas_yF_norm (i : ℕ) (l : Link L) {j : ℕ} :
    Measurable fun u : Fin j → (Link L → G) => ‖yF Lg u i l‖ :=
  (Lg.Log_meas.comp ((measurable_pi_apply l).comp (meas_uext i))).norm

theorem meas_Ge (τ : ℝ) {j : ℕ} (l : Link L) :
    Measurable fun u : Fin j → (Link L → G) => Ge Lg τ u l := by
  unfold Ge
  refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
  exact Real.measurable_exp.comp (((meas_yF_norm i l).pow_const 2).div_const _)

theorem Ge_nonneg (τ : ℝ) {j : ℕ} (u : Fin j → (Link L → G)) (l : Link L) : 0 ≤ Ge Lg τ u l :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => (Real.exp_pos _).le)

/-- Young, then Jensen: a path average of linear terms in `‖y_i‖/√τ` -/
theorem exp_lin_le {τ a : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a) {j : ℕ} (u : Fin j → (Link L → G))
    (l : Link L) :
    Real.exp (1 / ((j + 1 : ℕ) : ℝ) * ∑ i ∈ range (j + 1), a * (‖yF Lg u i l‖ / Real.sqrt τ))
      ≤ Real.exp (2 * a ^ 2) * Ge Lg τ u l := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  set N : ℝ := ((j + 1 : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by positivity
  have t : ∀ i, a * (‖yF Lg u i l‖ / Real.sqrt τ) ≤ 2 * a ^ 2 + ‖yF Lg u i l‖ ^ 2 / (8 * τ) := by
    intro i
    set b := ‖yF Lg u i l‖ / Real.sqrt τ with hb
    have e : ‖yF Lg u i l‖ ^ 2 / (8 * τ) = b ^ 2 / 8 := by
      rw [hb, div_pow, Real.sq_sqrt hτ.le]; ring
    rw [e]
    nlinarith only [sq_nonneg (b / 4 - a), sq_nonneg b]
  have s1 : 1 / N * ∑ i ∈ range (j + 1), a * (‖yF Lg u i l‖ / Real.sqrt τ)
      ≤ 2 * a ^ 2 + 1 / N * ∑ i ∈ range (j + 1), ‖yF Lg u i l‖ ^ 2 / (8 * τ) := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => t i) (by positivity)).trans
      (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← hN, mul_add, ← mul_assoc,
      one_div_mul_cancel hN0.ne', one_mul]
  refine (Real.exp_le_exp.2 s1).trans ?_
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h := exp_avg (range (j + 1)) nonempty_range_add_one
    (fun i => ‖yF Lg u i l‖ ^ 2 / (8 * τ))
  rw [card_range] at h
  exact h

end

end UVLean.Eb
