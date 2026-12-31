/- Job Eb5: the moment tools (one-link marginal) and 5a. -/
import LongTable.Eb5a
import LongTable.Eb2e

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 UVLean.Chain MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp

/-! ### `‖Log g‖ ≤ d g`, everywhere -/

theorem u1_norm_Log_le (g : Circle) : ‖lieU1.Log g‖ ≤ Gauss.dist1 g := by
  show ‖Complex.arg (g : ℂ)‖ ≤ |Complex.arg (g : ℂ)|
  rw [Real.norm_eq_abs]

theorem su2_norm_Log_le (g : S3) : ‖lieSU2.Log g‖ ≤ Gauss.dist2 g := by
  show ‖LieSU2.logq g‖ ≤ 2 * Real.arccos (S3.val g).re
  unfold LieSU2.logq
  have h0 : 0 ≤ Real.arccos (S3.val g).re := Real.arccos_nonneg _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases eq_or_ne ‖(S3.val g).im‖ 0 with h | h
  · rw [h]; simp; positivity
  · rw [mul_assoc, div_mul_cancel₀ _ h]

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G} {d : G → ℝ} {D0 : ℕ} {L : ℕ} [NeZero L]

open Step

theorem meas_dens (hK : KernelFacts D) {δ τ : ℝ} (hδ : 0 < δ) {j : ℕ} :
    Measurable (dens (L := L) (j := j) D δ τ) := by
  unfold dens
  refine (Finset.measurable_prod _ fun i _ => ?_).div_const _
  exact (cont_qf D hK hδ).measurable.comp ((meas_uext i).prodMk (meas_uext (i + 1)))

theorem dens_nonneg (hK : KernelFacts D) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) {j : ℕ}
    (u : Fin j → (Link L → G)) : 0 ≤ dens D δ τ u := by
  unfold dens
  refine div_nonneg (prod_nonneg fun i _ => ?_) (pow_nonneg (hK.pos τ hτ 1).le _)
  exact prod_nonneg fun e _ => (hK.pos δ hδ _).le

/-- a moment bound from a bound on the Lebesgue integral -/
theorem mom_of_lintegral (hK : KernelFacts D) (s : Step G L) (hτ : 0 < s.τ)
    (g : (Fin s.j → (Link L → G)) → ℝ) (b : ℝ) (hg : Measurable g) (g0 : ∀ u, 0 ≤ g u)
    (hb : 0 ≤ b)
    (h : ∫⁻ u, ENNReal.ofReal (g u) * ENNReal.ofReal (dens D s.δ s.τ u)
        ∂(Measure.pi fun _ : Fin s.j => μL L G) ≤ ENNReal.ofReal b) :
    s.Mom D g b := by
  have hδ : 0 < s.δ := by unfold Step.δ; positivity
  have m : Measurable fun u => g u * dens D s.δ s.τ u := hg.mul (meas_dens hK hδ)
  have n : ∀ u, 0 ≤ g u * dens D s.δ s.τ u :=
    fun u => mul_nonneg (g0 u) (dens_nonneg hK hδ hτ u)
  have e : ∫⁻ u, ENNReal.ofReal (g u * dens D s.δ s.τ u)
      ∂(Measure.pi fun _ : Fin s.j => μL L G) ≤ ENNReal.ofReal b := by
    refine le_trans (le_of_eq (lintegral_congr fun u => ?_)) h
    exact ENNReal.ofReal_mul (g0 u)
  have i : Integrable (fun u => g u * dens D s.δ s.τ u) (Measure.pi fun _ : Fin s.j => μL L G) :=
    ⟨m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ n)).2
      (lt_of_le_of_lt e ENNReal.ofReal_lt_top)⟩
  refine ⟨i, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ n) m.aestronglyMeasurable]
  exact le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top e) (ENNReal.toReal_ofReal hb).le

/-- **the marginal of one bridge** -/
theorem marg (hK : KernelFacts D) {j : ℕ} {δ τ : ℝ} (hδ : 0 < δ) (hτ : τ = (j + 1 : ℕ) * δ)
    (e : Link L) (φ : (Fin j → G) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ u, φ (fun i => u i e) * ENNReal.ofReal (dens D δ τ u)
        ∂(Measure.pi fun _ : Fin j => μL L G)
      = brE D δ j (fun g => φ (Tu g)) := by
  have h := s50c hK L j δ τ hδ hτ (Function.update (fun _ _ => 1) e φ) (fun e' => by
    rcases eq_or_ne e' e with h | h
    · subst h; rw [Function.update_self]; exact hφ
    · rw [Function.update_of_ne h]; exact measurable_const)
  have e1 : ∀ u : Fin j → (Link L → G),
      (∏ e', Function.update (fun _ _ => (1 : ℝ≥0∞)) e φ e' (fun i => u i e'))
        = φ (fun i => u i e) := by
    intro u
    rw [prod_eq_single e]
    · rw [Function.update_self]
    · intro b _ hb; rw [Function.update_of_ne hb]
    · intro h; exact absurd (mem_univ _) h
  simp_rw [e1] at h
  rw [h, prod_eq_single e]
  · rw [Function.update_self]
  · intro b _ hb; rw [Function.update_of_ne hb]; exact brE_one hK hδ j
  · intro h; exact absurd (mem_univ _) h

theorem sq_le_exp8 {X : ℝ} (hX : 0 ≤ X) : X ^ 2 ≤ 128 * Real.exp (X / 8) := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ X / 8 by positivity)
  nlinarith

/-- fourth moment of `Log u_i` on one link -/
theorem four_mom (hK : KernelFacts D) (hH : HeatFacts D d D0) (hG : GaussBound D d)
    (hLog : ∀ g, ‖Lg.Log g‖ ≤ d g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (j : ℕ) (δ τ : ℝ), 0 < δ → τ = (j + 1 : ℕ) * δ →
      τ ≤ 1 / 4 → 1 ≤ j → ∀ (e : Link L) (i : ℕ), 1 ≤ i → i ≤ j →
      ∫⁻ u, ENNReal.ofReal (‖yF Lg u i e‖ ^ 4) * ENNReal.ofReal (dens D δ τ u)
        ∂(Measure.pi fun _ : Fin j => μL L G) ≤ ENNReal.ofReal (C * τ ^ 2) := by
  obtain ⟨C, hC, h⟩ := two_e hK hH hG
  refine ⟨128 * C, by positivity, ?_⟩
  intro L _ j δ τ hδ hτ hτ4 hj e i hi hij
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ' : ((j : ℝ) + 1) * δ = τ := by rw [hτ]; push_cast; ring
  set φ : (Fin j → G) → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (128 * τ ^ 2) * ENNReal.ofReal (Real.exp (1 / 8 * d (uext v i) ^ 2 / τ))
    with hφ
  have hφm : Measurable φ := by
    refine Measurable.const_mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ?_)) _
    exact (((hH.d_cont.measurable.comp (meas_uext i)).pow_const 2).const_mul _).div_const _
  have pt : ∀ u : Fin j → (Link L → G),
      ENNReal.ofReal (‖yF Lg u i e‖ ^ 4) ≤ φ (fun k => u k e) := by
    intro u
    have hx : uext (fun k => u k e) i = uext u i e := by
      cases i with
      | zero => rfl
      | succ k =>
        simp only [uext]
        split <;> rfl
    rw [hφ]
    simp only [hx]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖yF Lg u i e‖ ≤ d (uext u i e) := hLog _
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans ?_
    set x := d (uext u i e)
    have h2 := sq_le_exp8 (show 0 ≤ x ^ 2 / τ by positivity)
    have h3 : x ^ 4 = τ ^ 2 * (x ^ 2 / τ) ^ 2 := by
      field_simp
    have h4 : 1 / 8 * x ^ 2 / τ = x ^ 2 / τ / 8 := by ring
    rw [h3, h4]
    calc τ ^ 2 * (x ^ 2 / τ) ^ 2 ≤ τ ^ 2 * (128 * Real.exp (x ^ 2 / τ / 8)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 128 * τ ^ 2 * Real.exp (x ^ 2 / τ / 8) := by ring
  calc _ ≤ ∫⁻ u, φ (fun k => u k e) * ENNReal.ofReal (dens D δ τ u)
          ∂(Measure.pi fun _ : Fin j => μL L G) :=
        lintegral_mono fun u => mul_le_mul_left (pt u) _
    _ = brE D δ j (fun g => φ (Tu g)) := marg hK hδ hτ e φ hφm
    _ ≤ ENNReal.ofReal (128 * C * τ ^ 2) := by
        have hb := (h δ j hδ hj (by rw [hτ']; exact hτ4)).1 i hi hij (1 / 8) le_rfl
        rw [hτ'] at hb
        have e2 : brE D δ j (fun g => φ (Tu g)) = ENNReal.ofReal (128 * τ ^ 2)
            * brE D δ j (fun g => ENNReal.ofReal (Real.exp (1 / 8 * d (U g i) ^ 2 / τ))) := by
          unfold brE
          rw [← mul_div_assoc]
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun g => ?_
          simp only [hφ, uext_Tu g i hij]
          ring
        rw [e2, show (128 : ℝ) * C * τ ^ 2 = 128 * τ ^ 2 * C by ring,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 128 * τ ^ 2)]
        exact mul_le_mul_right hb _

/-- **5a** -/
theorem s5a (hK : KernelFacts D) (hH : HeatFacts D d D0) (hG : GaussBound D d)
    (hLog : ∀ g, ‖Lg.Log g‖ ≤ d g) : S5a D Lg := by
  obtain ⟨C, hC, h4⟩ := four_mom hK hH hG hLog
  have hρ := Lg.ρ_pos
  refine ⟨Real.sqrt (256 * C) / Lg.ρ ^ 2, by positivity, ?_⟩
  intro L _ _ s hc _ hτ hτ4 hj p
  have hδ : 0 < s.δ := by unfold Step.δ; positivity
  have hS : (0 : ℝ) < (s.S : ℝ) := by unfold Step.S; positivity
  have hτS : s.τ = (s.j + 1 : ℕ) * s.δ := by
    unfold Step.δ; field_simp
  set links := linksOf (a := L) (b := L) p with hlinks
  have hcard : links.card ≤ 4 := by
    rw [hlinks]; unfold linksOf
    exact card_le_four
  have hym : ∀ i e, Measurable fun u : Fin s.j → (Link L → G) => yF Lg u i e := by
    intro i e
    exact Lg.Log_meas.comp ((measurable_pi_apply e).comp (meas_uext i))
  set Y : (Fin s.j → (Link L → G)) → ℝ := fun u =>
    ∑ i ∈ Ioo 0 s.S, ∑ e ∈ links, ‖yF Lg u i e‖ ^ 4 with hY
  set K : ℝ := s.κ Lg ^ 2 / s.τ ^ 2 * (64 / s.S) with hKc
  have hK0 : 0 ≤ K := by positivity
  have pt : ∀ u, s.fU Lg u p ^ 2 ≤ K * Y u := by
    intro u
    set g : ℕ → ℝ := fun i => ‖curlU Lg s.U (yF Lg u i) p‖ ^ 2 with hg
    have g0 : ∀ i, 0 ≤ g i := fun i => by positivity
    have hends := yF_ends Lg s.j u
    have gz : ∀ i, yF Lg u i = 0 → g i = 0 := by
      intro i hi; simp [hg, hi]
    have hsp : Sp s.S g = ∑ i ∈ Ioo 0 s.S, g i :=
      sp_interior s.S (by unfold Step.S; positivity) g (gz _ hends.1) (gz _ hends.2)
    have hV0 : 0 ≤ s.V Lg u p := by
      unfold Step.V
      rw [hsp]
      have : 0 ≤ s.κ Lg := by unfold Step.κ; positivity
      exact mul_nonneg (div_nonneg this hτ.le)
        (mul_nonneg (by positivity) (sum_nonneg fun i _ => g0 i))
    have f1 : s.fU Lg u p ^ 2 ≤ s.V Lg u p ^ 2 := by
      unfold Step.fU
      have h1 : Real.exp (-s.V Lg u p) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 := Real.add_one_le_exp (-s.V Lg u p)
      exact sq_le_sq' (by linarith) (by linarith)
    have gi : ∀ i, g i ^ 2 ≤ 64 * ∑ e ∈ links, ‖yF Lg u i e‖ ^ 4 := by
      intro i
      have c1 : ‖curlU Lg s.U (yF Lg u i) p‖ ≤ ∑ e ∈ links, ‖yF Lg u i e‖ := by
        have z0 := (e_ne_zero (L := L) ‹_›).1
        have z1 := (e_ne_zero (L := L) ‹_›).2
        have hsum : ∑ e ∈ links, ‖yF Lg u i e‖ = ‖yF Lg u i (p, 0)‖ + ‖yF Lg u i (p + e0, 1)‖
            + ‖yF Lg u i (p + e1, 0)‖ + ‖yF Lg u i (p, 1)‖ := by
          rw [hlinks]; unfold linksOf
          rw [sum_insert, sum_insert, sum_insert, sum_singleton]
          · ring
          all_goals simp [Prod.ext_iff, z0, z1]
        rw [hsum]
        simp only [curlU, curlL, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, curlFn]
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ?_ (LinearIsometryEquiv.norm_map _ _).le
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ?_ (LinearIsometryEquiv.norm_map _ _).le
        refine (norm_add_le _ _).trans ?_
        exact add_le_add (LinearIsometryEquiv.norm_map _ _).le
          (LinearIsometryEquiv.norm_map _ _).le
      have c2 : g i ≤ 4 * ∑ e ∈ links, ‖yF Lg u i e‖ ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) c1 2).trans ?_
        refine (sq_sum_le_card_mul_sum_sq (s := links) (f := fun e => ‖yF Lg u i e‖)).trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (sum_nonneg fun _ _ => by positivity)
      have c3 : (∑ e ∈ links, ‖yF Lg u i e‖ ^ 2) ^ 2 ≤ 4 * ∑ e ∈ links, ‖yF Lg u i e‖ ^ 4 := by
        refine (sq_sum_le_card_mul_sum_sq (s := links) (f := fun e => ‖yF Lg u i e‖ ^ 2)).trans ?_
        simp_rw [← pow_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (sum_nonneg fun _ _ => by positivity)
      calc g i ^ 2 ≤ (4 * ∑ e ∈ links, ‖yF Lg u i e‖ ^ 2) ^ 2 := pow_le_pow_left₀ (g0 i) c2 2
        _ = 16 * (∑ e ∈ links, ‖yF Lg u i e‖ ^ 2) ^ 2 := by ring
        _ ≤ 16 * (4 * ∑ e ∈ links, ‖yF Lg u i e‖ ^ 4) := by linarith
        _ = 64 * ∑ e ∈ links, ‖yF Lg u i e‖ ^ 4 := by ring
    have j1 : (∑ i ∈ Ioo 0 s.S, g i) ^ 2 ≤ s.S * ∑ i ∈ Ioo 0 s.S, g i ^ 2 := by
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right ?_
        (sum_nonneg fun _ _ => by positivity))
      exact_mod_cast (show (Ioo 0 s.S).card ≤ s.S by simp)
    have j2 : ∑ i ∈ Ioo 0 s.S, g i ^ 2 ≤ 64 * Y u := by
      rw [hY]; simp only []
      rw [mul_sum]
      exact sum_le_sum fun i _ => gi i
    refine f1.trans ?_
    unfold Step.V
    rw [hsp, hKc]
    have j3 : (1 / (s.S : ℝ) * ∑ i ∈ Ioo 0 s.S, g i) ^ 2 ≤ 64 / s.S * Y u := by
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left (j1.trans (mul_le_mul_of_nonneg_left j2 hS.le))
        (by positivity)).trans (le_of_eq ?_)
      field_simp
    rw [mul_pow, div_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left j3 (by positivity)
  have hYm : Measurable Y :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun e _ => (hym i e).norm.pow_const 4
  refine mom_of_lintegral hK s hτ _ _ ?_ (fun u => sq_nonneg _) (sq_nonneg _) ?_
  · have hVm : Measurable fun u => s.V Lg u p := by
      unfold Step.V Sp
      refine (Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _).const_mul _
      refine (Measurable.norm ?_ |>.pow_const 2).const_mul _
      have hym' : Measurable fun u : Fin s.j → (Link L → G) => yF Lg u i := by
        unfold yF
        exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun l => hym i l)
      exact (((PiLp.continuous_apply 2 _ p).comp
        (curlU Lg s.U).continuous_of_finiteDimensional).measurable).comp hym'
    unfold Step.fU
    exact ((Real.measurable_exp.comp hVm.neg).sub_const 1).pow_const 2
  have hτ2 : ∀ i ∈ Ioo 0 s.S, ∀ e ∈ links,
      ∫⁻ u, ENNReal.ofReal (‖yF Lg u i e‖ ^ 4) * ENNReal.ofReal (dens D s.δ s.τ u)
        ∂(Measure.pi fun _ : Fin s.j => μL L G) ≤ ENNReal.ofReal (C * s.τ ^ 2) := by
    intro i hi e _
    rw [mem_Ioo] at hi
    have : i ≤ s.j := by unfold Step.S at hi; omega
    exact h4 L s.j s.δ s.τ hδ hτS hτ4 hj e i hi.1 this
  have dm := meas_dens (L := L) (j := s.j) (τ := s.τ) hK hδ
  have tm : ∀ i e, Measurable fun u : Fin s.j → (Link L → G) =>
      ENNReal.ofReal (‖yF Lg u i e‖ ^ 4) * ENNReal.ofReal (dens D s.δ s.τ u) := fun i e =>
    ((hym i e).norm.pow_const 4).ennreal_ofReal.mul dm.ennreal_ofReal
  have EY : ∫⁻ u, ENNReal.ofReal (Y u) * ENNReal.ofReal (dens D s.δ s.τ u)
      ∂(Measure.pi fun _ : Fin s.j => μL L G)
      ≤ ENNReal.ofReal (s.S * (4 * (C * s.τ ^ 2))) := by
    have e1 : ∀ u, ENNReal.ofReal (Y u) * ENNReal.ofReal (dens D s.δ s.τ u)
        = ∑ i ∈ Ioo 0 s.S, ∑ e ∈ links,
          ENNReal.ofReal (‖yF Lg u i e‖ ^ 4) * ENNReal.ofReal (dens D s.δ s.τ u) := by
      intro u
      rw [hY]; simp only []
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun _ _ => by positivity), sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), sum_mul]
    simp_rw [e1]
    rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun e _ => tm i e]
    have b1 : ∀ i ∈ Ioo 0 s.S, ∫⁻ u, ∑ e ∈ links,
        ENNReal.ofReal (‖yF Lg u i e‖ ^ 4) * ENNReal.ofReal (dens D s.δ s.τ u)
          ∂(Measure.pi fun _ : Fin s.j => μL L G) ≤ ENNReal.ofReal (4 * (C * s.τ ^ 2)) := by
      intro i hi
      rw [lintegral_finsetSum _ fun e _ => tm i e]
      refine (sum_le_sum fun e he => hτ2 i hi e he).trans ?_
      rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      exact mul_le_mul_left (by simpa using (show ((links.card : ℝ≥0∞)) ≤ 4 by
        exact_mod_cast hcard)) _
    refine (sum_le_sum b1).trans ?_
    rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul_left (by exact_mod_cast (show (Ioo 0 s.S).card ≤ s.S by simp)) _
  calc _ ≤ ∫⁻ u, ENNReal.ofReal K * (ENNReal.ofReal (Y u) * ENNReal.ofReal (dens D s.δ s.τ u))
        ∂(Measure.pi fun _ : Fin s.j => μL L G) := by
        refine lintegral_mono fun u => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul hK0]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pt u)) _
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (s.S * (4 * (C * s.τ ^ 2))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right EY _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hK0]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hsq : Real.sqrt (256 * C) ^ 2 = 256 * C := Real.sq_sqrt (by positivity)
        rw [hKc]
        unfold Step.κ
        rw [mul_pow (Real.sqrt (256 * C) / Lg.ρ ^ 2), div_pow (Real.sqrt (256 * C)), hsq]
        field_simp
        ring

end

end UVLean.Eb
