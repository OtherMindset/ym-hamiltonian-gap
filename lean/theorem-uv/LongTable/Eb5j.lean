/- Job Eb5: 5e.  No `sorry`. -/
import LongTable.Eb5i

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

open Step

/-- `R(e, h⁻¹) = R(e⁻¹, h)` -/
theorem Rlog_inv (hK : KernelFacts D) (δ : ℝ) (e h : G) : Rlog D δ e h⁻¹ = Rlog D δ e⁻¹ h := by
  have a : D.p δ (e * h⁻¹) = D.p δ (e⁻¹ * h) := by
    rw [← hK.symm δ (e * h⁻¹), mul_inv_rev, inv_inv]
    have := hK.conj δ (e⁻¹ * h) e
    rw [← this]; congr 1; group
  unfold Rlog
  rw [a, hK.symm]

theorem meas_Rlog (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (e : G) :
    Measurable fun g => Rlog D δ e g := by
  unfold Rlog
  exact (Real.measurable_log.comp ((cont_p hK hδ).measurable.comp (measurable_const_mul e))).sub
    (Real.measurable_log.comp (cont_p hK hδ).measurable)

variable (s : Step G L)

/-- the sub-step element `e^{ξ_i/S}` -/
noncomputable def eS (Lg : LieData G) (i : ℕ) (l : Link L) : G :=
  Lg.expo ((1 / ((s.j + 1 : ℕ) : ℝ)) • s.ξ Lg i l)

/-- the exponent of `∏ p_δ(e_i g_i)/p_δ(g_i)` -/
noncomputable def SR (D : Gauge G) (Lg : LieData G) (u : Fin s.j → (Link L → G)) (l : Link L) : ℝ :=
  ∑ i ∈ range (s.j + 1), Rlog D s.δ (eS s Lg i l) (uext u (i + 1) l * (uext u i l)⁻¹)

noncomputable def Qx (Lg : LieData G) (l : Link L) : ℝ :=
  1 / (2 * s.τ) * (1 / ((s.j + 1 : ℕ) : ℝ) * ∑ i ∈ range (s.j + 1), ‖s.ξ Lg i l‖ ^ 2)

noncomputable def Le (Lg : LieData G) (u : Fin s.j → (Link L → G)) (l : Link L) : ℝ :=
  LamE Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.τ u l

theorem A_exp (hK : KernelFacts D) (hτ : 0 < s.τ) (u : Fin s.j → (Link L → G)) (l : Link L) :
    s.A D Lg u l = Real.exp (SR s D Lg u l + (Qx s Lg l - Le s Lg u l)) := by
  have hδ : 0 < s.δ := by unfold Step.δ; positivity
  unfold Step.A Afac
  rw [Real.exp_add]
  congr 1
  unfold SR
  rw [Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  unfold Rlog
  rw [Real.exp_sub, Real.exp_log (hK.pos _ hδ _), Real.exp_log (hK.pos _ hδ _)]
  rfl

theorem meas_SR (hK : KernelFacts D) (hτ : 0 < s.τ) (l : Link L) :
    Measurable fun u : Fin s.j → (Link L → G) => SR s D Lg u l := by
  have hδ : 0 < s.δ := by unfold Step.δ; positivity
  unfold SR
  refine Finset.measurable_sum _ fun i _ => ?_
  have m : ∀ k, Measurable fun u : Fin s.j → (Link L → G) => uext u k l := fun k =>
    (measurable_pi_apply l).comp (meas_uext k)
  exact (meas_Rlog hK hδ _).comp ((m (i + 1)).mul (m i).inv)

theorem meas_Le (l : Link L) :
    Measurable fun u : Fin s.j → (Link L → G) => Le s Lg u l := by
  unfold Le LamE
  refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
  refine Measurable.inner measurable_const ?_
  exact Lg.Log_meas.comp ((measurable_pi_apply l).comp (meas_uext i))

/-- `|Λ_e|` against the path average of `‖y_i‖` -/
theorem Le_le (hS : 0 < s.j + 1) {M : ℝ} (hτ : 0 < s.τ) (hκ0 : 0 ≤ s.κ Lg)
    (hκ1 : s.κ Lg ≤ 1 / 16) (hM : 0 ≤ M) (l : Link L)
    (hsm : Small Lg (s.θ Lg) (s.F Lg) l (s.m + 1) M) (u : Fin s.j → (Link L → G)) :
    |Le s Lg u l| ≤ 1 / ((s.j + 1 : ℕ) : ℝ) *
      ∑ i ∈ range (s.j + 1), 3 / 2 * M / s.τ * ‖yF Lg u i l‖ := by
  set N : ℝ := ((s.j + 1 : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by positivity
  unfold Le LamE
  rw [← hN, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (s.τ * N))]
  have each : ∀ i ∈ Ioo 0 (s.j + 1),
      |⟪(N ^ 2) • (wU Lg s.U (s.j + 1) (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) (i + 1) l
          - (2 : ℝ) • wU Lg s.U (s.j + 1) (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i l
          + wU Lg s.U (s.j + 1) (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) (i - 1) l), yF Lg u i l⟫|
        ≤ 3 / 2 * M * ‖yF Lg u i l‖ := by
    intro i hi
    obtain ⟨h0, h1⟩ := mem_Ioo.1 hi
    have h := w_two Lg s.U (s.j + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) hS hκ0 hκ1 hM hsm s.m le_rfl i
      (by omega) (by omega)
    rw [← hN] at h
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.trans ?_)
      (norm_nonneg _))
    have := mul_le_mul_of_nonneg_right hκ1 hM
    linarith
  have s1 : |∑ i ∈ Ioo 0 (s.j + 1),
      ⟪(N ^ 2) • (wU Lg s.U (s.j + 1) (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) (i + 1) l
          - (2 : ℝ) • wU Lg s.U (s.j + 1) (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i l
          + wU Lg s.U (s.j + 1) (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) (i - 1) l), yF Lg u i l⟫|
      ≤ ∑ i ∈ range (s.j + 1), 3 / 2 * M * ‖yF Lg u i l‖ := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans
      (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => by positivity))
    exact mem_range.2 (mem_Ioo.1 hi).2
  refine (mul_le_mul_of_nonneg_left s1 (by positivity)).trans (le_of_eq ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  field_simp

/-- the free-walk moment of one half of the sub-steps -/
theorem fw_half (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (e : Fin n → G) (q B : ℝ)
    (h : ∀ i, ∫⁻ g, ENNReal.ofReal (Real.exp (q * Rlog D δ (e i) g)) ∂(nu D δ)
      ≤ ENNReal.ofReal (Real.exp B)) :
    ∫⁻ x, ∏ i, ENNReal.ofReal (Real.exp (q * Rlog D δ (e i) (x i))) ∂(fw D δ n)
      ≤ ENNReal.ofReal (Real.exp (n * B)) := by
  have := nu_prob (D := D) hK hδ
  unfold fw
  rw [lint_pi_prod (nu D δ) (fun i g => ENNReal.ofReal (Real.exp (q * Rlog D δ (e i) g)))
    (fun i => (Real.measurable_exp.comp ((meas_Rlog hK hδ _).const_mul q)).ennreal_ofReal)]
  refine (prod_le_prod fun i _ => h i).trans (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← Real.exp_nat_mul]

/-- the increments of the path, read through the reversed walk -/
theorem back_inc (k : ℕ) (g : Fin (k + 1 + k) → G) (l : Fin (k + 1)) :
    uext (Tu g) (k + 1 + k - (l : ℕ) + 1) * (uext (Tu g) (k + 1 + k - (l : ℕ)))⁻¹
      = (back k g l)⁻¹ := by
  have hl : (l : ℕ) < k + 1 := l.isLt
  have U1 := U_back_walk k g l hl.le
  have U2 := U_back_walk k g (l + 1) hl
  have hz : back k g l * U (back k g) l = U (back k g) (l + 1) := by
    simp only [U, dite_eq_left hl]
  have e1 : k + 1 + k - (l : ℕ) + 1 = k + 1 + k + 1 - l := by omega
  have e0 : k + 1 + k - (l : ℕ) = k + 1 + k + 1 - (l + 1) := by omega
  have hz' : back k g l = uext (Tu g) (k + 1 + k - l) * (uext (Tu g) (k + 1 + k - l + 1))⁻¹ := by
    rw [e1, ← U1, e0, ← U2, ← hz, mul_inv_cancel_right]
  rw [hz', mul_inv_rev, inv_inv]

/-- every path is the path of its increments -/
theorem Tu_gofv {m : ℕ} (v : Fin m → G) :
    Tu (fun i : Fin m => uext v (i + 1) * (uext v i)⁻¹) = v := by
  set g : Fin m → G := fun i => uext v (i + 1) * (uext v i)⁻¹ with hg
  have h : ∀ n, n ≤ m → U g n = uext v n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn' : n < m := by omega
      simp only [U, dite_eq_left hn']
      rw [ih (by omega), hg]
      simp
  funext i
  unfold Tu
  rw [h _ (by omega)]
  simp [uext]

/-- **the transfer**: a product over all sub-steps splits into the two halves -/
theorem split_halves (k : ℕ) (g : Fin (k + 1 + k) → G) (F : ℕ → G → ℝ) :
    ∑ i ∈ range (k + 1 + k + 1), F i (uext (Tu g) (i + 1) * (uext (Tu g) i)⁻¹)
      = (∑ l : Fin (k + 1), F l (g (Fin.castAdd k l)))
        + ∑ l : Fin (k + 1), F (k + 1 + k - l) (back k g l)⁻¹ := by
  rw [show k + 1 + k + 1 = (k + 1) + (k + 1) by omega, sum_range_add]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun l _ => ?_
    have hl : (l : ℕ) < k + 1 := l.isLt
    have hij : (l : ℕ) < k + 1 + k := by omega
    have u1 : uext (Tu g) ((l : ℕ) + 1) = g ⟨l, hij⟩ * U g l := by
      rw [uext_Tu g _ (by omega)]
      simp only [U, dite_eq_left hij]
    have u0 : uext (Tu g) (l : ℕ) = U g l := uext_Tu g _ (by omega)
    rw [u1, u0, mul_inv_cancel_right]
    rfl
  · rw [← sum_range_reflect, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun l _ => ?_
    have hl : (l : ℕ) < k + 1 := l.isLt
    have hidx : k + 1 + (k + 1 - 1 - (l : ℕ)) = k + 1 + k - l := by omega
    rw [hidx, back_inc]

/-- Cauchy–Schwarz with a weight -/
theorem cs_w {α : Type*} [MeasurableSpace α] (μ : Measure α) (w P Q : α → ℝ≥0∞)
    (hw : Measurable w) (hP : Measurable P) (hQ : Measurable Q) {T : ℝ≥0∞}
    (h1 : ∫⁻ x, P x ^ 2 * w x ∂μ ≤ T) (h2 : ∫⁻ x, Q x ^ 2 * w x ∂μ ≤ T) :
    ∫⁻ x, P x * Q x * w x ∂μ ≤ T := by
  have e : ∀ φ : α → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x * w x ∂μ = ∫⁻ x, φ x ∂(μ.withDensity w) := by
    intro φ hφ
    rw [lintegral_withDensity_eq_lintegral_mul _ hw hφ]
    exact lintegral_congr fun x => mul_comm _ _
  rw [e (fun x => P x * Q x) (hP.mul hQ)]
  rw [e (fun x => P x ^ 2) (hP.pow_const 2)] at h1
  rw [e (fun x => Q x ^ 2) (hQ.pow_const 2)] at h2
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity w)
    (show Real.HolderConjugate 2 2 from Real.HolderConjugate.two_two) hP.aemeasurable
    hQ.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  refine h.trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num))
    (ENNReal.rpow_le_rpow h2 (by norm_num))).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

theorem curl_le_sum (U : Link L → G) (y : EE L L Lg.𝔤) (p : Sites L) :
    ‖curlU Lg U y p‖ ≤ ‖y (p, 0)‖ + ‖y (p + e0, 1)‖ + ‖y (p + e1, 0)‖ + ‖y (p, 1)‖ := by
  simp only [curlU, curlL_apply]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
  rw [LinearIsometryEquiv.norm_map]

set_option maxHeartbeats 1600000 in
-- the elaborator's time limit only; the kernel is unaffected
theorem s5e (hK : KernelFacts D) (hH : HeatFacts D d D0) (hG : GaussBound D d)
    (hf0 : ∀ g, 0 ≤ D.f g) (hfc : Continuous D.f)
    (hf : ∀ g, Lg.dist1 g < 1 / 4 → ‖Lg.Log g‖ ≤ 1 / 2 →
      |D.f g - ‖Lg.Log g‖ ^ 2 / Lg.ρ ^ 2| ≤ ‖Lg.Log g‖ ^ 4)
    (hρ1 : 1 ≤ Lg.ρ) (hρ2 : Lg.ρ ≤ 2)
    (hLog : ∀ g, ‖Lg.Log g‖ ≤ d g) (hde : ∀ y, d (Lg.expo y) ≤ ‖y‖)
    (hchart : ∃ C : ℝ, Chart Lg C) : S5e D Lg := by
  obtain ⟨Cc, hC⟩ := hchart
  obtain ⟨C3, hC3, h2g⟩ := two_g_nu hK hH hG 128
  obtain ⟨C4, hC4, h2f⟩ := two_f hK hH
  obtain ⟨C2, hC2, hgd⟩ := gd_mom hK hH hG
  have hρ := Lg.ρ_pos
  set C4' : ℝ := max C4 1 with hC4'
  have hC41 : 1 ≤ C4' := le_max_right _ _
  have lC4 : 0 ≤ Real.log C4' := Real.log_nonneg hC41
  have lC2 : 0 ≤ Real.log C2 := Real.log_nonneg hC2
  set C : ℝ := 60000 + 9 * C3 + Real.log C4' + Real.log C2 with hCdef
  refine ⟨C, Lg.ρ / 4, by positivity, by positivity, ?_⟩
  intro K p0 hp c hc hc1
  obtain ⟨a0, ha0, hnum⟩ := num_exists (Lg := Lg) Cc hC.C_nonneg K p0 hp c hc hc1
  refine ⟨a0, ha0, ?_⟩
  intro a ha haa L _ hL s hsc hAt p hSF q hq1 hq32
  obtain ⟨k, N⟩ := hnum a ha haa L s hsc hAt
  set τ := s.τ with hτd
  set M : ℝ := p0 a * Real.sqrt τ with hMd
  have hτ : 0 < τ := N.hτ
  have hτ4 : τ ≤ 1 / 4 := N.hτ4
  have hp1 : 1 ≤ p0 a := N.hp1
  have hp2 : 1 ≤ p0 a ^ 2 := one_le_pow₀ hp1
  have hsτ0 : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hM0 : 0 < M := by rw [hMd]; exact mul_pos (lt_of_lt_of_le one_pos hp1) hsτ0
  have hM1 : M ≤ 1 / 300 := N.hM1
  have hM2 : M ^ 2 = p0 a ^ 2 * τ := by rw [hMd, mul_pow, Real.sq_sqrt hτ.le]
  have hq0 : 0 ≤ q := by linarith
  have hjk : s.j = k + 1 + k := N.hj
  have hj1 : 1 ≤ s.j := by omega
  have hsS : s.S = s.j + 1 := rfl
  set n : ℕ := s.j + 1 with hnd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hS9 : 9 * p0 a ^ 2 ≤ (n : ℝ) := by
    have := N.hS; rwa [hsS] at this
  set δ : ℝ := s.δ with hδd
  have hδn : δ = τ / (n : ℝ) := rfl
  have hδ : 0 < δ := by rw [hδn]; positivity
  have hτn : τ = (n : ℕ) * δ := by rw [hδn]; field_simp
  have hδ4 : δ ≤ 1 / 4 := by
    rw [hδn]
    refine le_trans ?_ hτ4
    exact div_le_self hτ.le (by exact_mod_cast (show 1 ≤ n by omega))
  set κ := s.κ Lg with hκ
  have hκ0 : 0 ≤ κ := N.hκ0
  have hκ1 : κ ≤ 1 / 16 := N.hκ1
  have hsmall : ∀ l ∈ linksOf (a := L) (b := L) p, Small Lg (s.θ Lg) (s.F Lg) l (s.m + 1) M :=
    fun l hl => small_of_SF s hSF l hl
  have hdens : ∀ u : Fin s.j → (Link L → G), 0 ≤ dens D s.δ s.τ u := dens_nonneg hK hδ hτ
  have mdens : Measurable fun u : Fin s.j → (Link L → G) =>
      ENNReal.ofReal (dens D s.δ s.τ u) := (meas_dens hK hδ).ennreal_ofReal
  -- the path average of `exp(‖y_i‖²/8τ)` on one link
  have hGe : ∀ l : Link L, ∫⁻ u, ENNReal.ofReal (Ge Lg τ u l) * ENNReal.ofReal (dens D s.δ s.τ u)
      ∂(Measure.pi fun _ : Fin s.j => μL L G) ≤ ENNReal.ofReal C2 := by
    intro l
    have mv : Measurable fun v : Fin s.j → G =>
        ENNReal.ofReal (Gd8 d τ s.j (fun i => uext v (i + 1) * (uext v i)⁻¹)) := by
      refine ((meas_Gd8 hH.d_cont τ s.j).comp (measurable_pi_iff.2 fun i => ?_)).ennreal_ofReal
      exact (meas_uext _).mul (meas_uext _).inv
    have le : ∀ u : Fin s.j → (Link L → G), Ge Lg τ u l
        ≤ Gd8 d τ s.j (fun i => uext (fun k => u k l) (i + 1) * (uext (fun k => u k l) i)⁻¹) := by
      intro u
      refine Ge_Tu hLog hτ u l _ ?_
      exact (Tu_gofv _).symm
    calc _ ≤ ∫⁻ u, (fun v : Fin s.j → G =>
              ENNReal.ofReal (Gd8 d τ s.j (fun i => uext v (i + 1) * (uext v i)⁻¹)))
              (fun k => u k l) * ENNReal.ofReal (dens D s.δ s.τ u)
              ∂(Measure.pi fun _ : Fin s.j => μL L G) :=
          lintegral_mono fun u => mul_le_mul_left (ENNReal.ofReal_le_ofReal (le u)) _
      _ = brE D δ s.j (fun x => ENNReal.ofReal (Gd8 d τ s.j x)) := by
          rw [marg hK hδ hτn l _ mv]
          congr 1
          funext x
          have : (fun i : Fin s.j => uext (Tu x) (i + 1) * (uext (Tu x) i)⁻¹) = x := gof_Tu x
          simp only [this]
      _ ≤ ENNReal.ofReal C2 := hgd δ τ s.j hδ hτn hτ4 hj1
  constructor
  · intro e he
    have hsm := hsmall e he
    have hA : (fun u => s.A D Lg u e ^ q)
        = fun u => Real.exp (q * (SR s D Lg u e + (Qx s Lg e - Le s Lg u e))) := by
      funext u
      rw [A_exp s hK hτ, ← Real.exp_mul, mul_comm]
    have mA : Measurable fun u => s.A D Lg u e ^ q := by
      rw [hA]
      exact Real.measurable_exp.comp
        (((meas_SR s hK hτ e).add ((meas_Le s e).const_sub _)).const_mul q)
    refine mom_of_lintegral hK s hτ _ _ mA (fun u => ?_) (Real.exp_pos _).le ?_
    · rw [congrFun hA u]; exact (Real.exp_pos _).le
    have hξ : ∀ i, i < n → ‖s.ξ Lg i e‖ ≤ 3 * M := fun i hi =>
      xi_le hC s hκ0 hκ1 hM0.le hM1 N.hM2 e hsm i (by rw [hsS]; omega)
    have hQ : q * Qx s Lg e ≤ 144 * p0 a ^ 2 := by
      have h1 : 1 / (n : ℝ) * ∑ i ∈ range n, ‖s.ξ Lg i e‖ ^ 2 ≤ 9 * M ^ 2 := by
        have : ∑ i ∈ range n, ‖s.ξ Lg i e‖ ^ 2 ≤ ∑ _i ∈ range n, 9 * M ^ 2 :=
          sum_le_sum fun i hi => (pow_le_pow_left₀ (norm_nonneg _)
            (hξ i (mem_range.1 hi)) 2).trans (le_of_eq (by ring))
        rw [sum_const, card_range, nsmul_eq_mul] at this
        rw [one_div, inv_mul_le_iff₀ hn0]; exact this
      have h2 : Qx s Lg e ≤ 9 / 2 * p0 a ^ 2 := by
        unfold Qx
        rw [← hnd, ← hτd]
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
        rw [hM2]; field_simp
      have h0 : 0 ≤ Qx s Lg e := by
        unfold Qx
        rw [← hτd]
        exact mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
      have := mul_le_mul hq32 h2 h0 (by norm_num)
      linarith
    set P : (Fin s.j → (Link L → G)) → ℝ≥0∞ := fun u =>
      ENNReal.ofReal (Real.exp (q * SR s D Lg u e)) with hP
    set Q : (Fin s.j → (Link L → G)) → ℝ≥0∞ := fun u =>
      ENNReal.ofReal (Real.exp (q * |Le s Lg u e|)) with hQd
    have mP : Measurable P :=
      (Real.measurable_exp.comp ((meas_SR s hK hτ e).const_mul q)).ennreal_ofReal
    have mQ : Measurable Q := (Real.measurable_exp.comp
      ((continuous_abs.measurable.comp (meas_Le s e)).const_mul q)).ennreal_ofReal
    set T : ℝ := C4' * C2 * Real.exp ((9 * C3 + 18432) * p0 a ^ 2) with hT
    have hT0 : 0 ≤ T := by positivity
    have hQ2 : ∫⁻ u, Q u ^ 2 * ENNReal.ofReal (dens D s.δ s.τ u)
        ∂(Measure.pi fun _ : Fin s.j => μL L G) ≤ ENNReal.ofReal T := by
      have pt : ∀ u, Q u ^ 2 ≤ ENNReal.ofReal (Real.exp (18432 * p0 a ^ 2))
          * ENNReal.ofReal (Ge Lg τ u e) := by
        intro u
        rw [hQd]
        simp only []
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_nat_mul]
        have h1 := Le_le s (by omega) hτ hκ0 hκ1 hM0.le e hsm u
        have hMt : M / τ = p0 a / Real.sqrt τ := by
          rw [hMd, div_eq_div_iff hτ.ne' hsτ0.ne', mul_assoc, Real.mul_self_sqrt hτ.le]
        have h2 : ((2 : ℕ) : ℝ) * (q * |Le s Lg u e|)
            ≤ 1 / (n : ℝ) * ∑ i ∈ range n,
                (3 * q * p0 a) * (‖yF Lg u i e‖ / Real.sqrt τ) := by
          have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * q by positivity)
          rw [Nat.cast_ofNat, ← mul_assoc]
          refine this.trans (le_of_eq ?_)
          rw [← hτd, ← hnd, mul_left_comm, mul_sum]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [show 3 / 2 * M / τ = 3 / 2 * (M / τ) by ring, hMt]
          ring
        refine (Real.exp_le_exp.2 h2).trans ((exp_lin_le hτ (by positivity) u e).trans ?_)
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Ge_nonneg _ u e)
        have h3 : 3 * q * p0 a ≤ 96 * p0 a :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h4 := pow_le_pow_left₀ (by positivity) h3 2
        rw [mul_pow (96 : ℝ)] at h4
        linarith
      calc _ ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (18432 * p0 a ^ 2))
              * (ENNReal.ofReal (Ge Lg τ u e) * ENNReal.ofReal (dens D s.δ s.τ u))
              ∂(Measure.pi fun _ : Fin s.j => μL L G) :=
            lintegral_mono fun u => (mul_le_mul_left (pt u) _).trans_eq (mul_assoc _ _ _)
        _ ≤ ENNReal.ofReal (Real.exp (18432 * p0 a ^ 2)) * ENNReal.ofReal C2 := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_right (hGe e) _
        _ ≤ ENNReal.ofReal T := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hT, mul_comm, mul_assoc]
            refine (le_mul_of_one_le_left (by positivity) hC41).trans ?_
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 ?_) (by positivity)) (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hP2 : ∫⁻ u, P u ^ 2 * ENNReal.ofReal (dens D s.δ s.τ u)
        ∂(Measure.pi fun _ : Fin s.j => μL L G) ≤ ENNReal.ofReal T := by
      set F : (Fin s.j → G) → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (2 * q *
        ∑ i ∈ range n, Rlog D δ (eS s Lg i e) (uext v (i + 1) * (uext v i)⁻¹))) with hF
      have mF : Measurable F := by
        refine (Real.measurable_exp.comp ((Finset.measurable_sum _ fun i _ => ?_).const_mul _)
          ).ennreal_ofReal
        exact (meas_Rlog hK hδ _).comp ((meas_uext _).mul (meas_uext _).inv)
      have e1 : ∀ u : Fin s.j → (Link L → G), P u ^ 2 = F (fun k => u k e) := by
        intro u
        rw [hP, hF]
        simp only []
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2
        unfold SR
        rw [← hnd, ← hδd, Nat.cast_ofNat, ← mul_assoc]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [uext_app, uext_app]
      rw [lintegral_congr fun u => by rw [e1 u], marg hK hδ hτn e F mF]
      -- on the free walk
      have key : ∀ (j : ℕ), j = k + 1 + k → j + 1 = n →
          brE D δ j (fun x => ENNReal.ofReal (Real.exp (2 * q *
            ∑ i ∈ range n, Rlog D δ (eS s Lg i e) (uext (Tu x) (i + 1) * (uext (Tu x) i)⁻¹))))
            ≤ ENNReal.ofReal T := by
        intro j hj hjn
        subst hj
        set φ : (Fin (k + 1) → G) → ℝ≥0∞ := fun x => ∏ l : Fin (k + 1),
          ENNReal.ofReal (Real.exp (2 * q * Rlog D δ (eS s Lg l e) (x l))) with hφ
        set ψ : (Fin (k + 1) → G) → ℝ≥0∞ := fun z => ∏ l : Fin (k + 1),
          ENNReal.ofReal (Real.exp (2 * q *
            Rlog D δ (eS s Lg (k + 1 + k - l) e)⁻¹ (z l))) with hψ
        have mt : ∀ (t : ℝ) (g0 : G), Measurable fun g => ENNReal.ofReal
            (Real.exp (t * Rlog D δ g0 g)) := fun t g0 =>
          (Real.measurable_exp.comp ((meas_Rlog hK hδ _).const_mul t)).ennreal_ofReal
        have mφ : Measurable φ :=
          Finset.measurable_prod _ fun l _ => (mt _ _).comp (measurable_pi_apply l)
        have mψ : Measurable ψ :=
          Finset.measurable_prod _ fun l _ => (mt _ _).comp (measurable_pi_apply l)
        have spl : ∀ g : Fin (k + 1 + k) → G, ENNReal.ofReal (Real.exp (2 * q *
            ∑ i ∈ range n, Rlog D δ (eS s Lg i e) (uext (Tu g) (i + 1) * (uext (Tu g) i)⁻¹)))
              = φ (fun i => g (Fin.castAdd k i)) * ψ (back k g) := by
          intro g
          rw [← hjn, split_halves k g (fun i x => Rlog D δ (eS s Lg i e) x), hφ, hψ]
          simp only []
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
            ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
            ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => (Real.exp_pos _).le),
            ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← mul_sum, ← mul_sum, ← mul_add]
          congr 4
          refine sum_congr rfl fun l _ => ?_
          exact Rlog_inv hK _ _ _
        rw [show (fun x : Fin (k + 1 + k) → G => ENNReal.ofReal (Real.exp (2 * q *
              ∑ i ∈ range n, Rlog D δ (eS s Lg i e) (uext (Tu x) (i + 1) * (uext (Tu x) i)⁻¹))))
            = fun g => φ (fun i => g (Fin.castAdd k i)) * ψ (back k g) from funext spl]
        have hkn : (((k + 1 + k : ℕ) : ℝ) + 1) * δ ≤ 1 / 4 := by
          have : ((k + 1 + k : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hjn
          rw [this, ← hτn]; exact hτ4
        refine ((h2f δ k hδ hkn).1 φ ψ mφ mψ).trans ?_
        -- the sub-step elements are small
        set B : ℝ := C3 * (9 * p0 a ^ 2 / n) with hB
        have heta : (3 * M / n) ^ 2 ≤ δ := by
          rw [div_pow, mul_pow, hM2, hδn, div_le_div_iff₀ (by positivity) hn0]
          have := mul_le_mul_of_nonneg_right hS9 (show 0 ≤ τ * n by positivity)
          nlinarith only [this]
        have heB : C3 * (3 * M / n) ^ 2 / δ = B := by
          rw [hB, div_pow, mul_pow, hM2, hδn]; field_simp; ring
        have hstep : ∀ i, i < n → d (eS s Lg i e) ≤ 3 * M / n := by
          intro i hi
          refine (hde _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hnd,
            one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (hξ i hi) (by positivity)
        have q4 : |4 * q| ≤ 128 := by rw [abs_of_nonneg (by positivity)]; linarith
        have half : ∀ (ee : Fin (k + 1) → G), (∀ l, d (ee l) ≤ 3 * M / n) →
            ∫⁻ x, (∏ l : Fin (k + 1), ENNReal.ofReal (Real.exp (2 * q * Rlog D δ (ee l) (x l))))
              ^ 2 ∂(fw D δ (k + 1)) ≤ ENNReal.ofReal (Real.exp (9 * C3 * p0 a ^ 2)) := by
          intro ee hee
          have e2 : ∀ x : Fin (k + 1) → G,
              (∏ l : Fin (k + 1), ENNReal.ofReal (Real.exp (2 * q * Rlog D δ (ee l) (x l)))) ^ 2
                = ∏ l : Fin (k + 1),
                    ENNReal.ofReal (Real.exp (4 * q * Rlog D δ (ee l) (x l))) := by
            intro x
            rw [← prod_pow]
            refine prod_congr rfl fun l _ => ?_
            rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
            congr 2; push_cast; ring
          rw [lintegral_congr e2]
          refine (fw_half hK hδ (k + 1) ee (4 * q) B (fun l => ?_)).trans
            (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
          · rw [← heB]
            exact h2g δ (3 * M / n) (4 * q) (ee l) hδ hδ4 heta (hee l) q4
          · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
            have hB0 : 0 ≤ B := by positivity
            refine (mul_le_mul_of_nonneg_right hk1 hB0).trans (le_of_eq ?_)
            rw [hB]; field_simp
        have h1 := half (fun l => eS s Lg l e) (fun l => hstep _ (by omega))
        have h2 := half (fun l => (eS s Lg (k + 1 + k - l) e)⁻¹) (fun l => by
          rw [hH.d_inv]; exact hstep _ (by omega))
        refine (mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow h1 (by norm_num)) _)
          (ENNReal.rpow_le_rpow h2 (by norm_num))).trans ?_
        rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one,
          ← ENNReal.ofReal_mul hC4.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hT]
        refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
        · exact (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) hC2)
        · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      exact key s.j hjk rfl
    have hcs := cs_w (Measure.pi fun _ : Fin s.j => μL L G)
      (fun u => ENNReal.ofReal (dens D s.δ s.τ u)) P Q mdens mP mQ hP2 hQ2
    have pt : ∀ u, ENNReal.ofReal (s.A D Lg u e ^ q)
        ≤ ENNReal.ofReal (Real.exp (144 * p0 a ^ 2)) * (P u * Q u) := by
      intro u
      rw [congrFun hA u, hP, hQd]
      simp only []
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : q * -(Le s Lg u e) ≤ q * |Le s Lg u e| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) hq0
      rw [mul_add, mul_sub]
      linarith
    calc _ ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (144 * p0 a ^ 2))
            * (P u * Q u * ENNReal.ofReal (dens D s.δ s.τ u))
            ∂(Measure.pi fun _ : Fin s.j => μL L G) :=
          lintegral_mono fun u => (mul_le_mul_left (pt u) _).trans_eq (mul_assoc _ _ _)
      _ ≤ ENNReal.ofReal (Real.exp (144 * p0 a ^ 2)) * ENNReal.ofReal T := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right hcs _
      _ ≤ ENNReal.ofReal (Real.exp (C * p0 a ^ 2)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : Real.exp (144 * p0 a ^ 2) * T = Real.exp (144 * p0 a ^ 2
              + (Real.log C4' + Real.log C2 + (9 * C3 + 18432) * p0 a ^ 2)) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
              Real.exp_log (by positivity), hT]
          rw [e]
          refine Real.exp_le_exp.2 ?_
          have l4 := mul_le_mul_of_nonneg_left hp2 lC4
          have l2 := mul_le_mul_of_nonneg_left hp2 lC2
          rw [hCdef]
          nlinarith only [l4, l2, mul_nonneg hC3.le (sq_nonneg (p0 a)), hp2]
  · -- the plaquette factor
    set N' : ℝ := (n : ℝ) with hN'
    set lk : Fin 4 → Link L := ![(p, 0), (p + e0, 1), (p + e1, 0), (p, 1)] with hlk
    have hlk' : ∀ r, lk r ∈ linksOf (a := L) (b := L) p := by
      intro r; fin_cases r <;> simp [hlk, linksOf]
    have l1 : (p, (0 : Fin 2)) ∈ linksOf (a := L) (b := L) p := by simp [linksOf]
    have hpq : p ∈ plaqOf (a := L) (b := L) (p, 0) := mem_plaqOf_linksOf l1
    have hhol : Lg.dist1 (holS s.U p) < 1 / 4 ∧ ‖s.F Lg p‖ ≤ M := by
      have h := hSF (p, 0) l1 (p, 0) (ball_mono (p, 0) (Nat.zero_le _) (by simp [Ball]))
      exact h.2.2 p hpq
    have hF : Lg.Log (holS s.U p) = s.F Lg p := rfl
    have hdU : Lg.dist1 (holS s.U p) ≤ M := by
      have h := Lg.expo_Log _ hhol.1
      rw [hF] at h
      rw [← h]; exact (hC.dist_expo _).trans hhol.2
    have mB : Measurable fun u => s.B D Lg u p ^ q := by
      refine Measurable.pow_const ?_ q
      unfold Step.B Bfac LamP
      refine Real.measurable_exp.comp (Measurable.add ?_ ?_)
      · refine Measurable.const_mul (Measurable.const_mul ?_ _) _
        unfold Sp
        refine Finset.measurable_sum _ fun i _ => Measurable.const_mul
          (Measurable.sub_const (hfc.measurable.comp ?_) _) _
        have m : ∀ l : Link L, Measurable fun u : Fin s.j → (Link L → G) =>
            (xF Lg s.U (s.j + 1) (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i * uext u i) l := fun l =>
          ((measurable_pi_apply l).comp (meas_uext i)).const_mul _
        unfold holS
        exact (((m _).mul (m _)).mul (m _).inv).mul (m _).inv
      · refine Measurable.const_mul (Measurable.const_mul ?_ _) _
        unfold Sp
        refine Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _
        refine Measurable.inner measurable_const ?_
        simp only [curlU, curlL_apply]
        have m : ∀ l : Link L, Measurable fun u : Fin s.j → (Link L → G) => yF Lg u i l := fun l =>
          Lg.Log_meas.comp ((measurable_pi_apply l).comp (meas_uext i))
        refine (((?_ : Measurable _).add ?_).sub ?_).sub ?_ <;>
        exact (LinearIsometryEquiv.continuous _).measurable.comp (m _)
    refine mom_of_lintegral hK s hτ _ _ mB (fun u => Real.rpow_nonneg (Real.exp_pos _).le _)
      (Real.exp_pos _).le ?_
    have pt : ∀ u : Fin s.j → (Link L → G), s.B D Lg u p ^ q
        ≤ Real.exp (41984 * p0 a ^ 2) * (1 / 4 * ∑ r : Fin 4, Ge Lg τ u (lk r)) := by
      intro u
      have hy0 := yF_ends Lg s.j u
      set x : ℕ → Link L → G := fun i =>
        xF Lg s.U n (s.m + 1) κ (s.θ Lg) (s.F Lg) i with hx
      -- the potential along the base path
      have hfx : ∀ i, i ≤ n → D.f (holS (x i) p) ≤ 1152 * M ^ 2 := by
        intro i hi
        have hz : ∀ l ∈ linksOf (a := L) (b := L) p,
            ‖zF Lg s.U n (s.m + 1) κ (s.θ Lg) (s.F Lg) i l‖ ≤ (5 / 4) * M := fun l hl =>
          z_le Lg s.U n κ (s.θ Lg) (s.F Lg) (by omega) hκ0 hκ1 hM0.le (hsmall l hl) i hi
        have dx : Lg.dist1 (holS (x i) p) ≤ 6 * M := by
          have := dist_holS hC s.U
            (fun l => zF Lg s.U n (s.m + 1) κ (s.θ Lg) (s.F Lg) i l) p
          have z1 := hz _ (hlk' 0); have z2 := hz _ (hlk' 1)
          have z3 := hz _ (hlk' 2); have z4 := hz _ (hlk' 3)
          simp only [hlk, Matrix.cons_val] at z1 z2 z3 z4
          exact this.trans (by linarith)
        have dx4 : Lg.dist1 (holS (x i) p) < 1 / 4 := lt_of_le_of_lt dx (by linarith)
        have hA : ‖Lg.Log (holS (x i) p)‖ ≤ 24 * M := by
          refine (Log_le_chord hρ2 _ dx4).trans ?_; linarith
        have h := (abs_le.1 (hf _ dx4 (hA.trans (by linarith)))).2
        set t := ‖Lg.Log (holS (x i) p)‖ with ht
        have t0 : 0 ≤ t := norm_nonneg _
        have t2 : t ^ 2 ≤ 576 * M ^ 2 :=
          (pow_le_pow_left₀ t0 hA 2).trans (le_of_eq (by ring))
        have t4 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one t0 (hA.trans (by linarith)) (by norm_num)
        have tr : t ^ 2 / Lg.ρ ^ 2 ≤ t ^ 2 := div_le_self (sq_nonneg _) (one_le_pow₀ hρ1)
        linarith
      -- `Φ` along the path
      have hΦ : ∀ i, i ≤ n →
          ‖PhiF Lg s.U n s.m κ (s.θ Lg) (s.F Lg) i p‖ ≤ 7 * M := by
        intro i hi
        have e1' : PhiF Lg s.U n (s.m + 1) κ (s.θ Lg) (s.F Lg) i p
            = s.F Lg p + curlU Lg s.U
              (zF Lg s.U n (s.m + 1) κ (s.θ Lg) (s.F Lg) i) p := by
          simp only [PhiF, zF, wU, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply]
          abel
        have dd := phi_diff Lg s.U n κ (s.θ Lg) (s.F Lg) (by omega) hκ0 hκ1 hM0.le s.m p
          hsmall i hi
        rw [e1'] at dd
        have d2 : 12 * κ * M * (2 * κ) ^ s.m ≤ M := by
          have h1 : 12 * κ * M ≤ 1 * M := mul_le_mul_of_nonneg_right (by linarith) hM0.le
          have h2 : (2 * κ) ^ s.m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          exact (mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (by linarith)).trans
            (le_of_eq (by ring))
        have hz := curl_le (fun z => Lg.Ad (s.U (z, 0))) (fun z => Lg.Ad (s.U (z, 0) * s.U (z + e0, 1)))
          (fun z => Lg.Ad (s.U (z, 0) * s.U (z + e0, 1)))
          (fun z => Lg.Ad (s.U (z, 0) * s.U (z + e0, 1) * (s.U (z + e1, 0))⁻¹))
          (zF Lg s.U n (s.m + 1) κ (s.θ Lg) (s.F Lg) i) p (B := (5 / 4) * M) (fun l hl =>
            z_le Lg s.U n κ (s.θ Lg) (s.F Lg) (by omega) hκ0 hκ1 hM0.le (hsmall l hl) i hi)
        have hz' : ‖curlU Lg s.U (zF Lg s.U n (s.m + 1) κ (s.θ Lg) (s.F Lg) i) p‖ ≤ 5 * M :=
          le_trans hz (le_of_eq (by ring))
        have t := norm_le_norm_add_norm_sub
          (s.F Lg p + curlU Lg s.U (zF Lg s.U n (s.m + 1) κ (s.θ Lg) (s.F Lg) i) p)
          (PhiF Lg s.U n s.m κ (s.θ Lg) (s.F Lg) i p)
        have u1 := norm_add_le (s.F Lg p)
          (curlU Lg s.U (zF Lg s.U n (s.m + 1) κ (s.θ Lg) (s.F Lg) i) p)
        have := hhol.2
        linarith [dd.trans d2]
      set w : Fin 4 → ℝ := fun r => 1 / N' * ∑ i ∈ range n,
        (4 * q * p0 a) * (‖yF Lg u i (lk r)‖ / Real.sqrt τ) with hw
      set df : ℕ → ℝ := fun i => D.f (holS (x i * uext u i) p) - D.f (holS (x i) p) with hdf
      set ip : ℕ → ℝ := fun i =>
        ⟪PhiF Lg s.U n s.m κ (s.θ Lg) (s.F Lg) i p, curlU Lg s.U (yF Lg u i) p⟫ with hip
      have h1 : -(Sp n df) ≤ N' * (1152 * M ^ 2) := by
        have u0 : uext u 0 = 1 := rfl
        have un : uext u n = 1 := by rw [hnd]; simp [uext]
        rw [sp_interior n (by omega) df (by rw [hdf]; simp [u0]) (by rw [hdf]; simp [un]),
          ← sum_neg_distrib]
        refine (sum_le_sum (g := fun _ => 1152 * M ^ 2) fun i hi => ?_).trans ?_
        · have := hf0 (holS (x i * uext u i) p)
          have := hfx i (mem_Ioo.1 hi).2.le
          simp only [hdf]; linarith
        · rw [sum_const, Nat.card_Ioo, nsmul_eq_mul, hN']
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n - 0 - 1 ≤ n by omega))
            (by positivity)
      have h2 : Sp n ip ≤ 7 * M * ∑ i ∈ range n, ∑ r : Fin 4, ‖yF Lg u i (lk r)‖ := by
        rw [sp_interior n (by omega) ip (by rw [hip]; simp only [hy0.1, map_zero,
            PiLp.zero_apply, inner_zero_right]) (by
              have : yF Lg u n = 0 := hy0.2
              rw [hip]; simp only [this, map_zero, PiLp.zero_apply, inner_zero_right]),
          mul_sum]
        refine (sum_le_sum (g := fun i => 7 * M * ∑ r : Fin 4, ‖yF Lg u i (lk r)‖)
          fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg
            (fun i hi => mem_range.2 (mem_Ioo.1 hi).2) fun i _ _ =>
              mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _))
        have hc4 : ‖curlU Lg s.U (yF Lg u i) p‖ ≤ ∑ r : Fin 4, ‖yF Lg u i (lk r)‖ := by
          rw [Fin.sum_univ_four]
          exact curl_le_sum _ _ _
        exact (real_inner_le_norm _ _).trans (mul_le_mul (hΦ i (mem_Ioo.1 hi).2.le) hc4
          (norm_nonneg _) (by positivity))
      have hBe : s.B D Lg u p ^ q
          = Real.exp (q * (-(s.c ^ 2 / τ) * (1 / N' * Sp n df)
              + 2 * κ / τ * (1 / N' * Sp n ip))) := by
        rw [mul_comm q, Real.exp_mul]
        rfl
      have hc2 : s.c ^ 2 ≤ 1 / 4 := by
        rw [hsc]
        have : c ≤ 1 / 2 := by linarith
        nlinarith only [this, hc]
      have t1 : q * (-(s.c ^ 2 / τ) * (1 / N' * Sp n df)) ≤ 9216 * p0 a ^ 2 := by
        have e : -(s.c ^ 2 / τ) * (1 / N' * Sp n df) = s.c ^ 2 / τ * (1 / N' * -(Sp n df)) := by
          ring
        have a1 : 1 / N' * -(Sp n df) ≤ 1152 * M ^ 2 := by
          refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
          rw [← mul_assoc, one_div_mul_cancel hn0.ne', one_mul]
        have a2 : s.c ^ 2 / τ * (1 / N' * -(Sp n df)) ≤ 288 * p0 a ^ 2 := by
          refine (mul_le_mul_of_nonneg_left a1 (div_nonneg (sq_nonneg _) hτ.le)).trans ?_
          refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc2 hτ.le)
            (by positivity)).trans (le_of_eq ?_)
          rw [hM2]; field_simp; ring
        rw [e]
        refine (mul_le_mul_of_nonneg_left a2 hq0).trans ?_
        have := mul_le_mul_of_nonneg_right hq32 (show 0 ≤ 288 * p0 a ^ 2 by positivity)
        linarith
      have t2 : q * (2 * κ / τ * (1 / N' * Sp n ip)) ≤ 1 / 4 * ∑ r : Fin 4, w r := by
        have hMt : M / τ = p0 a / Real.sqrt τ := by
          rw [hMd, div_eq_div_iff hτ.ne' hsτ0.ne', mul_assoc, Real.mul_self_sqrt hτ.le]
        set Y : ℝ := ∑ i ∈ range n, ∑ r : Fin 4, ‖yF Lg u i (lk r)‖ with hY
        have Y0 : 0 ≤ Y := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
        have a1 : 2 * κ / τ * (1 / N' * Sp n ip) ≤ 2 * κ / τ * (1 / N' * (7 * M * Y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
            (div_nonneg (by linarith) hτ.le)
        have a2 : 2 * κ / τ * (1 / N' * (7 * M * Y)) ≤ (M / τ) * (1 / N' * Y) := by
          have e : 2 * κ / τ * (1 / N' * (7 * M * Y)) = (14 * κ) * ((M / τ) * (1 / N' * Y)) := by
            ring
          rw [e]
          exact mul_le_of_le_one_left (mul_nonneg (div_nonneg hM0.le hτ.le)
            (mul_nonneg (by positivity) Y0)) (by linarith)
        have a3 : 1 / 4 * ∑ r : Fin 4, w r = q * ((M / τ) * (1 / N' * Y)) := by
          have e : ∑ r : Fin 4, w r = 4 * q * (p0 a / Real.sqrt τ) * (1 / N' * Y) := by
            have e0 : ∀ r : Fin 4, w r = 4 * q * (p0 a / Real.sqrt τ)
                * (1 / N' * ∑ i ∈ range n, ‖yF Lg u i (lk r)‖) := by
              intro r
              simp only [hw, mul_sum]
              refine sum_congr rfl fun i _ => ?_
              ring
            rw [sum_congr rfl fun r _ => e0 r, ← mul_sum, ← mul_sum, sum_comm]
          rw [e, hMt]; ring
        rw [a3]
        exact mul_le_mul_of_nonneg_left (a1.trans a2) hq0
      have t3 : Real.exp (1 / 4 * ∑ r : Fin 4, w r)
          ≤ 1 / 4 * ∑ r : Fin 4, Real.exp (w r) := by
        have h := exp_avg (univ : Finset (Fin 4)) univ_nonempty w
        rw [card_univ, Fintype.card_fin] at h
        exact_mod_cast h
      have t4 : ∀ r, Real.exp (w r) ≤ Real.exp (32768 * p0 a ^ 2) * Ge Lg τ u (lk r) := by
        intro r
        refine (exp_lin_le hτ (by positivity) u (lk r)).trans ?_
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Ge_nonneg _ u _)
        have h3 : 4 * q * p0 a ≤ 128 * p0 a :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h4 := pow_le_pow_left₀ (by positivity) h3 2
        rw [mul_pow (128 : ℝ)] at h4
        linarith
      rw [hBe, mul_add, Real.exp_add]
      have f1 : Real.exp (q * (-(s.c ^ 2 / τ) * (1 / N' * Sp n df)))
          ≤ Real.exp (9216 * p0 a ^ 2) := Real.exp_le_exp.2 t1
      have f2 : Real.exp (q * (2 * κ / τ * (1 / N' * Sp n ip)))
          ≤ Real.exp (32768 * p0 a ^ 2) * (1 / 4 * ∑ r : Fin 4, Ge Lg τ u (lk r)) := by
        refine (Real.exp_le_exp.2 t2).trans (t3.trans ?_)
        rw [mul_left_comm, mul_sum univ _ (Real.exp (32768 * p0 a ^ 2))]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => t4 r) (by norm_num)
      refine (mul_le_mul f1 f2 (Real.exp_pos _).le (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have mGe : ∀ l : Link L, Measurable fun u : Fin s.j → (Link L → G) =>
        ENNReal.ofReal (Ge Lg τ u l) * ENNReal.ofReal (dens D s.δ s.τ u) :=
      fun l => (meas_Ge τ l).ennreal_ofReal.mul mdens
    calc _ ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (41984 * p0 a ^ 2) * (1 / 4)) *
              ∑ r : Fin 4, (ENNReal.ofReal (Ge Lg τ u (lk r))
                * ENNReal.ofReal (dens D s.δ s.τ u))
            ∂(Measure.pi fun _ : Fin s.j => μL L G) := by
          refine lintegral_mono fun u => ?_
          refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pt u)) _).trans_eq ?_
          rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => Ge_nonneg _ u _), mul_assoc, sum_mul]
      _ ≤ ENNReal.ofReal (Real.exp (41984 * p0 a ^ 2) * (1 / 4))
              * ∑ r : Fin 4, ENNReal.ofReal C2 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum univ (fun r _ => mGe (lk r))]
          exact mul_le_mul_right (sum_le_sum fun r _ => hGe (lk r)) _
      _ ≤ ENNReal.ofReal (Real.exp (C * p0 a ^ 2)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast 4,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e2 : C2 = Real.exp (Real.log C2) := (Real.exp_log (by positivity)).symm
          have e : Real.exp (41984 * p0 a ^ 2) * (1 / 4) * (((4 : ℕ) : ℝ) * C2)
              = Real.exp (41984 * p0 a ^ 2 + Real.log C2) := by
            rw [Real.exp_add, ← e2]; push_cast; ring
          rw [e]
          refine Real.exp_le_exp.2 ?_
          have l2 := mul_le_mul_of_nonneg_left hp2 lC2
          have l4 := mul_nonneg lC4 (sq_nonneg (p0 a))
          rw [hCdef]
          nlinarith only [l4, l2, mul_nonneg hC3.le (sq_nonneg (p0 a)), hp2]

end

end UVLean.Eb
