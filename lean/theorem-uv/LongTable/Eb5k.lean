/- Job Eb5: (6.1), `E (f^U_p)² ≤ (C1 c²)²` and `E (f_p − f^U_p)² ≤ (polylog·√τ)²`. -/
import LongTable.Eb5j

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 UVLean.Chain MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G} {L : ℕ} [NeZero L]

open Step

variable (s : Step G L)

theorem meas_A (hK : KernelFacts D) (hτ : 0 < s.τ) (e : Link L) :
    Measurable fun u => s.A D Lg u e := by
  have h : (fun u => s.A D Lg u e)
      = fun u => Real.exp (SR s D Lg u e + (Qx s Lg e - Le s Lg u e)) :=
    funext fun u => A_exp s hK hτ u e
  rw [h]
  exact Real.measurable_exp.comp ((meas_SR s hK hτ e).add ((meas_Le s e).const_sub _))

theorem meas_V (p : Sites L) : Measurable fun u => s.V Lg u p := by
  unfold Step.V Sp
  refine Measurable.const_mul (Measurable.const_mul
    (Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _) _) _
  refine Measurable.pow_const (Measurable.norm ?_) 2
  simp only [curlU, curlL_apply]
  have m : ∀ l : Link L, Measurable fun u : Fin s.j → (Link L → G) => yF Lg u i l := fun l =>
    Lg.Log_meas.comp ((measurable_pi_apply l).comp (meas_uext i))
  refine (((?_ : Measurable _).add ?_).sub ?_).sub ?_ <;>
  exact (LinearIsometryEquiv.continuous _).measurable.comp (m _)

theorem meas_B (hfc : Continuous D.f) (p : Sites L) : Measurable fun u => s.B D Lg u p := by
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

theorem V_nonneg (hκ : 0 ≤ s.κ Lg) (hτ : 0 < s.τ) (u : Fin s.j → (Link L → G)) (p : Sites L) :
    0 ≤ s.V Lg u p := by
  unfold Step.V Sp
  refine mul_nonneg (div_nonneg hκ hτ.le) (mul_nonneg (by positivity)
    (sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)))
  unfold wt; split <;> norm_num

/-- the bridges have total mass one -/
theorem dens_one (hK : KernelFacts D) (hτ : 0 < s.τ) :
    Integrable (fun u => dens D s.δ s.τ u) (Measure.pi fun _ : Fin s.j => μL L G) ∧
      ∫ u, dens D s.δ s.τ u ∂(Measure.pi fun _ : Fin s.j => μL L G) = 1 := by
  have hδ : 0 < s.δ := by unfold Step.δ; positivity
  have hτn : s.τ = (s.j + 1 : ℕ) * s.δ := by unfold Step.δ; field_simp
  have h : ∫⁻ u, ENNReal.ofReal (dens D s.δ s.τ u)
      ∂(Measure.pi fun _ : Fin s.j => μL L G) = 1 := by
    have h0 := s50c hK L s.j s.δ s.τ hδ hτn (fun _ _ => 1) (fun _ => measurable_const)
    simp only [prod_const_one, one_mul] at h0
    rw [h0]
    exact prod_eq_one fun _ _ => brE_one hK hδ _
  have hi : Integrable (fun u => dens D s.δ s.τ u)
      (Measure.pi fun _ : Fin s.j => μL L G) := by
    refine ⟨(meas_dens hK hδ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (dens_nonneg hK hδ hτ)), h]
    exact ENNReal.one_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (dens_nonneg hK hδ hτ))
    (meas_dens hK hδ).aestronglyMeasurable, h, ENNReal.toReal_one]

/-- five factors against their fifth powers -/
theorem prod_five {ι : Type*} (t : Finset ι) (ht : t.card ≤ 4) (b : ℝ) (a : ι → ℝ)
    (ha : ∀ i ∈ t, 0 ≤ a i) :
    b ^ 4 * ∏ i ∈ t, a i ^ 2 ≤ b ^ 20 + 1 + ∑ i ∈ t, a i ^ 10 := by
  have hb4 : 0 ≤ b ^ 4 := by positivity
  set S : ℝ := b ^ 20 + 1 + ∑ i ∈ t, a i ^ 10 with hS
  have s0 : 0 ≤ ∑ i ∈ t, a i ^ 10 := sum_nonneg fun i hi => pow_nonneg (ha i hi) _
  have b20 : 0 ≤ b ^ 20 := by
    rw [show b ^ 20 = (b ^ 10) ^ 2 by ring]; exact sq_nonneg _
  have S1 : 1 ≤ S := by rw [hS]; linarith
  -- the largest of the factors
  set m : ℝ := S ^ ((5 : ℝ)⁻¹) with hm
  have m1 : 1 ≤ m := Real.one_le_rpow S1 (by norm_num)
  have m5 : m ^ 5 = S := by
    have := Real.rpow_inv_natCast_pow (show 0 ≤ S by linarith) (show (5 : ℕ) ≠ 0 by norm_num)
    exact_mod_cast this
  have le5 : ∀ x : ℝ, 0 ≤ x → x ^ 5 ≤ S → x ≤ m := by
    intro x hx h
    rw [← m5] at h
    exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith) h
  have h1 : b ^ 4 ≤ m := le5 _ hb4 (by
    rw [← pow_mul]; show b ^ 20 ≤ S; rw [hS]; linarith)
  have h2 : ∀ i ∈ t, a i ^ 2 ≤ m := by
    intro i hi
    refine le5 _ (sq_nonneg _) ?_
    rw [← pow_mul]
    show a i ^ 10 ≤ S
    have := single_le_sum (f := fun j => a j ^ 10) (fun j hj => pow_nonneg (ha j hj) _) hi
    rw [hS]; linarith
  have h3 : ∏ i ∈ t, a i ^ 2 ≤ m ^ 4 := by
    refine (Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) h2).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ m1 ht
  refine (mul_le_mul h1 h3 (prod_nonneg fun i _ => sq_nonneg _) (by linarith)).trans
    (le_of_eq ?_)
  rw [← m5]; ring

theorem card_linksOf (p : Sites L) : (linksOf (a := L) (b := L) p).card ≤ 4 := by
  unfold linksOf
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  rw [card_singleton]

theorem Sfun_le (CS : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (Sfun CS a : ℝ) ≤ 2 * (2 / a) ^ CS := by
  have h2 : (1 : ℝ) ≤ 2 / a := by rw [le_div_iff₀ ha]; linarith
  set x : ℝ := (CS : ℝ) * Real.logb 2 (2 / a) with hx
  have x0 : 0 ≤ x := mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) h2)
  have e : (2 : ℝ) ^ x = (2 / a) ^ CS := by
    rw [hx, mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast]
  unfold Sfun
  rw [← hx, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← e]
  have h := (Nat.ceil_lt_add_one x0).le
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) h).trans (le_of_eq ?_)
  rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]

set_option maxHeartbeats 1600000 in
-- the elaborator's time limit only; the kernel is unaffected
theorem s61 (hK : KernelFacts D) (hfc : Continuous D.f) (h5a : S5a D Lg) (h5b : S5b D Lg)
    (h5c : S5c D Lg) (h5d : S5d D Lg) (h5e : S5e D Lg) : S61 D Lg := by
  obtain ⟨C1, hC1, ha⟩ := h5a
  obtain ⟨Cb, cb, Λ0, hCb, hcb, hΛ0, hb⟩ := h5b
  obtain ⟨Cc, cc, hCc, hcc, h5c⟩ := h5c
  obtain ⟨Cd, cd, hCd, hcd, h5d⟩ := h5d
  obtain ⟨Ce, ce, hCe, hce, h5e⟩ := h5e
  have hρ := Lg.ρ_pos
  refine ⟨C1, min (min (Lg.ρ / 4) cb) (min (min cc cd) ce), hC1,
    lt_min (lt_min (by positivity) hcb) (lt_min (lt_min hcc hcd) hce), ?_⟩
  intro K p0 hp
  obtain ⟨⟨d0, hpoly⟩, hp1⟩ := id hp
  set D1 : ℕ := 2 * d0 + 2 with hD1
  refine ⟨3 * D1 + 3 * d0 + 1, fun c hc hc1 => ?_⟩
  have c_ρ : c ≤ Lg.ρ / 4 := hc1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have c_b : c ≤ cb := hc1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have c_c : c ≤ cc := hc1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have c_d : c ≤ cd := hc1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have c_e : c ≤ ce := hc1.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨a1, ha1, h1⟩ := num_exists (Lg := Lg) 0 le_rfl K p0 hp c hc c_ρ
  obtain ⟨a2, ha2, h2⟩ := hb K p0 hp c hc c_b
  obtain ⟨a3, ha3, h3⟩ := h5c K p0 hp c hc c_c
  obtain ⟨a4, ha4, h4⟩ := h5d K p0 hp c hc c_d
  obtain ⟨a5, ha5, h5⟩ := h5e K p0 hp c hc c_e
  set C' : ℝ := Cd + 2 * Cc with hC'
  have hC'0 : 0 < C' := by positivity
  set M0 : ℝ := 1 + Cb * (Ce + 4 * K + 40) + Λ0 / (40 * Cb) + (4 * C' ^ 2 + 1) with hM0
  have hlog : Tendsto (fun a : ℝ => Real.log (1 / a)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have ev : ∀ᶠ a : ℝ in 𝓝[>] 0, M0 ≤ Real.log (1 / a)
      ∧ |p0 a| ≤ Real.log (1 / a) ^ d0 ∧ 1 ≤ p0 a
      ∧ Real.log (1 / a) ^ D1 * Real.sqrt a ≤ 1 / 100
      ∧ Real.log (1 / a) ^ (3 * D1 + 3 * d0) * Real.sqrt a ≤ 1 / C'
      ∧ a < 1 / (1792 * Cb + 4) := by
    have e1 := hlog.eventually_ge_atTop M0
    have e4 := (log_pow_sqrt D1).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num))
    have e5 := (log_pow_sqrt (3 * D1 + 3 * d0)).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / C' by positivity))
    have e6 : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 / (1792 * Cb + 4) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [e1, hpoly, hp1, e4, e5, e6] with a x1 x2 x3 x4 x5 x6
    exact ⟨x1, x2, x3, x4, x5, x6⟩
  obtain ⟨a6, ha6, h6⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
  refine ⟨min (min (min a1 a2) (min a3 a4)) (min a5 a6),
    lt_min (lt_min (lt_min ha1 ha2) (lt_min ha3 ha4)) (lt_min ha5 ha6), ?_⟩
  intro a ha0 haa L _ hL s hsc hAt p hSF
  have hA1 : a < a1 := haa.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hA2 : a < a2 := haa.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hA3 : a < a3 := haa.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hA4 : a < a4 := haa.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hA5 : a < a5 := haa.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hA6 : a < a6 := haa.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨k, N⟩ := h1 a ha0 hA1 L s hsc hAt
  obtain ⟨hℓ, hpa, hpa1, hsm1, hsm2, haC⟩ := h6 ⟨ha0, hA6⟩
  set ℓ : ℝ := Real.log (1 / a) with hℓd
  set τ := s.τ with hτd
  have hτ : 0 < τ := N.hτ
  have hj1 : 1 ≤ s.j := by have := N.hj; omega
  refine ⟨?_, ?_⟩
  · have := ha L hL s (by rw [hsc]; exact hc) N.hκ1 hτ N.hτ4 hj1 p
    rwa [hsc] at this
  -- the difference
  have hδ : 0 < s.δ := by unfold Step.δ; rw [← hτd]; positivity
  set q : ℝ := p0 a with hq
  have hq1 : 1 ≤ q := hpa1
  have hqℓ : q ≤ ℓ ^ d0 := (le_abs_self _).trans hpa
  have p1 : 0 ≤ Cb * (Ce + 4 * K + 40) := mul_nonneg hCb.le (by positivity)
  have p2 : 0 ≤ Λ0 / (40 * Cb) := div_nonneg (by linarith) (by positivity)
  have p3 : 0 ≤ 4 * C' ^ 2 := by positivity
  have ℓ1 : 1 ≤ ℓ := by linarith
  have ℓ0 : 0 ≤ ℓ := by linarith
  set Λ : ℝ := Cb * (Ce * q ^ 2 + (4 * K + 40) * ℓ) with hΛ
  have hΛlow : Λ0 ≤ Λ := by
    have h1 : Λ0 ≤ 40 * Cb * ℓ := by
      have h : Λ0 / (40 * Cb) ≤ ℓ := by linarith
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 40 * Cb)).1 h
      linarith
    refine h1.trans ?_
    rw [hΛ, show 40 * Cb * ℓ = Cb * (40 * ℓ) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hCb.le
    have h2 : 0 ≤ Ce * q ^ 2 := by positivity
    have h3 : 0 ≤ (4 * (K : ℝ)) * ℓ := mul_nonneg (by positivity) ℓ0
    linarith
  have hΛ1 : 1 ≤ Λ := hΛ0.trans hΛlow
  have hΛ0' : 0 ≤ Λ := le_trans zero_le_one hΛ1
  have hΛup : Λ ≤ ℓ ^ D1 := by
    have h1 : q ^ 2 ≤ ℓ ^ (2 * d0) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by linarith) hqℓ 2
    have h2 : ℓ ≤ ℓ ^ (2 * d0 + 1) := le_self_pow₀ ℓ1 (by omega)
    have h3 : ℓ ^ (2 * d0) ≤ ℓ ^ (2 * d0 + 1) := pow_le_pow_right₀ ℓ1 (by omega)
    have h4 : Λ ≤ Cb * (Ce + 4 * K + 40) * ℓ ^ (2 * d0 + 1) := by
      rw [hΛ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCb.le
      have := mul_le_mul_of_nonneg_left (h1.trans h3) hCe.le
      have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 * K + 40 by positivity)
      linarith
    refine h4.trans ?_
    rw [hD1, show 2 * d0 + 2 = (2 * d0 + 1) + 1 by ring, pow_succ' ℓ (2 * d0 + 1)]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ℓ0 _)
  have hτa : τ ≤ a := N.hτa
  have hsτ : Real.sqrt τ ≤ Real.sqrt a := Real.sqrt_le_sqrt hτa
  have hsτ0 : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg _
  have hΛτ : Λ * Real.sqrt τ ≤ 1 / 100 :=
    (mul_le_mul hΛup hsτ hsτ0 (pow_nonneg ℓ0 _)).trans hsm1
  set ε : ℝ := C' * Λ ^ 3 * q ^ 3 * Real.sqrt τ with hε
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ q := by linarith
    positivity
  have hΛq : Λ ^ 3 * q ^ 3 ≤ ℓ ^ (3 * D1 + 3 * d0) := by
    rw [pow_add, mul_comm 3 D1, mul_comm 3 d0, pow_mul, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ hΛ0' hΛup 3) (pow_le_pow_left₀ (by linarith) hqℓ 3)
      (pow_nonneg (by linarith) _) (pow_nonneg (pow_nonneg ℓ0 _) _)
  have hε1 : ε ≤ 1 := by
    have h1 : Λ ^ 3 * q ^ 3 * Real.sqrt τ ≤ 1 / C' :=
      (mul_le_mul hΛq hsτ hsτ0 (pow_nonneg ℓ0 _)).trans hsm2
    have := mul_le_mul_of_nonneg_left h1 hC'0.le
    rw [mul_one_div_cancel hC'0.ne'] at this
    refine le_trans (le_of_eq ?_) this
    rw [hε]; ring
  -- moments
  set E : ℝ := Real.exp (Ce * q ^ 2) with hEd
  have E1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have mom := h5 a ha0 hA5 L hL s hsc hAt p hSF
  have mA := mom 10 (by norm_num) (by norm_num)
  have mB := mom 20 (by norm_num) (by norm_num)
  have bad := fun e (he : e ∈ linksOf (a := L) (b := L) p) =>
    h2 a ha0 hA2 L hL s hsc hAt p hSF e he Λ hΛlow hΛτ
  obtain ⟨iw, ew⟩ := dens_one (D := D) s hK hτ
  set μ := (Measure.pi fun _ : Fin s.j => μL L G) with hμ
  set w : (Fin s.j → (Link L → G)) → ℝ := fun u => dens D s.δ s.τ u with hw
  have w0 : ∀ u, 0 ≤ w u := dens_nonneg hK hδ hτ
  set bd : Link L → (Fin s.j → (Link L → G)) → ℝ := fun e =>
    Set.indicator {u | ¬ s.Good Lg Λ (q * Real.sqrt τ) e u} 1 with hbd
  set Pb : ℝ := 4 * (Cb * s.S * Real.exp (-Λ / Cb)) with hPb
  have hS0 : (0 : ℝ) < s.S := by
    have : 0 < s.S := by unfold Step.S; omega
    exact_mod_cast this
  have Pb0 : 0 < Pb := by positivity
  set t : ℝ := τ / Pb with ht
  have t0 : 0 < t := div_pos hτ Pb0
  -- the pointwise bound
  set X2 : (Fin s.j → (Link L → G)) → ℝ := fun u =>
    8 * (s.B D Lg u p ^ (20 : ℝ) + 1 + ∑ e ∈ linksOf (a := L) (b := L) p,
      s.A D Lg u e ^ (10 : ℝ)) + 8 with hX2
  have rB : ∀ u, s.B D Lg u p ^ (20 : ℝ) = s.B D Lg u p ^ 20 := fun u => by
    exact_mod_cast Real.rpow_natCast _ 20
  have rA : ∀ u e, s.A D Lg u e ^ (10 : ℝ) = s.A D Lg u e ^ 10 := fun u e => by
    exact_mod_cast Real.rpow_natCast _ 10
  have pt : ∀ u, (s.fp D Lg u p - s.fU Lg u p) ^ 2
      ≤ 4 * ε ^ 2 + (t / 2 * ∑ e ∈ linksOf (a := L) (b := L) p, bd e u
          + 1 / (2 * t) * X2 u) := by
    intro u
    have hB0 : 0 < s.B D Lg u p := Real.exp_pos _
    have hA0 : ∀ e, 0 < s.A D Lg u e := fun e => by
      rw [A_exp s hK hτ]; exact Real.exp_pos _
    have hV := V_nonneg (Lg := Lg) s N.hκ0 hτ u p
    have eV : Real.exp (-s.V Lg u p) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have eV0 := Real.exp_pos (-s.V Lg u p)
    set P : ℝ := ∏ e ∈ linksOf (a := L) (b := L) p, Real.sqrt (s.A D Lg u e) with hPd
    have P0' : 0 ≤ P := prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have ed : s.fp D Lg u p - s.fU Lg u p = s.B D Lg u p * P - Real.exp (-s.V Lg u p) := by
      unfold Step.fp Step.fU; rw [← hPd]; ring
    have bd0 : ∀ e, 0 ≤ bd e u := fun e => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have X0 : 0 ≤ X2 u := by
      have h1 : 0 ≤ s.B D Lg u p ^ (20 : ℝ) := Real.rpow_nonneg hB0.le _
      have h2 : 0 ≤ ∑ e ∈ linksOf (a := L) (b := L) p, s.A D Lg u e ^ (10 : ℝ) :=
        sum_nonneg fun e _ => Real.rpow_nonneg (hA0 e).le _
      rw [hX2]; positivity
    have s0 : 0 ≤ ∑ e ∈ linksOf (a := L) (b := L) p, bd e u := sum_nonneg fun e _ => bd0 e
    by_cases hg : ∀ e ∈ linksOf (a := L) (b := L) p, s.Good Lg Λ (q * Real.sqrt τ) e u
    · have dB := (h4 a ha0 hA4 L hL s hsc hAt p hSF Λ hΛ1 hΛτ u hg).2
      have dA := fun e he => (h3 a ha0 hA3 L hL s hsc hAt p hSF e he Λ hΛ1 hΛτ u (hg e he)).2
      set Dl : ℝ := Real.log (s.B D Lg u p)
        + (∑ e ∈ linksOf (a := L) (b := L) p, Real.log (s.A D Lg u e) / 2) + s.V Lg u p with hDl
      have eP : s.B D Lg u p * P = Real.exp (-s.V Lg u p) * Real.exp Dl := by
        have h1 : P = Real.exp (∑ e ∈ linksOf (a := L) (b := L) p,
            Real.log (s.A D Lg u e) / 2) := by
          rw [hPd, Real.exp_sum]
          refine prod_congr rfl fun e _ => ?_
          rw [← Real.log_sqrt (hA0 e).le, Real.exp_log (Real.sqrt_pos.2 (hA0 e))]
        rw [h1]
        conv_lhs => rw [← Real.exp_log hB0]
        rw [← Real.exp_add, ← Real.exp_add, hDl]
        congr 1; ring
      have hDb : |Dl| ≤ ε := by
        have h1 : |∑ e ∈ linksOf (a := L) (b := L) p, Real.log (s.A D Lg u e) / 2|
            ≤ 2 * Cc * Λ ^ 3 * q ^ 3 * Real.sqrt τ := by
          have each : ∀ e ∈ linksOf (a := L) (b := L) p,
              |Real.log (s.A D Lg u e) / 2| ≤ Cc * Λ ^ 3 * q ^ 2 * Real.sqrt τ / 2 := by
            intro e he
            rw [abs_div, abs_two]
            exact div_le_div_of_nonneg_right (dA e he) (by norm_num)
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
          rw [sum_const, nsmul_eq_mul]
          have hq2 : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ hq1 (by norm_num)
          have hn : ((linksOf (a := L) (b := L) p).card : ℝ) ≤ 4 := by
            exact_mod_cast card_linksOf p
          have h0 : 0 ≤ Cc * Λ ^ 3 * q ^ 2 * Real.sqrt τ / 2 := by positivity
          refine (mul_le_mul_of_nonneg_right hn h0).trans ?_
          have := mul_le_mul_of_nonneg_left hq2
            (show 0 ≤ 2 * Cc * Λ ^ 3 * Real.sqrt τ by positivity)
          linarith only [this]
        have h2 : |Real.log (s.B D Lg u p) + s.V Lg u p| ≤ Cd * Λ ^ 3 * q ^ 3 * Real.sqrt τ := dB
        have e : Dl = (Real.log (s.B D Lg u p) + s.V Lg u p)
            + ∑ e ∈ linksOf (a := L) (b := L) p, Real.log (s.A D Lg u e) / 2 := by
          rw [hDl]; ring
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
        rw [hε, hC']; ring
      have hx : |Real.exp Dl - 1| ≤ 2 * ε :=
        (Real.abs_exp_sub_one_le (hDb.trans hε1)).trans (by linarith)
      have main : (s.fp D Lg u p - s.fU Lg u p) ^ 2 ≤ 4 * ε ^ 2 := by
        have e : s.fp D Lg u p - s.fU Lg u p
            = Real.exp (-s.V Lg u p) * (Real.exp Dl - 1) := by rw [ed, eP]; ring
        have h : |s.fp D Lg u p - s.fU Lg u p| ≤ 2 * ε := by
          rw [e, abs_mul, abs_of_pos eV0]
          exact (mul_le_mul eV hx (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
        have := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs] at this
        refine this.trans (le_of_eq (by ring))
      have : 0 ≤ t / 2 * ∑ e ∈ linksOf (a := L) (b := L) p, bd e u + 1 / (2 * t) * X2 u := by
        have := t0.le
        positivity
      linarith
    · have one : 1 ≤ ∑ e ∈ linksOf (a := L) (b := L) p, bd e u := by
        push Not at hg
        obtain ⟨e, he, hne⟩ := hg
        have : bd e u = 1 := by
          rw [hbd]
          exact Set.indicator_of_mem (show u ∈ {u | ¬ _} from hne) _
        rw [← this]
        exact single_le_sum (f := fun e => bd e u) (fun e _ => bd0 e) he
      set Y : ℝ := 2 * (s.B D Lg u p * P) ^ 2 + 2 with hY
      have d1 : (s.fp D Lg u p - s.fU Lg u p) ^ 2 ≤ Y := by
        rw [ed, hY]
        have h1 : Real.exp (-s.V Lg u p) ^ 2 ≤ 1 := pow_le_one₀ eV0.le eV
        nlinarith only [h1, sq_nonneg (s.B D Lg u p * P + Real.exp (-s.V Lg u p))]
      have d2 : Y ^ 2 ≤ X2 u := by
        have eP2 : P ^ 2 = ∏ e ∈ linksOf (a := L) (b := L) p, s.A D Lg u e := by
          rw [hPd, ← prod_pow]
          exact prod_congr rfl fun e _ => Real.sq_sqrt (hA0 e).le
        have h5p := prod_five (linksOf (a := L) (b := L) p) (card_linksOf p) (s.B D Lg u p)
          (fun e => s.A D Lg u e) (fun e _ => (hA0 e).le)
        have e4 : (s.B D Lg u p * P) ^ 4
            = s.B D Lg u p ^ 4 * ∏ e ∈ linksOf (a := L) (b := L) p, s.A D Lg u e ^ 2 := by
          rw [mul_pow, show P ^ 4 = (P ^ 2) ^ 2 by ring, eP2, prod_pow]
        have : Y ^ 2 ≤ 8 * (s.B D Lg u p * P) ^ 4 + 8 := by
          rw [hY]
          nlinarith only [sq_nonneg ((s.B D Lg u p * P) ^ 2 - 1)]
        refine this.trans ?_
        rw [hX2]
        simp only [rB, rA]
        rw [e4]; linarith only [h5p]
      -- Young
      have young : Y ≤ t / 2 + 1 / (2 * t) * Y ^ 2 := by
        have h := sq_nonneg (Y - t)
        have e : t / 2 + 1 / (2 * t) * Y ^ 2 - Y = (Y - t) ^ 2 / (2 * t) := by
          field_simp; ring
        have : 0 ≤ (Y - t) ^ 2 / (2 * t) := div_nonneg h (by linarith)
        linarith
      have h1 : t / 2 ≤ t / 2 * ∑ e ∈ linksOf (a := L) (b := L) p, bd e u :=
        le_mul_of_one_le_right (by linarith) one
      have h2 : 1 / (2 * t) * Y ^ 2 ≤ 1 / (2 * t) * X2 u :=
        mul_le_mul_of_nonneg_left d2 (by positivity)
      have : 0 ≤ 4 * ε ^ 2 := by positivity
      linarith
  -- integrate
  have ib : ∀ e ∈ linksOf (a := L) (b := L) p, Integrable (fun u => bd e u * w u) μ :=
    fun e he => (bad e he).1
  have iA : ∀ e ∈ linksOf (a := L) (b := L) p,
      Integrable (fun u => s.A D Lg u e ^ (10 : ℝ) * w u) μ := fun e he => (mA.1 e he).1
  have iB : Integrable (fun u => s.B D Lg u p ^ (20 : ℝ) * w u) μ := mB.2.1
  have isb := integrable_finsetSum (linksOf (a := L) (b := L) p) ib
  have isA := integrable_finsetSum (linksOf (a := L) (b := L) p) iA
  set R : (Fin s.j → (Link L → G)) → ℝ := fun u =>
    (4 * ε ^ 2 + 1 / (2 * t) * 16) * w u
      + t / 2 * (∑ e ∈ linksOf (a := L) (b := L) p, bd e u * w u)
      + 1 / (2 * t) * 8 * (s.B D Lg u p ^ (20 : ℝ) * w u)
      + 1 / (2 * t) * 8 * (∑ e ∈ linksOf (a := L) (b := L) p, s.A D Lg u e ^ (10 : ℝ) * w u) with hR
  have i1 : Integrable (fun u => (4 * ε ^ 2 + 1 / (2 * t) * 16) * w u) μ := iw.const_mul _
  have i2 := isb.const_mul (t / 2)
  have i3 := iB.const_mul (1 / (2 * t) * 8)
  have i4 := isA.const_mul (1 / (2 * t) * 8)
  have iR : Integrable R μ := ((i1.add i2).add i3).add i4
  have le : ∀ u, (s.fp D Lg u p - s.fU Lg u p) ^ 2 * w u ≤ R u := by
    intro u
    refine (mul_le_mul_of_nonneg_right (pt u) (w0 u)).trans (le_of_eq ?_)
    rw [hR, hX2]
    simp only [← sum_mul]
    ring
  have mfp : Measurable fun u => (s.fp D Lg u p - s.fU Lg u p) ^ 2 := by
    refine Measurable.pow_const (Measurable.sub ?_ ?_) 2
    · unfold Step.fp
      refine ((meas_B s hfc p).mul (Finset.measurable_prod _ fun e _ => ?_)).sub_const _
      exact (meas_A s hK hτ e).sqrt
    · unfold Step.fU
      exact (Real.measurable_exp.comp (meas_V s p).neg).sub_const _
  have iL : Integrable (fun u => (s.fp D Lg u p - s.fU Lg u p) ^ 2 * w u) μ := by
    refine Integrable.mono' iR (mfp.mul (meas_dens hK hδ)).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (w0 u))]
    exact le u
  refine ⟨iL, (integral_mono iL iR le).trans ?_⟩
  have eR : ∫ u, R u ∂μ = (4 * ε ^ 2 + 1 / (2 * t) * 16)
      + t / 2 * (∑ e ∈ linksOf (a := L) (b := L) p, ∫ u, bd e u * w u ∂μ)
      + 1 / (2 * t) * 8 * (∫ u, s.B D Lg u p ^ (20 : ℝ) * w u ∂μ)
      + 1 / (2 * t) * 8 * (∑ e ∈ linksOf (a := L) (b := L) p,
          ∫ u, s.A D Lg u e ^ (10 : ℝ) * w u ∂μ) := by
    have j1 : Integrable (fun u => (4 * ε ^ 2 + 1 / (2 * t) * 16) * w u
        + t / 2 * (∑ e ∈ linksOf (a := L) (b := L) p, bd e u * w u)) μ := i1.add i2
    have j2 : Integrable (fun u => (4 * ε ^ 2 + 1 / (2 * t) * 16) * w u
        + t / 2 * (∑ e ∈ linksOf (a := L) (b := L) p, bd e u * w u)
        + 1 / (2 * t) * 8 * (s.B D Lg u p ^ (20 : ℝ) * w u)) μ := j1.add i3
    rw [hR, integral_add j2 i4, integral_add j1 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum _ ib,
      integral_finsetSum _ iA, show ∫ u, w u ∂μ = 1 from ew, mul_one]
  rw [eR]
  have hn : ((linksOf (a := L) (b := L) p).card : ℝ) ≤ 4 := by exact_mod_cast card_linksOf p
  have sb : ∑ e ∈ linksOf (a := L) (b := L) p, ∫ u, bd e u * w u ∂μ ≤ Pb := by
    refine (sum_le_sum (g := fun _ => Cb * s.S * Real.exp (-Λ / Cb))
      fun e he => (bad e he).2).trans ?_
    rw [sum_const, nsmul_eq_mul, hPb]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have sA : ∑ e ∈ linksOf (a := L) (b := L) p, ∫ u, s.A D Lg u e ^ (10 : ℝ) * w u ∂μ
      ≤ 4 * E := by
    refine (sum_le_sum (g := fun _ => E) fun e he => (mA.1 e he).2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (by linarith)
  have sB : ∫ u, s.B D Lg u p ^ (20 : ℝ) * w u ∂μ ≤ E := mB.2.2
  -- the tail
  have tail : 56 * E * Pb ≤ τ ^ 2 := by
    have hτlow : a / 2 ≤ τ := by
      rcases hAt.1 with h | h <;> rw [← hτd] at h <;> rw [h]
      linarith
    have haC' : a * (1792 * Cb + 4) ≤ 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1792 * Cb + 4)).1 haC
      linarith
    have haCb : 0 ≤ a * Cb := mul_nonneg ha0.le hCb.le
    have ha4 : a ≤ 1 / 4 := by linarith
    have hS : (s.S : ℝ) ≤ 2 * (2 / a) ^ (2 * K + 14) := by
      have e : s.S = Sfun (2 * K + 14) a := by
        have h1 : 1 ≤ Sfun (2 * K + 14) a := by unfold Sfun; exact Nat.one_le_two_pow
        have h2 := hAt.2.1
        unfold jOf at h2
        unfold Step.S
        omega
      rw [e]
      exact Sfun_le _ ha0 (by linarith)
    have eexp : E * Real.exp (-Λ / Cb) = a ^ (4 * K + 40) := by
      have h1 : -Λ / Cb = -(Ce * q ^ 2) + ((4 * K + 40 : ℕ) : ℝ) * Real.log a := by
        have h2 : ℓ = -Real.log a := by rw [hℓd, one_div, Real.log_inv]
        rw [hΛ, h2]; push_cast; field_simp; ring
      rw [h1, hEd, ← Real.exp_add, ← add_assoc, add_neg_cancel, zero_add, Real.exp_nat_mul,
        Real.exp_log ha0]
    have e1 : 56 * E * Pb = 224 * Cb * s.S * (E * Real.exp (-Λ / Cb)) := by rw [hPb]; ring
    rw [e1, eexp]
    have h1 : 224 * Cb * s.S * a ^ (4 * K + 40)
        ≤ 224 * Cb * (2 * (2 / a) ^ (2 * K + 14)) * a ^ (4 * K + 40) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity)) (by positivity)
    refine h1.trans ?_
    have e2 : 224 * Cb * (2 * (2 / a) ^ (2 * K + 14)) * a ^ (4 * K + 40)
        = 448 * Cb * ((2 * a) ^ (2 * K + 14)) * a ^ 12 * a ^ 0 := by
      rw [div_pow, mul_pow, show 4 * K + 40 = (2 * K + 14) + (2 * K + 14) + 12 by ring, pow_add,
        pow_add]
      field_simp
      ring
    rw [e2, pow_zero, mul_one]
    have h2 : (2 * a) ^ (2 * K + 14) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h3 : a ^ 12 ≤ a ^ 3 := pow_le_pow_of_le_one ha0.le (by linarith) (by norm_num)
    have h4 : 448 * Cb * ((2 * a) ^ (2 * K + 14)) * a ^ 12 ≤ 448 * Cb * 1 * a ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 (by positivity) (by positivity)
    have h5 : (a / 2) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by positivity) hτlow 2
    have h6 : 448 * Cb * a ≤ 1 / 4 := by nlinarith only [haC', ha0, hCb]
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg a)
    have e3 : 448 * Cb * 1 * a ^ 3 = 448 * Cb * a * a ^ 2 := by ring
    have e4 : (a / 2) ^ 2 = 1 / 4 * a ^ 2 := by ring
    linarith
  have step : 1 / (2 * t) * 16 + t / 2 * Pb + 1 / (2 * t) * 8 * E + 1 / (2 * t) * 8 * (4 * E)
      ≤ τ := by
    have e1 : t / 2 * Pb = τ / 2 := by rw [ht]; field_simp
    have e2 : 1 / (2 * t) * 16 + 1 / (2 * t) * 8 * E + 1 / (2 * t) * 8 * (4 * E)
        = (16 + 40 * E) * Pb / (2 * τ) := by
      rw [ht]; field_simp; ring
    have h1 : (16 + 40 * E) * Pb ≤ τ ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_right (by linarith) Pb0.le) tail
    have h2 : (16 + 40 * E) * Pb / (2 * τ) ≤ τ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      refine h1.trans (le_of_eq (by ring))
    linarith
  have h1 : t / 2 * (∑ e ∈ linksOf (a := L) (b := L) p, ∫ u, bd e u * w u ∂μ) ≤ t / 2 * Pb :=
    mul_le_mul_of_nonneg_left sb (by linarith)
  have h2 : 1 / (2 * t) * 8 * (∫ u, s.B D Lg u p ^ (20 : ℝ) * w u ∂μ)
      ≤ 1 / (2 * t) * 8 * E := mul_le_mul_of_nonneg_left sB (by positivity)
  have h3 : 1 / (2 * t) * 8 * (∑ e ∈ linksOf (a := L) (b := L) p,
      ∫ u, s.A D Lg u e ^ (10 : ℝ) * w u ∂μ) ≤ 1 / (2 * t) * 8 * (4 * E) :=
    mul_le_mul_of_nonneg_left sA (by positivity)
  have total : 4 * ε ^ 2 + τ ≤ (ℓ ^ (3 * D1 + 3 * d0 + 1) * Real.sqrt τ) ^ 2 := by
    rw [mul_pow (ℓ ^ (3 * D1 + 3 * d0 + 1)), Real.sq_sqrt hτ.le]
    have e : 4 * ε ^ 2 + τ = (4 * C' ^ 2 * (Λ ^ 3 * q ^ 3) ^ 2 + 1) * τ := by
      rw [hε, mul_pow, Real.sq_sqrt hτ.le]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hτ.le
    set n := 3 * D1 + 3 * d0 with hn'
    have h1 : (Λ ^ 3 * q ^ 3) ^ 2 ≤ (ℓ ^ n) ^ 2 := by
      have : 0 ≤ q := by linarith
      exact pow_le_pow_left₀ (by positivity) hΛq 2
    have h2 : 1 ≤ (ℓ ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ ℓ1)
    have h3 : 4 * C' ^ 2 * (Λ ^ 3 * q ^ 3) ^ 2 + 1 ≤ (4 * C' ^ 2 + 1) * (ℓ ^ n) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 p3
      linarith only [this, h2]
    refine h3.trans ?_
    have h4 : 4 * C' ^ 2 + 1 ≤ ℓ ^ 2 := by
      have : ℓ ≤ ℓ ^ 2 := le_self_pow₀ ℓ1 two_ne_zero
      linarith
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  linarith

end

end UVLean.Eb
