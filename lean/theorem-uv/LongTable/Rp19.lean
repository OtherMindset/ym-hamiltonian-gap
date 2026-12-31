/- Session C, job C4d: `Level0`, from the chessboard estimate (C2, C3), 4b and 4c. -/
import LongTable.Rp18

open MeasureTheory Set Filter Topology

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem level0_gen (Lg : Lat3.LieData G) {D : Gauge G} {hK : KernelFacts D} {hP : PlaqFacts D}
    (hC : PlaqConj D) (hfi : ∀ g, D.f g⁻¹ = D.f g) (hb : Num4b Lg D hK hP) (hd4 : Den4c D hK hP) :
    Level0 Lg D hK hP := by
  obtain ⟨cb, hcb, num⟩ := hb
  obtain ⟨cd, hcd, den⟩ := hd4
  refine ⟨min (min cb cd) 1, lt_min (lt_min hcb hcd) one_pos, fun c hc hc1 K p0 hp0 L₀ M₀ hL₀ hM₀ hLe hMe => ?_⟩
  have hcb' : c ≤ cb := hc1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcd' : c ≤ cd := hc1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc1' : c ≤ 1 := hc1.trans (min_le_right _ _)
  obtain ⟨Cn, hCn, num'⟩ := num c hc hcb'
  obtain ⟨Cd, hCd, den'⟩ := den c hc hcd'
  obtain ⟨an, han, num''⟩ := num' K p0 hp0 L₀ M₀ hL₀ hM₀ hLe hMe
  obtain ⟨ad, had, den''⟩ := den' K L₀ M₀ hL₀ hM₀ hLe hMe
  have Cn0 : 0 < Cn := lt_of_lt_of_le one_pos hCn
  have Cd0 : 0 < Cd := lt_of_lt_of_le one_pos hCd
  -- the constant in front of `a`
  set Q : ℝ := 8 * (L₀ : ℝ) ^ 2 * M₀ * (Cn * Cd) with hQ
  have Q0 : 0 < Q := by
    have h1 : (0 : ℝ) < L₀ := by exact_mod_cast hL₀
    have h2 : (0 : ℝ) < M₀ := by exact_mod_cast hM₀
    positivity
  have hlog : ∀ᶠ a in 𝓝[>] (0 : ℝ), Real.log (1 / a) ≤ p0 a ∧ Cn * (K + 4) ≤ Real.log (1 / a) ∧
      a < 1 ∧ a < 1 / Q := by
    have h1 : Tendsto (fun a : ℝ => Real.log (1 / a)) (𝓝[>] 0) atTop := by
      refine (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun a => ?_
      simp only [Function.comp, one_div]
    have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    have h3 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 / Q :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [hp0.1, h1.eventually_ge_atTop (Cn * (K + 4)), h2, h3] with a b1 b2 b3 b4
    exact ⟨b1, b2, b3, b4⟩
  obtain ⟨al, hal, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hlog
  refine ⟨min (min an ad) al, lt_min (lt_min han had) hal, ?_⟩
  intro l0 hl0 j ha θ tl hd _ hH
  set a := tau c l0 j with had'
  have hsq : 0 < Real.sqrt l0 := Real.sqrt_pos.2 (by linarith [hl0.1])
  have sq1 : 1 ≤ Real.sqrt l0 := by rw [Real.one_le_sqrt]; exact hl0.1
  have a0 : 0 < a := by rw [had']; unfold tau; positivity
  have haan : a < an := lt_of_lt_of_le ha ((min_le_left _ _).trans (min_le_left _ _))
  have haad : a < ad := lt_of_lt_of_le ha ((min_le_left _ _).trans (min_le_right _ _))
  have haal : a < al := lt_of_lt_of_le ha (min_le_right _ _)
  obtain ⟨lp, lK, a1, aQ⟩ := hsub ⟨a0, haal⟩
  set n := j + θ.toNat with hnd
  obtain ⟨L, Nt, N0, h0⟩ := hd
  have hLn : L = 2 ^ n * L₀ := hH.L_eq
  have hNtn : Nt = 2 ^ n * M₀ := hH.Nt_eq
  -- half sides
  obtain ⟨kl, hkl⟩ := hLe
  obtain ⟨km, hkm⟩ := hMe
  set m : Fin 3 → ℕ := ![2 ^ n * kl, 2 ^ n * kl, 2 ^ n * km] with hmd
  have kl0 : 0 < kl := by omega
  have km0 : 0 < km := by omega
  have mne : ∀ i, NeZero (m i) := by
    intro i
    constructor
    fin_cases i <;> simp [hmd] <;> omega
  have hm : ∀ i, 2 * m i = n3 L Nt i := by
    intro i
    have e1 : 2 * (2 ^ n * kl) = L := by rw [hLn, hkl]; ring
    have e2 : 2 * (2 ^ n * km) = Nt := by rw [hNtn, hkm]; ring
    fin_cases i
    · exact e1
    · exact e1
    · exact e2
  -- the measure
  set S := Sfun (2 * K + 14) a with hSd
  have S1 : 1 ≤ S := Nat.one_le_two_pow
  have hNt0 : 0 < Nt := Nat.pos_of_ne_zero (NeZero.ne Nt)
  have hpos : 0 < (M₀ * c / Real.sqrt l0) / (((Nt * S : ℕ)) : ℝ) := by
    have h2 : (0 : ℝ) < M₀ := by exact_mod_cast hM₀
    have h3 : (0 : ℝ) < ((Nt * S : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hNt0 S1
    positivity
  set σ : ℝ := (M₀ * c / Real.sqrt l0) / (((Nt * S : ℕ)) : ℝ) with hσd
  have hσe : σ = tau c l0 n / (S : ℝ) := by
    have h2 : (M₀ : ℝ) ≠ 0 := by exact_mod_cast hM₀.ne'
    have h3 : (S : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 S1)
    rw [hσd, hNtn]; unfold tau; push_cast; field_simp
  unfold nuZero
  simp only [← hSd]
  rw [dif_pos hpos]
  simp only [← hnd]
  set q := p0 a with hqd
  set ν := Chain.nu0 (L := L) (G := G) D hK hP (lam l0 n) hpos (S - 1) Nt with hν
  set bad : Set (Lat3.Conf (n3 L Nt) G) := (Lat3.Dgood Lg (n3 L Nt) q (g0 θ a))ᶜ with hbad
  -- the bound under the probability measure
  have key : (P0 (L := L) (Nt := Nt) (G := G) D hK hP (lam l0 n) hpos (S - 1)).real bad ≤ a ^ K := by
    set P := P0 (L := L) (Nt := Nt) (G := G) D hK hP (lam l0 n) hpos (S - 1) with hPd
    set N := Fintype.card (Cell m) with hNd
    set E : Set (Lat3.Conf (n3 L Nt) G) := ⋂ b : Cell m, Ev m hm (goodSet Lg (q * g0 θ a)) b with hE
    have bb : P.real bad ≤ (N : ℝ) * P.real E ^ (1 / (N : ℝ)) :=
      bad_bound m hm Lg D hK hP hC hfi (lam l0 n) hpos (S - 1) q (g0 θ a)
    have Nv : N = L * L * Nt := by
      rw [hNd, Fintype.card_pi, Fin.prod_univ_three]
      simp only [ZMod.card, hm]
      rfl
    have N0' : 0 < N := by
      rw [Nv]
      exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (Nat.pos_of_ne_zero (NeZero.ne L))) hNt0
    have NR : (0 : ℝ) < N := by exact_mod_cast N0'
    have numb := num'' l0 hl0 j haan θ L Nt hLn hNtn m hm σ hpos hσe
    have denb := den'' l0 hl0 j haad θ L Nt hLn hNtn m hm σ hpos hσe
    rw [← hSd, ← hnd, ← had', ← hqd, ← hE, ← hNd] at numb
    rw [← hSd, ← hnd, ← hNd] at denb
    set Z : ℝ := ∫ U, w0 (L := L) D hK hP (lam l0 n) hpos (S - 1) U ∂(Lat3.eta (n3 L Nt) G) with hZ
    have Z0 : 0 < Z := lt_of_lt_of_le (inv_pos.2 (pow_pos Cd0 _)) denb
    have iw : Integrable (fun U => w0 (L := L) D hK hP (lam l0 n) hpos (S - 1) U) (Lat3.eta (n3 L Nt) G) :=
      (cont_w0 D hK hP _ hpos _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have nuA : ∀ A : Set (Lat3.Conf (n3 L Nt) G), MeasurableSet A →
        ν A = ENNReal.ofReal (∫ U in A, w0 (L := L) D hK hP (lam l0 n) hpos (S - 1) U
          ∂(Lat3.eta (n3 L Nt) G)) := by
      intro A mA
      rw [hν]
      unfold Chain.nu0
      rw [withDensity_apply _ mA, ofReal_integral_eq_lintegral_ofReal iw.integrableOn
        (Filter.Eventually.of_forall fun U => w0_nonneg D hK hP _ hpos _ U)]
    have mE : MeasurableSet E := MeasurableSet.iInter fun b => meas_Ev m hm _ (goodSet_meas Lg _) b
    have PE : P.real E = (∫ U in E, w0 (L := L) D hK hP (lam l0 n) hpos (S - 1) U
        ∂(Lat3.eta (n3 L Nt) G)) / Z := by
      rw [hPd]
      unfold P0
      rw [← hν, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        nuA E mE, nuA _ MeasurableSet.univ, Measure.restrict_univ, ← hZ, ENNReal.toReal_ofReal Z0.le,
        ENNReal.toReal_ofReal (integral_nonneg fun U => w0_nonneg D hK hP _ hpos _ U), inv_mul_eq_div]
    set y : ℝ := Real.exp (-q ^ 2 / Cn) with hy
    have PEle : P.real E ≤ (Cn * Cd * y) ^ N := by
      rw [PE, div_le_iff₀ Z0]
      have ey : Real.exp (-q ^ 2 * (N : ℝ) / Cn) = y ^ N := by
        rw [hy, ← Real.exp_nat_mul]; congr 1; ring
      rw [ey] at numb
      refine numb.trans ?_
      have h1 : 1 ≤ Cd ^ N * Z := by
        have := mul_le_mul_of_nonneg_left denb (pow_nonneg Cd0.le N)
        rwa [mul_inv_cancel₀ (pow_ne_zero _ Cd0.ne')] at this
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Cn ^ N * y ^ N from
        mul_nonneg (pow_nonneg Cn0.le _) (pow_nonneg (Real.exp_pos _).le _))
      rw [mul_one] at h2
      refine h2.trans (le_of_eq ?_)
      rw [mul_pow, mul_pow]; ring
    have base0 : 0 ≤ Cn * Cd * y := mul_nonneg (mul_nonneg Cn0.le Cd0.le) (Real.exp_pos _).le
    have root : P.real E ^ (1 / (N : ℝ)) ≤ Cn * Cd * y := by
      refine (Real.rpow_le_rpow measureReal_nonneg PEle (by positivity)).trans (le_of_eq ?_)
      rw [one_div]
      exact Real.pow_rpow_inv_natCast base0 N0'.ne'
    refine bb.trans ((mul_le_mul_of_nonneg_left root (Nat.cast_nonneg _)).trans ?_)
    -- the number of cubes is at most a constant times `a⁻³`
    have pw : (2 : ℝ) ^ n ≤ 2 / a := by
      have e : (2 : ℝ) ^ j = c / Real.sqrt l0 / a := by
        rw [had']; unfold tau; field_simp
      have h1 : (2 : ℝ) ^ j ≤ 1 / a := by
        rw [e]
        exact div_le_div_of_nonneg_right ((div_le_self hc.le sq1).trans hc1') a0.le
      have h2 : (2 : ℝ) ^ n ≤ 2 * 2 ^ j := by
        rw [hnd, mul_comm, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by have := Bool.toNat_le θ; omega)
      have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
      rwa [mul_one_div] at h3
    have Nle : (N : ℝ) ≤ 8 * (L₀ : ℝ) ^ 2 * M₀ / a ^ 3 := by
      have h1 : (N : ℝ) ≤ ((2 : ℝ) ^ n) ^ 3 * ((L₀ : ℝ) ^ 2 * M₀) := by
        have : N = (2 ^ n) ^ 3 * (L₀ ^ 2 * M₀) := by
          rw [Nv, hLn, hNtn]; ring
        exact_mod_cast this.le
      refine h1.trans ?_
      have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) pw 3)
        (show 0 ≤ (L₀ : ℝ) ^ 2 * M₀ by positivity)
      refine h2.trans (le_of_eq ?_)
      field_simp; ring
    have ya : y ≤ a ^ (K + 4) := by
      have la0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ a0]; linarith)
      have q2 : Cn * (K + 4) * Real.log (1 / a) ≤ q ^ 2 := by
        rw [sq]
        exact mul_le_mul (lK.trans lp) lp la0 (la0.trans lp)
      have e : a ^ (K + 4) = Real.exp (-((K + 4 : ℝ) * Real.log (1 / a))) := by
        rw [one_div, Real.log_inv, mul_neg, neg_neg,
          show (K + 4 : ℝ) = ((K + 4 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log a0]
      rw [hy, e]
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ Cn0]
      linarith [show (K + 4 : ℝ) * Real.log (1 / a) * Cn = Cn * (K + 4) * Real.log (1 / a) by ring]
    have h1 : (N : ℝ) * (Cn * Cd * y)
        ≤ (8 * (L₀ : ℝ) ^ 2 * M₀ / a ^ 3) * (Cn * Cd * a ^ (K + 4)) :=
      mul_le_mul Nle (mul_le_mul_of_nonneg_left ya (mul_nonneg Cn0.le Cd0.le)) base0 (by positivity)
    refine h1.trans ?_
    have e : (8 * (L₀ : ℝ) ^ 2 * M₀ / a ^ 3) * (Cn * Cd * a ^ (K + 4)) = (Q * a) * a ^ K := by
      rw [hQ, pow_add]; field_simp
    rw [e]
    have Qa : Q * a ≤ 1 := by
      have := (lt_div_iff₀ Q0).1 aQ
      linarith
    exact mul_le_of_le_one_left (pow_nonneg a0.le _) Qa
  -- back to `ν₀`
  obtain ⟨m0, mt⟩ := nu0_mass (L := L) (Nt := Nt) (G := G) D hK hP hC (lam l0 n) hpos (S - 1)
  rw [← hν] at m0 mt
  haveI := P0_prob (L := L) (Nt := Nt) (G := G) D hK hP hC (lam l0 n) hpos (S - 1)
  have eP : P0 (L := L) (Nt := Nt) (G := G) D hK hP (lam l0 n) hpos (S - 1) = (ν Set.univ)⁻¹ • ν := rfl
  have h1 : (ν Set.univ)⁻¹ * ν bad ≤ ENNReal.ofReal (a ^ K) := by
    have h2 : (P0 (L := L) (Nt := Nt) (G := G) D hK hP (lam l0 n) hpos (S - 1)) bad
        ≤ ENNReal.ofReal (a ^ K) := by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal key
    rwa [eP, Measure.smul_apply, smul_eq_mul] at h2
  have h3 := mul_le_mul_right h1 (ν Set.univ)
  rw [← mul_assoc, ENNReal.mul_inv_cancel m0 mt, one_mul] at h3
  rwa [mul_comm (ENNReal.ofReal (a ^ K))]

/-- **4d for U(1): `Level0`.** -/
theorem level0_U1 : Level0 Lat3.lieU1 U1 U1k.kernelFacts_U1 U1_plaq :=
  level0_gen Lat3.lieU1 U1_plaqConj U1_f_inv num4b_U1 den4c_U1

/-- **4d for SU(2): `Level0`.** -/
theorem level0_SU2 : Level0 Lat3.lieSU2 SU2 kernel_SU2 SU2_plaq :=
  level0_gen Lat3.lieSU2 SU2_plaqConj SU2_f_inv num4b_SU2 den4c_SU2

end UVLean.Rp
