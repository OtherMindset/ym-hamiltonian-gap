/- Session C, job C4c: the lower bound for the mass `ν₀(all)`. -/
import LongTable.Rp16

open MeasureTheory Set Filter Topology

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-! ### The volume of a ball of radius `√τ` -/

theorem ball_vol {D : Gauge G} {d : G → ℝ} {D0 : ℕ} (hK : KernelFacts D) (hF : HeatFacts D d D0) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 4 →
      v * τ ^ ((D0 : ℝ) / 2) ≤ (haarP G).real {g | d g ≤ Real.sqrt τ} := by
  obtain ⟨Ce, hCe, he⟩ := hF.two_sided
  obtain ⟨Cf0, hCf0, hf⟩ := hF.diag
  set Cf : ℝ := max 1 Cf0 with hCfd
  have Cf1 : 1 ≤ Cf := le_max_left _ _
  set A : ℝ := max 1 (Ce * Cf * (32 * Ce) ^ ((D0 : ℝ) / 2)) with hAd
  have A1 : 1 ≤ A := le_max_left _ _
  set K : ℝ := max 1 (Ce * Cf * A) with hKd
  have K1 : 1 ≤ K := le_max_left _ _
  set M : ℝ := max 1 (Real.log (2 * K)) with hMd
  have M1 : 1 ≤ M := le_max_left _ _
  set s : ℝ := min (min 1 (1 / (16 * Ce))) (1 / (16 * M)) with hsd
  have s0 : 0 < s := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have s1 : s ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have sC : s ≤ 1 / (16 * Ce) := (min_le_left _ _).trans (min_le_right _ _)
  have sM : s ≤ 1 / (16 * M) := min_le_right _ _
  set w : ℝ := s ^ ((D0 : ℝ) / 2) / (2 * Cf) with hwd
  have w0 : 0 < w := div_pos (Real.rpow_pos_of_pos s0 _) (by positivity)
  refine ⟨min w 1, lt_min w0 one_pos, min_le_right _ _, fun τ τ0 τ4 => ?_⟩
  set t : ℝ := s * τ with htd
  have t0 : 0 < t := mul_pos s0 τ0
  have tτ : t ≤ τ := by
    have := mul_le_mul_of_nonneg_right s1 τ0.le
    linarith
  have t4 : t ≤ 1 / 4 := tτ.trans τ4
  have t24 : t / 2 ≤ 1 / 4 := by linarith
  have c32 : 32 * Ce * (t / 2) ≤ 1 / 4 := by
    have h1 : s * (16 * Ce) ≤ 1 := (le_div_iff₀ (by positivity)).1 sC
    have h2 := mul_le_mul h1 τ4 τ0.le zero_le_one
    have e : 32 * Ce * (t / 2) = s * (16 * Ce) * τ := by rw [htd]; ring
    linarith
  set B : Set G := {g | d g ≤ Real.sqrt τ} with hBd
  have mB : MeasurableSet B := (isClosed_le hF.d_cont continuous_const).measurableSet
  set P : ℝ := D.p t 1 with hPd
  have P0 : 0 < P := hK.pos t t0 1
  have Ple : P ≤ Cf / t ^ ((D0 : ℝ) / 2) := by
    have h := (hf t t0 t4).2
    have e : t ^ (-(D0 : ℝ) / 2) = (t ^ ((D0 : ℝ) / 2))⁻¹ := by rw [neg_div, Real.rpow_neg t0.le]
    rw [e] at h
    rw [div_eq_mul_inv]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (inv_nonneg.2 (Real.rpow_pos_of_pos t0 _).le))
  have Ile : ∫ g, Real.exp (-(d g ^ 2 / (32 * (t / 2)))) ∂(haarP G) ≤ A * (t / 2) ^ ((D0 : ℝ) / 2) :=
    (heat_sizes hK hF.d_cont hCe hCf0 (half_pos t0) t24 c32 he hf).1
  have cd := hF.d_cont
  have cp := cont_p hK t0
  have i1 : Integrable (D.p t) (haarP G) := integral_contG _ cp
  have split := integral_add_compl mB i1
  rw [hK.mass t t0] at split
  have inB : ∫ g in B, D.p t g ∂(haarP G) ≤ P * (haarP G).real B := by
    have := setIntegral_mono_on i1.integrableOn (integrable_const P).integrableOn mB
      (fun g _ => hF.le_one t t0 g)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at this
    exact this
  have outB : ∫ g in Bᶜ, D.p t g ∂(haarP G) ≤ 1 / 2 := by
    set φ : G → ℝ := fun g => Real.exp (-(d g ^ 2 / (32 * (t / 2)))) with hφ
    have cφ : Continuous φ := by simp only [hφ]; fun_prop
    have iφ : Integrable φ (haarP G) := integral_contG _ cφ
    set a : ℝ := Ce * P * Real.exp (-(1 / (16 * s))) with had
    have a0 : 0 ≤ a := by positivity
    have pt : ∀ g ∈ Bᶜ, D.p t g ≤ a * φ g := by
      intro g hg
      have hg' : Real.sqrt τ < d g := not_le.1 hg
      have dg : τ ≤ d g ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg'.le 2
        rwa [Real.sq_sqrt τ0.le] at this
      have h := (he t t0 t4 g).2
      refine h.trans (le_of_eq_of_le rfl ?_)
      simp only [had, hφ]
      rw [mul_assoc (Ce * P), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have e1 : d g ^ 2 / (8 * t) = d g ^ 2 / (32 * (t / 2)) + d g ^ 2 / (16 * t) := by
        field_simp; ring
      have e2 : 1 / (16 * s) ≤ d g ^ 2 / (16 * t) := by
        have e3 : 1 / (16 * s) = τ / (16 * t) := by rw [htd]; field_simp
        rw [e3]
        exact div_le_div_of_nonneg_right dg (by positivity)
      linarith
    have h1 := setIntegral_mono_on i1.integrableOn (iφ.const_mul a).integrableOn mB.compl pt
    have h2 := setIntegral_le_integral (s := Bᶜ) (iφ.const_mul a)
      (Filter.Eventually.of_forall fun g => mul_nonneg a0 (Real.exp_pos _).le)
    refine h1.trans (h2.trans ((le_of_eq (integral_const_mul a φ)).trans
      ((mul_le_mul_of_nonneg_left Ile a0).trans ?_)))
    have e1 : (t / 2) ^ ((D0 : ℝ) / 2) ≤ t ^ ((D0 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have tp : 0 < t ^ ((D0 : ℝ) / 2) := Real.rpow_pos_of_pos t0 _
    have Pt : P * t ^ ((D0 : ℝ) / 2) ≤ Cf := (le_div_iff₀ tp).1 Ple
    have h3 : a * (A * (t / 2) ^ ((D0 : ℝ) / 2)) ≤ K * Real.exp (-(1 / (16 * s))) := by
      have h4 : a * (A * (t / 2) ^ ((D0 : ℝ) / 2)) ≤ a * (A * t ^ ((D0 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 (by positivity)) a0
      refine h4.trans ?_
      have e2 : a * (A * t ^ ((D0 : ℝ) / 2))
          = (Ce * A * Real.exp (-(1 / (16 * s)))) * (P * t ^ ((D0 : ℝ) / 2)) := by rw [had]; ring
      rw [e2]
      refine (mul_le_mul_of_nonneg_left Pt (by positivity)).trans ?_
      have e3 : Ce * A * Real.exp (-(1 / (16 * s))) * Cf = (Ce * Cf * A) * Real.exp (-(1 / (16 * s))) := by
        ring
      rw [e3]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    refine h3.trans ?_
    have h5 : Real.log (2 * K) ≤ 1 / (16 * s) := by
      refine (le_max_right 1 _).trans ?_
      rw [← hMd, le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (show (0 : ℝ) < 16 * M by positivity)).1 sM
      linarith [show M * (16 * s) = s * (16 * M) by ring]
    have h6 : Real.exp (-(1 / (16 * s))) ≤ (2 * K)⁻¹ := by
      have := Real.exp_le_exp.2 (neg_le_neg h5)
      rwa [Real.exp_neg (Real.log _), Real.exp_log (by positivity)] at this
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
    have : K ≠ 0 := by positivity
    field_simp
  have half : 1 / 2 ≤ P * (haarP G).real B := by linarith
  have tp : 0 < t ^ ((D0 : ℝ) / 2) := Real.rpow_pos_of_pos t0 _
  have m0 : 0 ≤ (haarP G).real B := measureReal_nonneg
  have h1 : 1 / 2 ≤ Cf / t ^ ((D0 : ℝ) / 2) * (haarP G).real B :=
    half.trans (mul_le_mul_of_nonneg_right Ple m0)
  rw [div_mul_eq_mul_div, le_div_iff₀ tp] at h1
  have h2 : w * τ ^ ((D0 : ℝ) / 2) ≤ (haarP G).real B := by
    have e : t ^ ((D0 : ℝ) / 2) = s ^ ((D0 : ℝ) / 2) * τ ^ ((D0 : ℝ) / 2) := by
      rw [htd, Real.mul_rpow s0.le τ0.le]
    rw [e] at h1
    rw [hwd, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [show (haarP G).real B * (2 * Cf) = 2 * (Cf * (haarP G).real B) by ring]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_pos_of_pos τ0 _).le).trans h2

/-! ### A lower bound for one step near the identity -/

theorem kstep_lower {D : Gauge G} {d : G → ℝ} {D0 : ℕ} (hF : HeatFacts D d D0)
    (gauss : ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g,
      D.p t g * Real.exp (d g ^ 2 / (8 * t)) ≤ C * D.p (4 * t) g)
    (hK : KernelFacts D) (hP : PlaqFacts D) (hf : ∀ g, D.f g ≤ d g ^ 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 4 →
      ∀ j : ℕ, ∀ (L : ℕ) [NeZero L], ∀ (ht : 0 < τ / ((j : ℝ) + 1)) (U V : UVLean.Link L → G),
      (∀ e, d (U e) ≤ Real.sqrt τ) → (∀ e, d (V e) ≤ 3 * Real.sqrt τ) →
      ((C * τ ^ ((D0 : ℝ) / 2))⁻¹) ^ (2 * L ^ 2)
        ≤ (kStepSym (L := L) D hK hP (c ^ 2 / τ ^ 2) ht j).ev (U, V) := by
  obtain ⟨A, hA, B, hB, br⟩ := bridge_moment hF gauss hK
  obtain ⟨Ce, hCe, he⟩ := hF.two_sided
  obtain ⟨Cf0, hCf0, hdiag⟩ := hF.diag
  set M2 : ℝ := 12 * A * Real.exp (B * (1 / 12) * 16) with hM2
  have M20 : 0 ≤ M2 := by positivity
  set E : ℝ := 32 + 32 * M2 with hEd
  have E0 : 0 ≤ E := by positivity
  set K0 : ℝ := Ce * Cf0 * Real.exp (16 * Ce) * Real.exp E with hK0
  have K00 : 0 < K0 := by positivity
  refine ⟨max 1 K0, le_max_left _ _, ?_⟩
  intro c hc hc1 τ τ0 τ4 j L _ ht U V hU hV
  set σ : ℝ := τ / ((j : ℝ) + 1) with hσdef
  have hτσ : ((j : ℝ) + 1) * σ = τ := by rw [hσdef]; field_simp
  have hτ' : ((j : ℝ) + 1) * σ ≤ 1 / 4 := by rw [hτσ]; exact τ4
  set lm : ℝ := c ^ 2 / τ ^ 2 with hlm
  have lm0 : 0 ≤ lm := by positivity
  set r : ℝ := Real.sqrt τ with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r ^ 2 = τ := Real.sq_sqrt τ0.le
  have cd := hF.d_cont
  set ν : Measure (Fin j → G) := Measure.pi fun _ : Fin j => haarP G with hν
  set Z : UVLean.Link L → ℝ := fun e => D.p τ ((U e)⁻¹ * V e) with hZ
  have Z0 : ∀ e, 0 < Z e := fun e => hK.pos τ τ0 _
  have cch : ∀ e : UVLean.Link L, Continuous (fun w : Fin j → G => chain D σ (U e) (V e) w) := fun e =>
    cont_chain hK ht (fun _ => U e) (fun _ => V e) (fun w => w) continuous_const continuous_const
      continuous_id
  have mass : ∀ e, ∫ w, chain D σ (U e) (V e) w ∂ν = Z e := by
    intro e
    rw [hν, chain_mass hK ht, hτσ]
  set base : Measure (UVLean.Link L → Fin j → G) := Measure.pi fun _ => ν with hbase
  set chs : (UVLean.Link L → Fin j → G) → ℝ := fun x => ∏ e, chain D σ (U e) (V e) (x e) with hchs
  have cchs : Continuous chs :=
    continuous_finsetProd _ fun e _ => (cch e).comp (continuous_apply e)
  have chs0 : ∀ x, 0 ≤ chs x := fun x => Finset.prod_nonneg fun e _ => (chain_pos hK ht _ _ _).le
  set Zt : ℝ := ∏ e, Z e with hZt
  have Zt0 : 0 < Zt := Finset.prod_pos fun e _ => Z0 e
  have masst : ∫ x, chs x ∂base = Zt := by
    simp only [hchs, hbase]
    rw [integral_fintype_prod_eq_prod (fun e w => chain D σ (U e) (V e) w)]
    exact Finset.prod_congr rfl fun e _ => mass e
  -- the path
  set X : Fin (j + 2) → (UVLean.Link L → Fin j → G) → UVLean.Link L → G :=
    fun a x e => bpath (U e) (V e) (x e) a with hX
  have cX : ∀ a e, Continuous (fun x => X a x e) := fun a e =>
    cont_bpath (fun _ => U e) (fun _ => V e) (fun x : UVLean.Link L → Fin j → G => x e)
      continuous_const continuous_const (continuous_apply e) a
  set sq : Fin (j + 2) → UVLean.Link L → (UVLean.Link L → Fin j → G) → ℝ :=
    fun a e x => d ((U e)⁻¹ * X a x e) ^ 2 with hsqd
  have csq : ∀ a e, Continuous (sq a e) := fun a e =>
    (cd.comp (continuous_const.mul (cX a e))).pow 2
  -- second moment of one link along the bridge
  have mom : ∀ (a : Fin (j + 2)) (e0 : UVLean.Link L), ∫ x, chs x * sq a e0 x ∂base ≤ M2 * τ * Zt := by
    intro a e0
    classical
    set g0 : (Fin j → G) → ℝ := fun w => d ((U e0)⁻¹ * bpath (U e0) (V e0) w a) ^ 2 with hg0
    have cb : Continuous (fun w : Fin j → G => bpath (U e0) (V e0) w a) :=
      cont_bpath (fun _ => U e0) (fun _ => V e0) (fun w => w) continuous_const continuous_const
        continuous_id a
    have cg0 : Continuous g0 := (cd.comp (continuous_const.mul cb)).pow 2
    set h : UVLean.Link L → (Fin j → G) → ℝ := fun e w =>
      chain D σ (U e) (V e) w * (if e = e0 then g0 w else 1) with hh
    have e1 : ∀ x, chs x * sq a e0 x = ∏ e, h e (x e) := by
      intro x
      simp only [hchs, hh]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ e0 (fun e => g0 (x e)),
        if_pos (Finset.mem_univ _)]
    have e2 : ∫ x, chs x * sq a e0 x ∂base = ∏ e, ∫ w, h e w ∂ν := by
      simp only [e1, hbase]
      exact integral_fintype_prod_eq_prod h
    have one : ∫ w, h e0 w ∂ν ≤ M2 * τ * Z e0 := by
      set q : ℝ := 1 / 12 with hq
      set ex : (Fin j → G) → ℝ := fun w => Real.exp (q / (((j : ℝ) + 1) * σ) *
          (d ((U e0)⁻¹ * bpath (U e0) (V e0) w a) ^ 2 + d ((V e0)⁻¹ * bpath (U e0) (V e0) w a) ^ 2))
        with hex
      have cex : Continuous ex := by
        simp only [hex]
        exact (continuous_const.mul (((cd.comp (continuous_const.mul cb)).pow 2).add
          ((cd.comp (continuous_const.mul cb)).pow 2))).rexp
      have b := br σ ht j hτ' (U e0) (V e0) q (by norm_num [hq]) (by norm_num [hq]) a
      rw [hτσ, ← hν] at b
      have pt : ∀ w, h e0 w ≤ 12 * τ * (chain D σ (U e0) (V e0) w * ex w) := by
        intro w
        have ch0 := (chain_pos hK ht (U e0) (V e0) w).le
        have key : g0 w ≤ 12 * τ * ex w := by
          have h1 : q / τ * g0 w ≤ ex w := by
            refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans
              (Real.add_one_le_exp (q / (((j : ℝ) + 1) * σ) *
                (d ((U e0)⁻¹ * bpath (U e0) (V e0) w a) ^ 2 +
                  d ((V e0)⁻¹ * bpath (U e0) (V e0) w a) ^ 2))))
            rw [hτσ]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
              (div_nonneg (by norm_num [hq]) τ0.le)
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * τ by positivity)
          have e3 : 12 * τ * (q / τ * g0 w) = g0 w := by rw [hq]; field_simp
          linarith
        simp only [hh, if_true]
        have := mul_le_mul_of_nonneg_left key ch0
        linarith [show chain D σ (U e0) (V e0) w * (12 * τ * ex w)
          = 12 * τ * (chain D σ (U e0) (V e0) w * ex w) by ring]
      have ih : Integrable (h e0) ν := by
        have : Continuous (h e0) := by
          simp only [hh, if_true]; exact (cch e0).mul cg0
        exact integral_contG ν this
      have h3 := integral_mono ih ((integral_contG ν ((cch e0).mul cex)).const_mul (12 * τ)) pt
      rw [integral_const_mul] at h3
      refine h3.trans ?_
      have dUV : d ((U e0)⁻¹ * V e0) ^ 2 ≤ 16 * τ := by
        have h1 : d ((U e0)⁻¹ * V e0) ≤ 4 * r := by
          have h2 := hF.d_mul (U e0)⁻¹ (V e0)
          rw [hF.d_inv] at h2
          linarith [hU e0, hV e0]
        have := pow_le_pow_left₀ (hF.d_nonneg _) h1 2
        rwa [mul_pow, r2, show (4 : ℝ) ^ 2 = 16 by norm_num] at this
      have h4 : B * q * d ((U e0)⁻¹ * V e0) ^ 2 / τ ≤ B * (1 / 12) * 16 := by
        rw [div_le_iff₀ τ0, hq]
        have := mul_le_mul_of_nonneg_left dUV (show 0 ≤ B * (1 / 12) by positivity)
        linarith [show B * (1 / 12) * (16 * τ) = B * (1 / 12) * 16 * τ by ring]
      have h5 : ∫ w, chain D σ (U e0) (V e0) w * ex w ∂ν ≤ A * Real.exp (B * (1 / 12) * 16) * Z e0 := by
        simp only [hex, hτσ]
        refine b.trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) (le_trans zero_le_one hA)) (Z0 e0).le
      refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
      rw [hM2]; ring
    have others : ∀ e, e ≠ e0 → ∫ w, h e w ∂ν = Z e := by
      intro e hne
      simp only [hh, if_neg hne, mul_one]
      exact mass e
    have h0 : 0 ≤ ∫ w, h e0 w ∂ν := by
      refine integral_nonneg fun w => ?_
      simp only [hh, if_true]
      exact mul_nonneg (chain_pos hK ht _ _ _).le (sq_nonneg _)
    rw [e2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e0),
      Finset.prod_congr rfl fun e he => others e (Finset.ne_of_mem_erase he)]
    have e3 : Zt = Z e0 * ∏ e ∈ Finset.univ.erase e0, Z e :=
      (Finset.mul_prod_erase Finset.univ Z (Finset.mem_univ e0)).symm
    rw [e3, ← mul_assoc (M2 * τ)]
    exact mul_le_mul_of_nonneg_right one (Finset.prod_nonneg fun e _ => (Z0 e).le)
  -- the plaquette cost along the bridge
  set v : Sites L → (UVLean.Link L → G) → ℝ := fun p W => D.f (plaq W p) with hv
  have cv : ∀ p a, Continuous (fun x => v p (X a x)) := by
    intro p a
    have cf := hP.cont
    have h1 := cX a (p, 0)
    have h2 := cX a (shift 0 p, 1)
    have h3 := cX a (shift 1 p, 0)
    have h4 := cX a (p, 1)
    exact cf.comp (((h1.mul h2).mul h3.inv).mul h4.inv)
  set R : Fin (j + 2) → Sites L → (UVLean.Link L → Fin j → G) → ℝ :=
    fun a p x => 32 * τ + 8 * ∑ i : Fin 4, sq a (plink p i) x with hR
  have vR : ∀ a p x, v p (X a x) ≤ R a p x := by
    intro a p x
    set W := X a x with hW
    set δ : Fin 4 → ℝ := fun i => d ((U (plink p i))⁻¹ * W (plink p i)) with hδ
    have δ0 : ∀ i, 0 ≤ δ i := fun i => hF.d_nonneg _
    have link : ∀ i, d (W (plink p i)) ≤ r + δ i := by
      intro i
      have h := hF.d_mul (U (plink p i)) ((U (plink p i))⁻¹ * W (plink p i))
      rw [mul_inv_cancel_left] at h
      exact h.trans (by linarith [hU (plink p i)])
    have tri : d (plaq W p) ≤ ∑ i : Fin 4, d (W (plink p i)) := by
      have e : plaq W p = W (plink p 0) * W (plink p 1) * (W (plink p 2))⁻¹ * (W (plink p 3))⁻¹ := rfl
      rw [e, Fin.sum_univ_four]
      have h1 := hF.d_mul (W (plink p 0) * W (plink p 1) * (W (plink p 2))⁻¹) (W (plink p 3))⁻¹
      have h2 := hF.d_mul (W (plink p 0) * W (plink p 1)) (W (plink p 2))⁻¹
      have h3 := hF.d_mul (W (plink p 0)) (W (plink p 1))
      rw [hF.d_inv] at h1 h2
      linarith
    have tri' : d (plaq W p) ≤ ∑ i : Fin 4, (r + δ i) := tri.trans (Finset.sum_le_sum fun i _ => link i)
    have h1 : d (plaq W p) ^ 2 ≤ 4 * ∑ i : Fin 4, (r + δ i) ^ 2 := by
      refine (pow_le_pow_left₀ (hF.d_nonneg _) tri' 2).trans ?_
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4))) (f := fun i => r + δ i)
      simpa using this
    have h2 : ∑ i : Fin 4, (r + δ i) ^ 2 ≤ ∑ i : Fin 4, (2 * τ + 2 * δ i ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := sq_nonneg (r - δ i)
      have e : (r + δ i) ^ 2 = 2 * r ^ 2 + 2 * δ i ^ 2 - (r - δ i) ^ 2 := by ring
      rw [e, r2]; linarith
    have h3 : ∑ i : Fin 4, (2 * τ + 2 * δ i ^ 2) = 8 * τ + 2 * ∑ i : Fin 4, δ i ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    refine (hf _).trans (h1.trans ?_)
    change 4 * ∑ i : Fin 4, (r + δ i) ^ 2 ≤ 32 * τ + 8 * ∑ i : Fin 4, δ i ^ 2
    have h5 : 4 * ∑ i : Fin 4, (r + δ i) ^ 2 ≤ 4 * (8 * τ + 2 * ∑ i : Fin 4, δ i ^ 2) :=
      mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by norm_num)
    linarith
  have cR : ∀ a p, Continuous (R a p) := by
    intro a p
    exact continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun i _ => csq a (plink p i)))
  have ichs : ∀ g : (UVLean.Link L → Fin j → G) → ℝ, Continuous g →
      Integrable (fun x => chs x * g x) base := fun g hg => integral_contG base (cchs.mul hg)
  have Eint : ∀ a p, ∫ x, chs x * v p (X a x) ∂base ≤ (32 + 32 * M2) * τ * Zt := by
    intro a p
    have h1 : ∫ x, chs x * v p (X a x) ∂base ≤ ∫ x, chs x * R a p x ∂base :=
      integral_mono (ichs _ (cv p a)) (ichs _ (cR a p))
        (fun x => mul_le_mul_of_nonneg_left (vR a p x) (chs0 x))
    refine h1.trans ?_
    have e : (fun x => chs x * R a p x)
        = fun x => 32 * τ * chs x + 8 * ∑ i : Fin 4, chs x * sq a (plink p i) x := by
      funext x; simp only [hR]; rw [← Finset.mul_sum]; ring
    have i1 : Integrable (fun x => 32 * τ * chs x) base := (integral_contG base cchs).const_mul _
    have i2 : ∀ i : Fin 4, Integrable (fun x => chs x * sq a (plink p i) x) base := fun i =>
      ichs _ (csq _ _)
    have i3 : Integrable (fun x => 8 * ∑ i : Fin 4, chs x * sq a (plink p i) x) base :=
      (integrable_finsetSum _ fun i _ => i2 i).const_mul _
    rw [e, integral_add i1 i3, integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun i _ => i2 i), masst]
    have h2 : ∑ i : Fin 4, ∫ x, chs x * sq a (plink p i) x ∂base ≤ ∑ _i : Fin 4, M2 * τ * Zt :=
      Finset.sum_le_sum fun i _ => mom a (plink p i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h2
    linarith
  -- the kernel as an integral over bridges
  set F : (UVLean.Link L → Fin j → G) → ℝ := fun x =>
    σ / 2 * lm * ∑ a : Fin (j + 1), ∑ p : Sites L, (v p (X a.castSucc x) + v p (X a.succ x)) with hF'
  have cF : Continuous F := continuous_const.mul (continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun p _ => (cv p _).add (cv p _))
  have kernel : (kStepSym (L := L) D hK hP lm ht j).ev (U, V) = ∫ x, chs x * Real.exp (-F x) ∂base := by
    rw [kStepSym_path]
    have T := mp_transpose (G := G) (Fin j) (UVLean.Link L)
    have cpp : Continuous (fun W : Fin j → UVLean.Link L → G => pathProd D hK hP lm ht j U V W) :=
      cont_pathProd D hK hP lm ht j (fun _ => U) (fun _ => V) (fun W => W) continuous_const
        continuous_const continuous_id
    have tr : ∫ W, pathProd D hK hP lm ht j U V W ∂(Measure.pi fun _ : Fin j => μL L G)
        = ∫ x, pathProd D hK hP lm ht j U V (fun a e => x e a) ∂base := by
      have hm := T.map_eq
      rw [show (Measure.pi fun _ : Fin j => μL L G)
          = (Measure.pi fun _ : Fin j => Measure.pi fun _ : UVLean.Link L => haarP G) from rfl, ← hm,
        integral_map T.measurable.aemeasurable cpp.aestronglyMeasurable]
    rw [tr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only []
    have pa : ∀ a, UVLean.Rp.path U V (fun a e => x e a) a = X a x := by
      intro a
      funext e
      simp only [hX]
      unfold UVLean.Rp.path bpath
      cases a using Fin.cases with
      | zero => simp only [Fin.cons_zero]
      | succ b =>
        simp only [Fin.cons_succ]
        cases b using Fin.lastCases with
        | last => simp only [Fin.snoc_last]
        | cast k => simp only [Fin.snoc_castSucc]
    have qq : ∏ a : Fin (j + 1), qf D σ (X a.castSucc x) (X a.succ x) = chs x := by
      unfold qf
      rw [Finset.prod_comm]
      rfl
    have ww : ∏ a : Fin (j + 1), wf D lm (σ / 2) (X a.castSucc x) * wf D lm (σ / 2) (X a.succ x)
        = Real.exp (-F x) := by
      unfold wf
      simp only [← Real.exp_add]
      rw [← Real.exp_sum]
      congr 1
      simp only [hF', hv]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_add_distrib]
      ring
    have split : pathProd D hK hP lm ht j U V (fun a e => x e a)
        = (∏ a : Fin (j + 1), qf D σ (X a.castSucc x) (X a.succ x)) *
          ∏ a : Fin (j + 1), wf D lm (σ / 2) (X a.castSucc x) * wf D lm (σ / 2) (X a.succ x) := by
      unfold pathProd
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [ev_kSym, pa, pa]
      simp only []
      ring
    rw [split, qq, ww]
  -- the mean of `F`
  have card : (Fintype.card (Sites L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  set Mx : ℝ := E * (L : ℝ) ^ 2 with hMx
  have meanF : ∫ x, chs x * F x ∂base ≤ Mx * Zt := by
    have e : (fun x => chs x * F x) = fun x => σ / 2 * lm * ∑ a : Fin (j + 1), ∑ p : Sites L,
        (chs x * v p (X a.castSucc x) + chs x * v p (X a.succ x)) := by
      funext x
      simp only [hF', ← mul_add, ← Finset.mul_sum]
      ring
    have i1 : ∀ (a : Fin (j + 1)) (p : Sites L), Integrable
        (fun x => chs x * v p (X a.castSucc x) + chs x * v p (X a.succ x)) base :=
      fun a p => (ichs _ (cv p _)).add (ichs _ (cv p _))
    have i2 : ∀ a : Fin (j + 1), Integrable (fun x => ∑ p : Sites L,
        (chs x * v p (X a.castSucc x) + chs x * v p (X a.succ x))) base :=
      fun a => integrable_finsetSum _ fun p _ => i1 a p
    rw [e, integral_const_mul, integral_finsetSum _ (fun a _ => i2 a)]
    have h1 : ∑ a : Fin (j + 1), ∫ x, (∑ p : Sites L,
          (chs x * v p (X a.castSucc x) + chs x * v p (X a.succ x))) ∂base
        ≤ ∑ _a : Fin (j + 1), ∑ _p : Sites L, 2 * ((32 + 32 * M2) * τ * Zt) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [integral_finsetSum _ (fun p _ => i1 a p)]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [integral_add (ichs _ (cv p _)) (ichs _ (cv p _)), two_mul]
      exact add_le_add (Eint _ _) (Eint _ _)
    have k0 : 0 ≤ σ / 2 * lm := mul_nonneg (by linarith) lm0
    refine (mul_le_mul_of_nonneg_left h1 k0).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, card]
    have key : σ / 2 * lm * (((j + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 * (2 * ((32 + 32 * M2) * τ * Zt))))
        = c ^ 2 * (Mx * Zt) := by
      rw [hMx, hEd, hlm, hσdef]
      push_cast
      field_simp
    rw [key]
    have : 0 ≤ Mx * Zt := mul_nonneg (by positivity) Zt0.le
    exact mul_le_of_le_one_left this (pow_le_one₀ hc.le hc1)
  -- convexity of the exponential
  have low : Real.exp (-Mx) * Zt ≤ ∫ x, chs x * Real.exp (-F x) ∂base := by
    have pt : ∀ x, Real.exp (-Mx) * ((1 + Mx) * chs x - chs x * F x) ≤ chs x * Real.exp (-F x) := by
      intro x
      have h1 : 1 + (Mx - F x) ≤ Real.exp (Mx - F x) := by
        have := Real.add_one_le_exp (Mx - F x)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (chs0 x) (Real.exp_pos (-Mx)).le)
      have e : chs x * Real.exp (-Mx) * Real.exp (Mx - F x) = chs x * Real.exp (-F x) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [e] at h2
      linarith [show chs x * Real.exp (-Mx) * (1 + (Mx - F x))
        = Real.exp (-Mx) * ((1 + Mx) * chs x - chs x * F x) by ring]
    have j1 : Integrable (fun x => (1 + Mx) * chs x) base := (integral_contG base cchs).const_mul _
    have j2 : Integrable (fun x => chs x * F x) base := ichs F cF
    have j3 : Integrable (fun x => Real.exp (-Mx) * ((1 + Mx) * chs x - chs x * F x)) base :=
      (j1.sub j2).const_mul _
    have h := integral_mono j3 (ichs _ cF.neg.rexp) pt
    rw [integral_const_mul, integral_sub j1 j2, integral_const_mul, masst] at h
    refine le_trans ?_ h
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith
  rw [kernel]
  refine le_trans ?_ low
  -- each link
  have each : ∀ e : UVLean.Link L, (max 1 K0 * τ ^ ((D0 : ℝ) / 2))⁻¹ ≤ Real.exp (-(E / 2)) * Z e := by
    intro e
    have tp : 0 < τ ^ ((D0 : ℝ) / 2) := Real.rpow_pos_of_pos τ0 _
    have dUV : d ((U e)⁻¹ * V e) ^ 2 ≤ 16 * τ := by
      have h1 : d ((U e)⁻¹ * V e) ≤ 4 * r := by
        have h2 := hF.d_mul (U e)⁻¹ (V e)
        rw [hF.d_inv] at h2
        linarith [hU e, hV e]
      have := pow_le_pow_left₀ (hF.d_nonneg _) h1 2
      rwa [mul_pow, r2, show (4 : ℝ) ^ 2 = 16 by norm_num] at this
    have h1 := (he τ τ0 τ4 ((U e)⁻¹ * V e)).1
    have h2 : Real.exp (-(16 * Ce)) ≤ Real.exp (-(Ce * d ((U e)⁻¹ * V e) ^ 2 / τ)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [div_le_iff₀ τ0]
      have := mul_le_mul_of_nonneg_left dUV hCe.le
      linarith
    have h3 : (τ ^ ((D0 : ℝ) / 2))⁻¹ / Cf0 ≤ D.p τ 1 := by
      have h := (hdiag τ τ0 τ4).1
      rwa [neg_div, Real.rpow_neg τ0.le] at h
    have h4 : (τ ^ ((D0 : ℝ) / 2))⁻¹ / Cf0 * Real.exp (-(16 * Ce)) / Ce ≤ Z e := by
      refine le_trans ?_ h1
      refine div_le_div_of_nonneg_right ?_ hCe.le
      exact mul_le_mul h3 h2 (Real.exp_pos _).le (hK.pos τ τ0 1).le
    have h5 : Real.exp (-E) ≤ Real.exp (-(E / 2)) := Real.exp_le_exp.2 (by linarith)
    have h6 : (K0 * τ ^ ((D0 : ℝ) / 2))⁻¹ ≤ Real.exp (-(E / 2)) * Z e := by
      refine le_trans (le_of_eq ?_) (mul_le_mul h5 h4 (by positivity) (Real.exp_pos _).le)
      rw [hK0, Real.exp_neg, Real.exp_neg]
      field_simp
    refine le_trans ?_ h6
    exact inv_anti₀ (mul_pos K00 tp) (mul_le_mul_of_nonneg_right (le_max_right _ _) tp.le)
  have cardL : Fintype.card (UVLean.Link L) = 2 * L ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin]; ring
  have prod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (UVLean.Link L)))
    (fun _ _ => inv_nonneg.2 (mul_nonneg (le_trans zero_le_one (le_max_left 1 K0))
      (Real.rpow_nonneg τ0.le _))) (fun e _ => each e)
  rw [Finset.prod_const, Finset.card_univ, cardL, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, cardL, ← hZt, ← Real.exp_nat_mul] at prod
  refine prod.trans (le_of_eq ?_)
  congr 2
  rw [hMx]; push_cast; ring

end UVLean.Rp
