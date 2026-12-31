/- Job Eb2, part 2g: exponential moments of the one-step log ratio
   `R = log (p_δ(e g) / p_δ(g))`, `g` of density `p_δ`.  No `sorry`. -/
import LongTable.Eb2d
import LongTable.Eb2a

open MeasureTheory Set
open scoped ENNReal

namespace UVLean.Eb

open UVLean.Rp UVLean.Lat3

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {d : G → ℝ} {D0 : ℕ}

/-- `e^x ≤ 1 + x + x² e^{|x|}` -/
theorem exp_le_quad (x : ℝ) : Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
    have h := Real.add_one_le_exp (-x)
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
    nlinarith
  have h2 : Real.exp x - 1 - x ≤ x * (Real.exp x - 1) := by nlinarith
  have h3 : x * (Real.exp x - 1) ≤ x ^ 2 * Real.exp |x| := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      nlinarith [mul_le_mul_of_nonneg_left h1 hx]
    · have h4 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
      have h5 : x * (Real.exp x - 1) ≤ x * x := mul_le_mul_of_nonpos_left h4 hx.le
      have h6 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg x)]
  linarith

/-- the one-step log ratio -/
noncomputable def Rlog (D : Gauge G) (δ : ℝ) (e g : G) : ℝ :=
  Real.log (D.p δ (e * g)) - Real.log (D.p δ g)

/-- `|R| ≤ K η (1 + (d g + η)/δ)` -/
theorem Rlog_bound (hH : HeatFacts D d D0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (δ η : ℝ) (e g : G), 0 < δ → δ ≤ 1 / 4 → η ^ 2 ≤ δ → d e ≤ η →
      |Rlog D δ e g| ≤ K * η * (1 + (d g + η) / δ) := by
  obtain ⟨Cn, hCn, hnear⟩ := hH.near
  obtain ⟨Cl, hCl, hlip⟩ := hH.lip
  refine ⟨Cn + 1 + 2 * Cl, by positivity, fun δ η e g hδ hδ4 hη hde => ?_⟩
  have hη0 : 0 ≤ η := le_trans (hH.d_nonneg e) hde
  have hη2 : η ≤ 1 / 2 := by nlinarith
  have hg0 : 0 ≤ d g := hH.d_nonneg g
  have hX : 0 ≤ (d g + η) / δ := by positivity
  unfold Rlog
  rcases le_or_gt (d g) (1 / 2) with hg | hg
  · set g' := e * g with hg'
    have up : d g' ≤ η + d g := le_trans (hH.d_mul e g) (by linarith)
    have low : d g ≤ η + d g' := by
      have h := hH.d_mul e⁻¹ g'
      rw [hg', inv_mul_cancel_left, hH.d_inv] at h
      rw [hg']; linarith
    have hg'0 : 0 ≤ d g' := hH.d_nonneg g'
    have diff : |d g' - d g| ≤ η := abs_le.2 ⟨by linarith, by linarith⟩
    have h := hnear δ hδ hδ4 g' g (by linarith) (by linarith)
    have sqd : |(d g' ^ 2 - d g ^ 2) / (2 * δ)| ≤ η * ((d g + η) / δ) := by
      have e1 : (d g' ^ 2 - d g ^ 2) / (2 * δ) = (d g' - d g) * ((d g' + d g) / (2 * δ)) := by
        ring
      rw [e1, abs_mul, abs_of_nonneg (show 0 ≤ (d g' + d g) / (2 * δ) by positivity)]
      refine mul_le_mul diff ?_ (by positivity) hη0
      rw [div_le_div_iff₀ (by positivity) hδ]
      nlinarith
    have tri : |Real.log (D.p δ g') - Real.log (D.p δ g)|
        ≤ Cn * η + η * ((d g + η) / δ) := by
      have h2 := abs_sub_abs_le_abs_add (Real.log (D.p δ g') - Real.log (D.p δ g))
        ((d g' ^ 2 - d g ^ 2) / (2 * δ))
      have h3 := mul_le_mul_of_nonneg_left diff hCn
      linarith
    refine le_trans tri ?_
    nlinarith [mul_nonneg (mul_nonneg hCl hη0) hX, mul_nonneg (mul_nonneg hCn hη0) hX,
      mul_nonneg hη0 hCl]
  · have h := hlip δ hδ hδ4 (e * g) g
    have e1 : d ((e * g)⁻¹ * g) = d e := by
      have : (e * g)⁻¹ * g = g⁻¹ * e⁻¹ * (g⁻¹)⁻¹ := by group
      rw [this, hH.d_conj, hH.d_inv]
    rw [e1] at h
    refine le_trans h ?_
    have h1 : Cl / δ * d e ≤ Cl / δ * η := mul_le_mul_of_nonneg_left hde (by positivity)
    have h2 : Cl / δ * η ≤ 2 * Cl * η * ((d g + η) / δ) := by
      have h3 : 1 ≤ 2 * (d g + η) := by linarith
      have h4 : 0 ≤ Cl * η / δ := by positivity
      calc Cl / δ * η = Cl * η / δ * 1 := by ring
        _ ≤ Cl * η / δ * (2 * (d g + η)) := mul_le_mul_of_nonneg_left h3 h4
        _ = 2 * Cl * η * ((d g + η) / δ) := by ring
    refine le_trans h1 (le_trans h2 ?_)
    nlinarith [mul_nonneg (mul_nonneg hCn hη0) hX, mul_nonneg hη0 hX,
      mul_nonneg hη0 hCn, mul_nonneg hη0 hCl]

/-- **2g**, abstract form.  For every bound `Q` on `|q|` there is one constant `C` with
`∫ p_δ e^{qR} ≤ exp (C η²/δ)` whenever `d e ≤ η`, `η² ≤ δ ≤ 1/4`. -/
theorem two_g (hK : KernelFacts D) (hH : HeatFacts D d D0) (hG : GaussBound D d) (Q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ η q : ℝ) (e : G), 0 < δ → δ ≤ 1 / 4 → η ^ 2 ≤ δ → d e ≤ η →
      |q| ≤ Q →
      ∫ g, D.p δ g * Real.exp (q * Rlog D δ e g) ∂(haarP G) ≤ Real.exp (C * η ^ 2 / δ) := by
  obtain ⟨K, hK0, hR⟩ := Rlog_bound hH
  obtain ⟨Cg, hCg, hgauss⟩ := gauss_int hK hG
  set Q' := max Q 1 with hQ'
  have hQ1 : 1 ≤ Q' := le_max_right _ _
  set M := 2 * K * Q' with hM
  have hM0 : 0 ≤ M := by positivity
  set A := 4 * K ^ 2 * Real.exp (M + 2 * (M + 2) ^ 2) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨(Q' + Q' ^ 2) * A * Cg, by positivity, fun δ η q e hδ hδ4 hη hde hq => ?_⟩
  have hqQ : |q| ≤ Q' := hq.trans (le_max_left _ _)
  have hη0 : 0 ≤ η := le_trans (hH.d_nonneg e) hde
  have hsd : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hsd2 : Real.sqrt δ ≤ 1 / 2 := by nlinarith [hsq, hsd]
  have hηs : η ≤ Real.sqrt δ := by
    rw [← Real.sqrt_sq hη0]; exact Real.sqrt_le_sqrt hη
  set a := η / Real.sqrt δ with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := (div_le_one hsd).2 hηs
  have ha2 : a ^ 2 = η ^ 2 / δ := by rw [ha, div_pow, hsq]
  -- continuity and integrability
  have cp : Continuous (D.p δ) := cont_p hK hδ
  have pos : ∀ g, 0 < D.p δ g := fun g => hK.pos δ hδ g
  have cR : Continuous (Rlog D δ e) := by
    unfold Rlog
    exact ((cp.comp (continuous_const_mul e)).log (fun g => (pos _).ne')).sub
      (cp.log (fun g => (pos _).ne'))
  set R := Rlog D δ e with hRdef
  have int : ∀ f : G → ℝ, Continuous f → Integrable (fun g => D.p δ g * f g) (haarP G) :=
    fun f hf => integrable_cont (cp.mul hf)
  have mass : ∫ g, D.p δ g ∂(haarP G) = 1 := hK.mass δ hδ
  have I1 : Integrable (fun g => D.p δ g) (haarP G) := integrable_cont cp
  have IR : Integrable (fun g => D.p δ g * R g) (haarP G) := int R cR
  set V := ∫ g, D.p δ g * (R g ^ 2 * Real.exp (Q' * |R g|)) ∂(haarP G) with hV
  have IV : Integrable (fun g => D.p δ g * (R g ^ 2 * Real.exp (Q' * |R g|))) (haarP G) :=
    int _ (by fun_prop)
  have I2 : Integrable (fun g => D.p δ g + D.p δ g * R g) (haarP G) := I1.add IR
  -- `E e^R = 1`
  have eR : ∫ g, D.p δ g * Real.exp (R g) ∂(haarP G) = 1 := by
    have e1 : ∀ g, D.p δ g * Real.exp (R g) = D.p δ (e * g) := by
      intro g
      rw [hRdef]; unfold Rlog
      rw [Real.exp_sub, Real.exp_log (pos _), Real.exp_log (pos _)]
      field_simp [(pos g).ne']
    simp only [e1]
    rw [integral_mul_left_eq_self (fun g => D.p δ g) e, mass]
  -- `E R ≤ 0`
  have ER0 : ∫ g, D.p δ g * R g ∂(haarP G) ≤ 0 := by
    have h : ∫ g, (D.p δ g * R g + D.p δ g) ∂(haarP G)
        ≤ ∫ g, D.p δ g * Real.exp (R g) ∂(haarP G) := by
      refine integral_mono (IR.add I1) (int _ (by fun_prop)) (fun g => ?_)
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (R g)) (pos g).le
      dsimp only
      linarith
    rw [integral_add IR I1, mass, eR] at h
    linarith
  -- `-E R ≤ V`
  have ER1 : -(∫ g, D.p δ g * R g ∂(haarP G)) ≤ V := by
    have h : ∫ g, D.p δ g * Real.exp (R g) ∂(haarP G)
        ≤ ∫ g, (D.p δ g + D.p δ g * R g + D.p δ g * (R g ^ 2 * Real.exp (Q' * |R g|)))
            ∂(haarP G) := by
      refine integral_mono (int _ (by fun_prop)) (I2.add IV) (fun g => ?_)
      have h1 : Real.exp (R g) ≤ 1 + R g + R g ^ 2 * Real.exp (Q' * |R g|) := by
        refine le_trans (exp_le_quad (R g)) (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)))
        calc |R g| = 1 * |R g| := (one_mul _).symm
          _ ≤ Q' * |R g| := mul_le_mul_of_nonneg_right hQ1 (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left h1 (pos g).le
      dsimp only
      nlinarith
    rw [integral_add I2 IV, integral_add I1 IR, mass, eR, ← hV] at h
    linarith
  -- `E e^{qR} ≤ 1 + q E R + q² V`
  have I3 : Integrable (fun g => D.p δ g + q * (D.p δ g * R g)) (haarP G) :=
    I1.add (IR.const_mul q)
  have main : ∫ g, D.p δ g * Real.exp (q * R g) ∂(haarP G) ≤ 1 + (Q' + Q' ^ 2) * V := by
    have h : ∫ g, D.p δ g * Real.exp (q * R g) ∂(haarP G)
        ≤ ∫ g, (D.p δ g + q * (D.p δ g * R g)
            + Q' ^ 2 * (D.p δ g * (R g ^ 2 * Real.exp (Q' * |R g|)))) ∂(haarP G) := by
      refine integral_mono (int _ (by fun_prop)) (I3.add (IV.const_mul _))
        (fun g => ?_)
      have h1 : Real.exp (q * R g)
          ≤ 1 + q * R g + Q' ^ 2 * (R g ^ 2 * Real.exp (Q' * |R g|)) := by
        refine le_trans (exp_le_quad (q * R g)) (add_le_add le_rfl ?_)
        rw [← mul_assoc]
        refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
        · rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (neg_le_of_abs_le hqQ) (le_of_abs_le hqQ)) (sq_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hqQ (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left h1 (pos g).le
      dsimp only
      nlinarith
    rw [integral_add I3 (IV.const_mul _), integral_add I1 (IR.const_mul q), mass,
      integral_const_mul, integral_const_mul, ← hV] at h
    refine le_trans h ?_
    have hV0 : 0 ≤ V := by
      rw [hV]
      exact integral_nonneg (fun g => mul_nonneg (pos g).le (by positivity))
    have hq1 : q * ∫ g, D.p δ g * R g ∂(haarP G) ≤ Q' * V := by
      set E := ∫ g, D.p δ g * R g ∂(haarP G) with hE
      calc q * E ≤ |q * E| := le_abs_self _
        _ = |q| * (-E) := by rw [abs_mul, abs_of_nonpos ER0]
        _ ≤ Q' * V := mul_le_mul hqQ ER1 (by linarith) (by positivity)
    linarith [show (Q' + Q' ^ 2) * V = Q' * V + Q' ^ 2 * V by ring]
  -- the bound for `V`
  have pt : ∀ g, R g ^ 2 * Real.exp (Q' * |R g|)
      ≤ A * a ^ 2 * Real.exp (d g ^ 2 / (8 * δ)) := by
    intro g
    set s := d g / Real.sqrt δ with hs
    have hs0 : 0 ≤ s := div_nonneg (hH.d_nonneg g) hsd.le
    have hRb : |R g| ≤ 2 * K * a * (1 + s) := by
      have h := hR δ η e g hδ hδ4 hη hde
      refine le_trans h ?_
      have hη' : η = a * Real.sqrt δ := by rw [ha]; field_simp
      have hd' : d g = s * Real.sqrt δ := by rw [hs]; field_simp
      have e1 : K * η * (1 + (d g + η) / δ) = K * a * (Real.sqrt δ + (s + a)) := by
        rw [hη', hd']
        field_simp
        linear_combination (a * (s + a)) * hsq
      rw [e1]
      have h2 : Real.sqrt δ + (s + a) ≤ 2 * (1 + s) := by linarith
      calc K * a * (Real.sqrt δ + (s + a)) ≤ K * a * (2 * (1 + s)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * K * a * (1 + s) := by ring
    have hR2 : |R g| ≤ 2 * K * (1 + s) := by
      refine le_trans hRb ?_
      have : 2 * K * a ≤ 2 * K * 1 := mul_le_mul_of_nonneg_left ha1 (by positivity)
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h1 : R g ^ 2 ≤ 4 * K ^ 2 * a ^ 2 * (1 + s) ^ 2 := by
      rw [← sq_abs]
      refine le_trans (pow_le_pow_left₀ (abs_nonneg _) hRb 2) (le_of_eq (by ring))
    have h2 : (1 + s) ^ 2 ≤ Real.exp (2 * s) := by
      have h := Real.add_one_le_exp s
      have h' := pow_le_pow_left₀ (by positivity) (show 1 + s ≤ Real.exp s by linarith) 2
      rw [← Real.exp_nat_mul] at h'
      exact_mod_cast h'
    have h3 : Real.exp (Q' * |R g|) ≤ Real.exp (M * (1 + s)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ Q' by positivity)
      refine le_trans this (le_of_eq ?_)
      rw [hM]; ring
    have h4 : Real.exp (2 * s) * Real.exp (M * (1 + s))
        ≤ Real.exp (M + 2 * (M + 2) ^ 2) * Real.exp (d g ^ 2 / (8 * δ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e1 : d g ^ 2 / (8 * δ) = s ^ 2 / 8 := by
        rw [hs, div_pow, hsq]; ring
      rw [e1]
      nlinarith [sq_nonneg (s - 4 * (M + 2))]
    calc R g ^ 2 * Real.exp (Q' * |R g|)
        ≤ (4 * K ^ 2 * a ^ 2 * Real.exp (2 * s)) * Real.exp (M * (1 + s)) :=
          mul_le_mul (le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))) h3
            (Real.exp_pos _).le (by positivity)
      _ = 4 * K ^ 2 * a ^ 2 * (Real.exp (2 * s) * Real.exp (M * (1 + s))) := by ring
      _ ≤ 4 * K ^ 2 * a ^ 2 * (Real.exp (M + 2 * (M + 2) ^ 2) * Real.exp (d g ^ 2 / (8 * δ))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = A * a ^ 2 * Real.exp (d g ^ 2 / (8 * δ)) := by rw [hA]; ring
  have cd := hH.d_cont
  have Ie : Integrable (fun g => D.p δ g * Real.exp (d g ^ 2 / (8 * δ))) (haarP G) :=
    int _ (by fun_prop)
  have gr : ∫ g, D.p δ g * Real.exp (d g ^ 2 / (8 * δ)) ∂(haarP G) ≤ Cg := by
    have h := hgauss δ hδ hδ4
    have e1 : ∀ g, pE D δ g * ENNReal.ofReal (Real.exp (d g ^ 2 / (8 * δ)))
        = ENNReal.ofReal (D.p δ g * Real.exp (d g ^ 2 / (8 * δ))) := fun g =>
      (ENNReal.ofReal_mul (pos g).le).symm
    simp only [e1] at h
    rw [← ofReal_integral_eq_lintegral_ofReal Ie
      (ae_of_all _ (fun g => mul_nonneg (pos g).le (Real.exp_pos _).le))] at h
    exact (ENNReal.ofReal_le_ofReal_iff hCg.le).1 h
  have Vb : V ≤ A * a ^ 2 * Cg := by
    have h : V ≤ ∫ g, A * a ^ 2 * (D.p δ g * Real.exp (d g ^ 2 / (8 * δ))) ∂(haarP G) := by
      refine integral_mono IV (Ie.const_mul _) (fun g => ?_)
      have := mul_le_mul_of_nonneg_left (pt g) (pos g).le
      dsimp only
      linarith
    rw [integral_const_mul] at h
    exact le_trans h (mul_le_mul_of_nonneg_left gr (by positivity))
  have fin : (Q' + Q' ^ 2) * V ≤ (Q' + Q' ^ 2) * A * Cg * η ^ 2 / δ := by
    have := mul_le_mul_of_nonneg_left Vb (show 0 ≤ Q' + Q' ^ 2 by positivity)
    refine le_trans this (le_of_eq ?_)
    rw [ha2]; ring
  have := Real.add_one_le_exp ((Q' + Q' ^ 2) * A * Cg * η ^ 2 / δ)
  linarith

/-- the same, as a `lintegral` against the one-step measure -/
theorem two_g_nu (hK : KernelFacts D) (hH : HeatFacts D d D0) (hG : GaussBound D d) (Q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ η q : ℝ) (e : G), 0 < δ → δ ≤ 1 / 4 → η ^ 2 ≤ δ → d e ≤ η →
      |q| ≤ Q →
      ∫⁻ g, ENNReal.ofReal (Real.exp (q * Rlog D δ e g)) ∂(nu D δ)
        ≤ ENNReal.ofReal (Real.exp (C * η ^ 2 / δ)) := by
  obtain ⟨C, hC, h⟩ := two_g hK hH hG Q
  refine ⟨C, hC, fun δ η q e hδ hδ4 hη hde hq => ?_⟩
  have cp : Continuous (D.p δ) := cont_p hK hδ
  have cR : Continuous (Rlog D δ e) := by
    unfold Rlog
    exact ((cp.comp (continuous_const_mul e)).log (fun g => (hK.pos δ hδ _).ne')).sub
      (cp.log (fun g => (hK.pos δ hδ _).ne'))
  have ce : Continuous fun g => Real.exp (q * Rlog D δ e g) := (cR.const_mul q).rexp
  have I : Integrable (fun g => D.p δ g * Real.exp (q * Rlog D δ e g)) (haarP G) :=
    integrable_cont (cp.mul ce)
  rw [lint_nu hK hδ (ce.measurable.ennreal_ofReal)]
  have e1 : ∀ g, pE D δ g * ENNReal.ofReal (Real.exp (q * Rlog D δ e g))
      = ENNReal.ofReal (D.p δ g * Real.exp (q * Rlog D δ e g)) := fun g =>
    (ENNReal.ofReal_mul (hK.pos δ hδ g).le).symm
  simp only [e1]
  rw [← ofReal_integral_eq_lintegral_ofReal I
    (ae_of_all _ (fun g => mul_nonneg (hK.pos δ hδ g).le (Real.exp_pos _).le))]
  exact ENNReal.ofReal_le_ofReal (h δ η q e hδ hδ4 hη hde hq)

/-- **2g for `U(1)`**: `e = exp b`, `‖b‖ ≤ δ^{1/2}`. -/
theorem two_g_U1 (Q : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (δ q : ℝ) (b : lieU1.𝔤), 0 < δ → δ ≤ 1 / 4 →
    ‖b‖ ≤ Real.sqrt δ → |q| ≤ Q →
    ∫ g, U1.p δ g * Real.exp (q * Rlog U1 δ (lieU1.expo b) g) ∂(haarP Circle)
      ≤ Real.exp (C * ‖b‖ ^ 2 / δ) := by
  obtain ⟨hK, hH, hG⟩ := hyps_U1
  obtain ⟨C, hC, h⟩ := two_g hK hH hG Q
  refine ⟨C, hC, fun δ q b hδ hδ4 hb hq => h δ ‖b‖ q _ hδ hδ4 ?_ (u1_dist_expo_le b) hq⟩
  calc ‖b‖ ^ 2 ≤ Real.sqrt δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = δ := Real.sq_sqrt hδ.le

/-- **2g for `SU(2)`** -/
theorem two_g_SU2 (Q : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (δ q : ℝ) (b : lieSU2.𝔤), 0 < δ → δ ≤ 1 / 4 →
    ‖b‖ ≤ Real.sqrt δ → |q| ≤ Q →
    ∫ g, SU2.p δ g * Real.exp (q * Rlog SU2 δ (lieSU2.expo b) g) ∂(haarP S3)
      ≤ Real.exp (C * ‖b‖ ^ 2 / δ) := by
  obtain ⟨hK, hH, hG⟩ := hyps_SU2
  obtain ⟨C, hC, h⟩ := two_g hK hH hG Q
  refine ⟨C, hC, fun δ q b hδ hδ4 hb hq => h δ ‖b‖ q _ hδ hδ4 ?_ (su2_dist_expo_le b) hq⟩
  calc ‖b‖ ^ 2 ≤ Real.sqrt δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = δ := Real.sq_sqrt hδ.le

/-- the numerical hypotheses of 2e, 2f and 2g can all hold (with `δ = 1/8`, `n = 1`, `k = 0`) -/
theorem two_sat :
    (∃ (δ : ℝ) (n : ℕ), 0 < δ ∧ 1 ≤ n ∧ ((n : ℝ) + 1) * δ ≤ 1 / 4) ∧
    (∃ (δ : ℝ) (k : ℕ), 0 < δ ∧ (((k + 1 + k : ℕ) : ℝ) + 1) * δ ≤ 1 / 4) ∧
    (∃ δ η q Q : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ 0 < η ∧ η ^ 2 ≤ δ ∧ |q| ≤ Q ∧ q ≠ 0) := by
  refine ⟨⟨1 / 8, 1, by norm_num, le_rfl, by norm_num⟩, ⟨1 / 8, 0, by norm_num, by norm_num⟩,
    1 / 4, 1 / 2, 64, 64, by norm_num, le_rfl, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 64)]

end UVLean.Eb
