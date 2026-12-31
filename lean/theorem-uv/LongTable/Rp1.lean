/- Session C, job C1 (part 1): the structure `HeatFacts` and the facts that follow from
   `KernelFacts`, the Gaussian lemma and the two logarithmic Lipschitz bounds.  No `sorry`. -/
import LongTable.Statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory Set

namespace UVLean.Rp

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- Heat-kernel facts (job C1). `d` is the geodesic distance to `1`, `D0 = dim 𝔤`. -/
structure HeatFacts (D : Gauge G) (d : G → ℝ) (D0 : ℕ) : Prop where
  d_cont : Continuous d
  d_nonneg : ∀ g, 0 ≤ d g
  d_one : d 1 = 0
  d_inv : ∀ g, d g⁻¹ = d g
  d_conj : ∀ g h, d (h * g * h⁻¹) = d g
  d_mul : ∀ g h, d (g * h) ≤ d g + d h
  /-- (a) -/
  le_one : ∀ t, 0 < t → ∀ g, D.p t g ≤ D.p t 1
  anti : ∀ s t, 0 < s → 0 < t → D.p (s + t) 1 ≤ D.p s 1
  /-- (b) -/
  half : ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 / 4 → D.p (t / 2) 1 ≤ C * D.p t 1
  /-- (c) -/
  near : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g g', d g ≤ 1 → d g' ≤ 1 →
    |Real.log (D.p t g) - Real.log (D.p t g') + (d g ^ 2 - d g' ^ 2) / (2 * t)| ≤ C * |d g - d g'|
  /-- (d) -/
  lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g g',
    |Real.log (D.p t g) - Real.log (D.p t g')| ≤ C / t * d (g⁻¹ * g')
  /-- (e) -/
  two_sided : ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g,
    D.p t 1 * Real.exp (-(C * d g ^ 2 / t)) / C ≤ D.p t g ∧
      D.p t g ≤ C * D.p t 1 * Real.exp (-(d g ^ 2 / (8 * t)))
  /-- (f) -/
  diag : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
    t ^ (-(D0 : ℝ) / 2) / C ≤ D.p t 1 ∧ D.p t 1 ≤ C * t ^ (-(D0 : ℝ) / 2)

variable {D : Gauge G}

theorem cont_p (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) : Continuous (D.p t) := by
  have := hK.cont.comp_continuous (f := fun g : G => (t, g)) (by fun_prop)
    (fun g => ⟨ht, mem_univ _⟩)
  exact this

theorem integrableH {f : G → ℝ} (hf : Continuous f) : Integrable f (haarP G) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem p_le_one (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) (g : G) : D.p t g ≤ D.p t 1 := by
  have ht2 : 0 < t / 2 := by positivity
  have hc := cont_p hK ht2
  have hg := hK.semigroup (t / 2) (t / 2) ht2 ht2 g
  have h1 := hK.semigroup (t / 2) (t / 2) ht2 ht2 1
  rw [add_halves] at hg h1
  have e1 : ∀ h : G, D.p (t / 2) (h⁻¹ * 1) = D.p (t / 2) h := by
    intro h; rw [mul_one, hK.symm]
  simp_rw [e1] at h1
  have e2 : ∀ h : G, D.p (t / 2) (h⁻¹ * g) = D.p (t / 2) (g⁻¹ * h) := by
    intro h
    rw [← hK.symm (t / 2) (h⁻¹ * g), mul_inv_rev, inv_inv]
  simp_rw [e2] at hg
  have hc2 : Continuous (fun h => D.p (t / 2) (g⁻¹ * h)) := hc.comp (by fun_prop)
  have i1 : Integrable (fun h => D.p (t / 2) h * D.p (t / 2) h) (haarP G) := integrableH (hc.mul hc)
  have i2 : Integrable (fun h => D.p (t / 2) (g⁻¹ * h) * D.p (t / 2) (g⁻¹ * h)) (haarP G) :=
    integrableH (hc2.mul hc2)
  have e3 : ∫ h, D.p (t / 2) (g⁻¹ * h) * D.p (t / 2) (g⁻¹ * h) ∂(haarP G)
      = ∫ h, D.p (t / 2) h * D.p (t / 2) h ∂(haarP G) :=
    integral_mul_left_eq_self (fun h => D.p (t / 2) h * D.p (t / 2) h) g⁻¹
  have i3 := (i1.add i2).div_const 2
  have hle : ∫ h, D.p (t / 2) h * D.p (t / 2) (g⁻¹ * h) ∂(haarP G) ≤
      ∫ h, (D.p (t / 2) h * D.p (t / 2) h +
        D.p (t / 2) (g⁻¹ * h) * D.p (t / 2) (g⁻¹ * h)) / 2 ∂(haarP G) := by
    refine integral_mono (integrableH (hc.mul hc2)) i3 fun h => ?_
    simp only
    nlinarith [sq_nonneg (D.p (t / 2) h - D.p (t / 2) (g⁻¹ * h))]
  rw [integral_div, integral_add i1 i2, e3, hg, h1] at hle
  linarith

theorem p_anti (hK : KernelFacts D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    D.p (s + t) 1 ≤ D.p s 1 := by
  rw [← hK.semigroup s t hs ht 1]
  have e : ∀ h : G, D.p t (h⁻¹ * 1) = D.p t h := by intro h; rw [mul_one, hK.symm]
  simp_rw [e]
  calc ∫ h, D.p s h * D.p t h ∂(haarP G) ≤ ∫ h, D.p s 1 * D.p t h ∂(haarP G) := by
        refine integral_mono (integrableH ((cont_p hK hs).mul (cont_p hK ht)))
          (integrableH (continuous_const.mul (cont_p hK ht))) fun h => ?_
        exact mul_le_mul_of_nonneg_right (p_le_one hK hs h) (hK.pos t ht h).le
    _ = D.p s 1 := by rw [integral_const_mul, hK.mass t ht, mul_one]

/-- Mean value bound on a closed interval, derivative needed only inside. -/
theorem lip_Icc {f f' : ℝ → ℝ} {a b K : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hb : ∀ x ∈ Ioo a b, |f' x| ≤ K)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |f x - f y| ≤ K * |x - y| := by
  have key : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc a b → x < y → |f y - f x| ≤ K * (y - x) := by
    intro x y hx hy hxy
    have hsub : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (hc.mono (Icc_subset_Icc hx.1 hy.2)) (fun z hz => hd z (hsub hz))
    have h := hb c (hsub hc1)
    rw [hc2, abs_div, abs_of_pos (sub_pos.2 hxy), div_le_iff₀ (sub_pos.2 hxy)] at h
    exact h
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_sub_comm (f x), abs_sub_comm x, abs_of_pos (sub_pos.2 h)]
    exact key x y hx hy h
  · subst h; simp
  · rw [abs_of_pos (sub_pos.2 h)]
    exact key y x hy hx h

/-- Everything in `HeatFacts` from the kernel facts, the distance axioms, the Gaussian lemma,
(c), the radial form of (d) and (f). -/
theorem heatFacts_of {d : G → ℝ} {D0 : ℕ} (hK : KernelFacts D)
    (d_cont : Continuous d) (d_nonneg : ∀ g, 0 ≤ d g) (d_one : d 1 = 0)
    (d_inv : ∀ g, d g⁻¹ = d g) (d_conj : ∀ g h, d (h * g * h⁻¹) = d g)
    (d_mul : ∀ g h, d (g * h) ≤ d g + d h)
    (gauss : ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g,
      D.p t g * Real.exp (d g ^ 2 / (8 * t)) ≤ C * D.p (4 * t) g)
    (near : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g g', d g ≤ 1 → d g' ≤ 1 →
      |Real.log (D.p t g) - Real.log (D.p t g') + (d g ^ 2 - d g' ^ 2) / (2 * t)| ≤
        C * |d g - d g'|)
    (rad : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g g',
      |Real.log (D.p t g) - Real.log (D.p t g')| ≤ C / t * |d g - d g'|)
    (diag : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
      t ^ (-(D0 : ℝ) / 2) / C ≤ D.p t 1 ∧ D.p t 1 ≤ C * t ^ (-(D0 : ℝ) / 2)) :
    HeatFacts D d D0 := by
  obtain ⟨CG, hCG, hg⟩ := gauss
  obtain ⟨Cc, hCc, hc⟩ := near
  obtain ⟨Cd, hCd, hdd⟩ := rad
  have hlip : ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g g',
      |Real.log (D.p t g) - Real.log (D.p t g')| ≤ Cd / t * d (g⁻¹ * g') := by
    intro t ht ht4 g g'
    refine (hdd t ht ht4 g g').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 := d_mul g (g⁻¹ * g')
    have h2 := d_mul g' (g'⁻¹ * g)
    rw [mul_inv_cancel_left] at h1 h2
    have e : d (g'⁻¹ * g) = d (g⁻¹ * g') := by
      rw [← d_inv (g'⁻¹ * g), mul_inv_rev, inv_inv]
    rw [abs_le]; constructor <;> linarith
  refine ⟨d_cont, d_nonneg, d_one, d_inv, d_conj, d_mul,
    fun t ht g => p_le_one hK ht g, fun s t hs ht => p_anti hK hs ht, ⟨CG, hCG, ?_⟩,
    ⟨Cc, hCc, hc⟩, ⟨Cd, hCd, hlip⟩, ?_, diag⟩
  · intro t ht ht4
    have h := hg (t / 2) (by positivity) (by linarith) 1
    rw [d_one] at h
    have e4 : 4 * (t / 2) = t + t := by ring
    have e0 : (0 : ℝ) ^ 2 / (8 * (t / 2)) = 0 := by simp
    rw [e4, e0, Real.exp_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (p_anti hK ht ht) hCG.le)
  · refine ⟨max (max CG (Real.exp Cc)) (max (Cc + 1 / 2) (max Cd 1)), ?_, ?_⟩
    · exact lt_of_lt_of_le hCG ((le_max_left _ _).trans (le_max_left _ _))
    intro t ht ht4 g
    set C := max (max CG (Real.exp Cc)) (max (Cc + 1 / 2) (max Cd 1)) with hCdef
    have hC1 : CG ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hC2 : Real.exp Cc ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hC3 : Cc + 1 / 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC4 : Cd ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hC0 : 0 < C := lt_of_lt_of_le hCG hC1
    have p1 := hK.pos t ht 1
    have pg := hK.pos t ht g
    have dg := d_nonneg g
    constructor
    · -- lower bound
      have main : Real.log (D.p t 1) - C * d g ^ 2 / t - Cc ≤ Real.log (D.p t g) ∨
          (1 < d g ∧ Real.log (D.p t 1) - C * d g ^ 2 / t ≤ Real.log (D.p t g)) := by
        rcases le_or_gt (d g) 1 with h1 | h1
        · left
          have h := hc t ht ht4 g 1 h1 (by rw [d_one]; norm_num)
          rw [d_one] at h
          have e : (d g ^ 2 - (0 : ℝ) ^ 2) / (2 * t) = d g ^ 2 / (2 * t) := by ring
          rw [e, sub_zero, abs_of_nonneg dg] at h
          have h2 := (abs_le.1 h).1
          have h3 : d g ^ 2 / (2 * t) ≤ C * d g ^ 2 / t := by
            have e1 : d g ^ 2 / (2 * t) = 1 / 2 * d g ^ 2 / t := by field_simp
            rw [e1]; gcongr; linarith
          have h4 : Cc * d g ≤ Cc := by nlinarith
          linarith
        · right
          refine ⟨h1, ?_⟩
          have h := hlip t ht ht4 g 1
          rw [mul_one, d_inv] at h
          have h2 := (abs_le.1 h).1
          have h3 : Cd / t * d g ≤ C * d g ^ 2 / t := by
            have e1 : Cd / t * d g = Cd * d g / t := by ring
            rw [e1]
            gcongr
            nlinarith
          have h5 := (abs_le.1 h).2
          linarith
      have hlog : Real.log (D.p t 1) - C * d g ^ 2 / t - Cc ≤ Real.log (D.p t g) := by
        rcases main with h | ⟨_, h⟩
        · exact h
        · linarith
      have h := Real.exp_le_exp.2 hlog
      rw [Real.exp_log pg, Real.exp_sub, Real.exp_sub, Real.exp_log p1] at h
      rw [Real.exp_neg, ← div_eq_mul_inv]
      refine le_trans ?_ h
      gcongr
    · have h := hg t ht ht4 g
      have h4 : D.p (4 * t) g ≤ D.p t 1 := by
        refine (p_le_one hK (by positivity) g).trans ?_
        have e : 4 * t = t + 3 * t := by ring
        rw [e]; exact p_anti hK ht (by positivity)
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact h.trans (mul_le_mul hC1 h4 (hK.pos _ (by positivity) g).le hC0.le)

end UVLean.Rp
