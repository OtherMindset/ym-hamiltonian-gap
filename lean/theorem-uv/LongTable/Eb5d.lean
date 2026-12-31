/- Job Eb5: the exponential moment of an odd sum along the free walk (the martingale of 5b). -/
import LongTable.Eb5c

open Finset MeasureTheory
open scoped ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G}

def Zw (φ : ℕ → G → G → ℝ) (n : ℕ) (x : Fin n → G) : ℝ := ∑ i : Fin n, φ i (U x i) (x i)

theorem meas_Zw {φ : ℕ → G → G → ℝ} (hφ : ∀ i, Measurable (Function.uncurry (φ i))) (n : ℕ) :
    Measurable (Zw φ n) :=
  Finset.measurable_sum _ fun i _ =>
    (hφ i).comp ((meas_U (i : ℕ)).prodMk (measurable_pi_apply i))

theorem Zw_snoc (φ : ℕ → G → G → ℝ) (n : ℕ) (g : Fin n → G) (a : G) :
    Zw φ (n + 1) (Fin.snoc (α := fun _ => G) g a) = Zw φ n g + φ n (U g n) a := by
  unfold Zw
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castSucc, Fin.snoc_castSucc]
    rw [U_snoc g a i.isLt.le]
  · simp only [Fin.val_last, Fin.snoc_last]
    rw [U_snoc g a le_rfl]

/-- one step: a bounded odd function under the symmetric law `ν_δ` -/
theorem odd_step (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (h : G → ℝ) (hm : Measurable h)
    (hodd : ∀ a, h a⁻¹ = -h a) (b t : ℝ) (hb : ∀ a, |h a| ≤ b) :
    ∫⁻ a, ENNReal.ofReal (Real.exp (t * h a)) ∂(nu D δ)
      ≤ ENNReal.ofReal (Real.exp (t ^ 2 * b ^ 2 / 2)) := by
  have := nu_prob hK hδ
  have m1 : Measurable fun a => ENNReal.ofReal (Real.exp (t * h a)) :=
    (Real.measurable_exp.comp (hm.const_mul t)).ennreal_ofReal
  have m2 : Measurable fun a => ENNReal.ofReal (Real.exp (-(t * h a))) :=
    (Real.measurable_exp.comp (hm.const_mul t).neg).ennreal_ofReal
  have e : ∫⁻ a, ENNReal.ofReal (Real.exp (t * h a)) ∂(nu D δ)
      = ∫⁻ a, ENNReal.ofReal (Real.exp (-(t * h a))) ∂(nu D δ) := by
    rw [← (nu_inv hK hδ).lintegral_comp m1]
    refine lintegral_congr fun a => ?_
    rw [hodd, mul_neg]
  have two : ∫⁻ a, ENNReal.ofReal (Real.exp (t * h a)) ∂(nu D δ)
      + ∫⁻ a, ENNReal.ofReal (Real.exp (t * h a)) ∂(nu D δ)
      ≤ ENNReal.ofReal (Real.exp (t ^ 2 * b ^ 2 / 2))
        + ENNReal.ofReal (Real.exp (t ^ 2 * b ^ 2 / 2)) := by
    nth_rewrite 2 [e]
    rw [← lintegral_add_left m1]
    have key : ∀ a, ENNReal.ofReal (Real.exp (t * h a)) + ENNReal.ofReal (Real.exp (-(t * h a)))
        ≤ ENNReal.ofReal (Real.exp (t ^ 2 * b ^ 2 / 2))
          + ENNReal.ofReal (Real.exp (t ^ 2 * b ^ 2 / 2)) := by
      intro a
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have c1 := Real.cosh_le_exp_half_sq (t * h a)
      rw [Real.cosh_eq] at c1
      have c2 : (t * h a) ^ 2 / 2 ≤ t ^ 2 * b ^ 2 / 2 := by
        have : h a ^ 2 ≤ b ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hb a) 2
          rwa [sq_abs] at this
        rw [mul_pow]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (sq_nonneg _))
          (by norm_num)
      have c3 := Real.exp_le_exp.2 c2
      linarith
    refine (lintegral_mono key).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  rw [← two_mul, ← two_mul] at two
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 two

/-- the exponential moment, by induction over the steps -/
theorem odd_walk (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (φ : ℕ → G → G → ℝ)
    (hm : ∀ i, Measurable (Function.uncurry (φ i))) (hodd : ∀ i y a, φ i y a⁻¹ = -φ i y a)
    (b t : ℝ) (hb : ∀ i y a, |φ i y a| ≤ b) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * Zw φ n x)) ∂(fw D δ n)
      ≤ ENNReal.ofReal (Real.exp (t ^ 2 * b ^ 2 / 2 * n)) := by
  have := nu_prob hK hδ
  induction n with
  | zero =>
    rw [lint_fw_zero]
    simp [Zw]
  | succ n ih =>
    have : SFinite (fw D δ n) := by unfold fw; infer_instance
    have mf : Measurable fun x : Fin (n + 1) → G => ENNReal.ofReal (Real.exp (t * Zw φ (n + 1) x)) :=
      (Real.measurable_exp.comp ((meas_Zw hm _).const_mul t)).ennreal_ofReal
    rw [lint_snoc hK hδ mf]
    have mz : Measurable fun g : Fin n → G => ENNReal.ofReal (Real.exp (t * Zw φ n g)) :=
      (Real.measurable_exp.comp ((meas_Zw hm _).const_mul t)).ennreal_ofReal
    have mh : Measurable fun z : G × (Fin n → G) => φ n (U z.2 n) z.1 :=
      (hm n).comp (((meas_U n).comp measurable_snd).prodMk measurable_fst)
    have e : ∀ (a : G) (g : Fin n → G),
        ENNReal.ofReal (Real.exp (t * Zw φ (n + 1) (Fin.snoc (α := fun _ => G) g a)))
          = ENNReal.ofReal (Real.exp (t * Zw φ n g))
            * ENNReal.ofReal (Real.exp (t * φ n (U g n) a)) := by
      intro a g
      rw [Zw_snoc, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [e]
    rw [lintegral_lintegral_swap]
    swap
    · exact ((mz.comp measurable_snd).mul
        (Real.measurable_exp.comp (mh.const_mul t)).ennreal_ofReal).aemeasurable
    have inner : ∀ g : Fin n → G, ∫⁻ a, ENNReal.ofReal (Real.exp (t * Zw φ n g))
          * ENNReal.ofReal (Real.exp (t * φ n (U g n) a)) ∂(nu D δ)
        ≤ ENNReal.ofReal (Real.exp (t * Zw φ n g))
          * ENNReal.ofReal (Real.exp (t ^ 2 * b ^ 2 / 2)) := by
      intro g
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_right ?_ _
      exact odd_step hK hδ (fun a => φ n (U g n) a) ((hm n).comp (measurable_const.prodMk measurable_id))
        (fun a => hodd n _ a) b t (fun a => hb n _ a)
    refine (lintegral_mono inner).trans ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_left ih _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    push_cast; ring

/-- the tail bound -/
theorem odd_tail (hK : KernelFacts D) {δ : ℝ} (hδ : 0 < δ) (φ : ℕ → G → G → ℝ)
    (hm : ∀ i, Measurable (Function.uncurry (φ i))) (hodd : ∀ i y a, φ i y a⁻¹ = -φ i y a)
    (b lam : ℝ) (hb0 : 0 < b) (hl : 0 ≤ lam) (hb : ∀ i y a, |φ i y a| ≤ b) (n : ℕ) (hn : 1 ≤ n) :
    ∫⁻ x, Set.indicator {x | lam < |Zw φ n x|} 1 x ∂(fw D δ n)
      ≤ ENNReal.ofReal (2 * Real.exp (-(lam ^ 2 / (2 * b ^ 2 * n)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := lam / (b ^ 2 * n) with ht
  have ht0 : 0 ≤ t := by positivity
  have mz : ∀ s : ℝ, Measurable fun x : Fin n → G => ENNReal.ofReal (Real.exp (s * Zw φ n x)) :=
    fun s => (Real.measurable_exp.comp ((meas_Zw hm _).const_mul s)).ennreal_ofReal
  have pt : ∀ x : Fin n → G, Set.indicator {x | lam < |Zw φ n x|} (1 : (Fin n → G) → ℝ≥0∞) x
      ≤ ENNReal.ofReal (Real.exp (-(t * lam))) * ENNReal.ofReal (Real.exp (t * Zw φ n x))
        + ENNReal.ofReal (Real.exp (-(t * lam))) * ENNReal.ofReal (Real.exp (-t * Zw φ n x)) := by
    intro x
    by_cases h : lam < |Zw φ n x|
    · rw [Set.indicator_of_mem (by exact h), Pi.one_apply,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_add, ← Real.exp_add]
      rcases lt_abs.1 h with h' | h'
      · have : 1 ≤ Real.exp (-(t * lam) + t * Zw φ n x) :=
          Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left h'.le ht0])
        linarith [Real.exp_pos (-(t * lam) + -t * Zw φ n x)]
      · have : 1 ≤ Real.exp (-(t * lam) + -t * Zw φ n x) :=
          Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left h'.le ht0])
        linarith [Real.exp_pos (-(t * lam) + t * Zw φ n x)]
    · rw [Set.indicator_of_notMem (by exact h)]; exact zero_le'
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left ((mz t).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right (odd_walk hK hδ φ hm hodd b t hb n) _)
    (mul_le_mul_right (odd_walk hK hδ φ hm hodd b (-t) hb n) _)).trans (le_of_eq ?_)
  rw [neg_sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]
  congr 3
  rw [ht]; field_simp; ring

end

end UVLean.Eb
