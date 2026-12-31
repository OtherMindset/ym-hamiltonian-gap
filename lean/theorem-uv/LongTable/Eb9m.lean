/- Job Eb9, part 13: `E4_main` for U(1) and SU(2), with non-vacuity. No `sorry`. -/
import LongTable.Eb9l
import LongTable.TailExists

open UVLean.Lat3

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2

theorem invOK_U1 : InvOK U1 lieU1 := by
  intro _ R w k N _ P c q g hτ hκ0 hκ1 hR hN hw hq hq1
  have hfi : ∀ z : Circle, U1.f z⁻¹ = U1.f z := by
    intro z
    show 2 - 2 * ((z⁻¹ : Circle) : ℂ).re = 2 - 2 * (z : ℂ).re
    rw [Circle.coe_inv_eq_conj, Complex.conj_re]
  exact ⟨cGood_inv c, fun hc => cterm_inv (D := U1) c U1k.kernelFacts_U1 U1_plaq.cont hfi U1_plaqConj
    adMeas_U1 P hτ hκ0 hκ1 hR hN k hw hq hq1 hc⟩

/-- SU(2) is not commutative, so nothing is asked there -/
theorem SU2_noncomm : ¬ ∀ a b : S3, a * b = b * a := by
  intro h
  have mem : ∀ q : Quaternion ℝ, Quaternion.normSq q = 1 →
      q ∈ Metric.sphere (0 : Quaternion ℝ) 1 := by
    intro q hq
    rw [mem_sphere_zero_iff_norm]
    have e := Quaternion.normSq_eq_norm_mul_self q
    rw [hq] at e
    nlinarith [norm_nonneg q]
  have hi : Quaternion.normSq (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = 1 := by
    rw [Quaternion.normSq_def']; norm_num
  have hj : Quaternion.normSq (⟨0, 0, 1, 0⟩ : Quaternion ℝ) = 1 := by
    rw [Quaternion.normSq_def']; norm_num
  have e := congrArg S3.val (h ⟨_, mem _ hi⟩ ⟨_, mem _ hj⟩)
  have e' : (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * ⟨0, 0, 1, 0⟩
      = (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨0, 1, 0, 0⟩ := e
  have k := congrArg (fun q : Quaternion ℝ => q.imK) e'
  simp only [Quaternion.imK_mul] at k
  norm_num at k

theorem invOK_SU2 : InvOK SU2 lieSU2 := fun comm => absurd comm SU2_noncomm

/-- **`E4_main` for U(1)** -/
theorem E4main_U1 : E4main U1 lieU1 U1k.kernelFacts_U1 U1_plaq :=
  e4_generic U1 lieU1 U1k.kernelFacts_U1 U1_plaq U1_plaqConj ⟨0, chart_U1⟩ grp_U1 adMeas_U1
    (le_refl (1 : ℝ)) invOK_U1 eb7_U1.1 eb7_U1.2.1 eb7_U1.2.2.2

/-- **`E4_main` for SU(2)** -/
theorem E4main_SU2 : E4main SU2 lieSU2 SU2k.kernelFacts_SU2 SU2_plaq :=
  e4_generic SU2 lieSU2 SU2k.kernelFacts_SU2 SU2_plaq SU2_plaqConj chart_SU2 grp_SU2 adMeas_SU2
    (show (1 : ℝ) ≤ 2 by norm_num) invOK_SU2 eb7_SU2.1 eb7_SU2.2.1 eb7_SU2.2.2.2

/-- the hypothesis on `p₀` can be met: `p₀ = 1` -/
theorem P0_one : P0 fun _ => (1 : ℝ) :=
  ⟨pl_const 1, Filter.Eventually.of_forall fun _ => le_rfl⟩

/-- the hypotheses on `(l₀, j)` and on the torus can all hold: for any threshold `a₀` there are `j` and
heads of both theories below it -/
theorem E4_hyps_hold (c : ℝ) (hc : 0 < c) (L₀ M₀ : ℕ) (hL : 0 < L₀) (hM : 0 < M₀) (a0 : ℝ)
    (ha : 0 < a0) : ∃ j : ℕ, tau c 1 j < a0 ∧ ∃ (tl : UVLean.Chain.Tail) (hdI hdII : UVLean.Chain.Head tl),
      HeadFor c 1 L₀ M₀ j false hdI ∧ HeadFor c 1 L₀ M₀ j true hdII := by
  obtain ⟨b, hb, h⟩ := tail_exists L₀ M₀ hL hM c hc
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < min a0 b / c from div_pos (lt_min ha hb) hc)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have e : tau c 1 j = c * (1 / 2) ^ j := by
    unfold tau; rw [Real.sqrt_one, div_one, div_pow, one_pow, mul_one_div]
  have lt : tau c 1 j < min a0 b := by
    rw [e]; rw [lt_div_iff₀ hc] at hj; rwa [mul_comm]
  obtain ⟨tl, hI, hII, -, f1, f2, -⟩ := h 1 ⟨le_rfl, by norm_num⟩ j (lt.trans_le (min_le_right _ _))
  exact ⟨j, lt.trans_le (min_le_left _ _), tl, hI, hII, f1, f2⟩

end UVLean.Eb
