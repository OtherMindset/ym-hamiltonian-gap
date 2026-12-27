/- Section 7, job A1: `LieEst lieSU2`.  No `sorry`. -/
import LongTable.S7a2

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open SU2k LieSU2

theorem norm_im_le (q : Quaternion ℝ) : ‖q.im‖ ≤ ‖q‖ := by
  have h1 := Quaternion.normSq_eq_norm_mul_self q
  have h2 := Quaternion.normSq_eq_norm_mul_self q.im
  rw [Quaternion.normSq_def'] at h1 h2
  have e0 : q.im.re = 0 := by simp
  have e1 : q.im.imI = q.imI := by simp
  have e2 : q.im.imJ = q.imJ := by simp
  have e3 : q.im.imK = q.imK := by simp
  rw [e0, e1, e2, e3] at h2
  by_contra h
  push Not at h
  nlinarith [norm_nonneg q, norm_nonneg q.im, sq_nonneg q.re]

theorem norm_val (g : S3) : ‖S3.val g‖ = 1 := by
  have := normSq_val g
  have h := Quaternion.normSq_eq_norm_mul_self (S3.val g)
  rw [Quaternion.normSq_def'] at h
  have h0 : 0 ≤ ‖S3.val g‖ := norm_nonneg _
  nlinarith

/-- `‖log g - 2 im g‖ ≤ 3 s³` -/
theorem logq_sub_im {g : S3} {s : ℝ} (hs : s ≤ 1 / 100) (hd : ‖S3.val g - 1‖ ≤ s) :
    ‖logq g - (2 : ℝ) • (S3.val g).im‖ ≤ 3 * s ^ 3 := by
  have hs0 : 0 ≤ s := le_trans (norm_nonneg _) hd
  have hg : ‖S3.val g - 1‖ < 1 / 4 := by linarith
  have hl := log_le_dist lieSU2 (g := g) hg
  have hlog : ‖logq g‖ = 2 * Real.arccos (S3.val g).re := norm_logq hg
  set φ := Real.arccos (S3.val g).re with hφ
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
  have hρ : lieSU2.ρ = 2 := rfl
  have hl' : ‖logq g‖ ≤ Real.pi / 2 * 2 * ‖S3.val g - 1‖ := hl
  have hφs : φ ≤ 2 * s := by
    have := Real.pi_le_four
    have h0 : 0 ≤ ‖S3.val g - 1‖ := norm_nonneg _
    nlinarith
  have hφ1 : φ ≤ 1 := by linarith
  by_cases hv : (S3.val g).im = 0
  · have : logq g = 0 := by unfold logq; simp [hv]
    rw [this, hv]; simp; positivity
  · have hn : 0 < ‖(S3.val g).im‖ := norm_pos_iff.2 hv
    have hre := re_abs_le g
    have hcos : Real.cos φ = (S3.val g).re := Real.cos_arccos (abs_le.1 hre).1 (abs_le.1 hre).2
    have him : ‖(S3.val g).im‖ = Real.sin φ := by
      have h := im_sq g
      have hs0 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (Real.arccos_le_pi _)
      have : Real.sin φ ^ 2 = 1 - (S3.val g).re ^ 2 := by
        rw [← hcos]; nlinarith [Real.sin_sq_add_cos_sq φ]
      refine (sq_eq_sq₀ (norm_nonneg _) hs0).1 ?_
      rw [h, this]
    have hφpos : 0 < φ := by
      by_contra h0
      have : φ = 0 := le_antisymm (not_lt.1 h0) hφ0
      rw [this, Real.sin_zero] at him
      linarith
    have e : logq g - (2 : ℝ) • (S3.val g).im = (2 * (φ / ‖(S3.val g).im‖) - 2) • (S3.val g).im := by
      unfold logq; rw [sub_smul]
    rw [e, norm_smul, Real.norm_eq_abs]
    have h1 : (2 * (φ / ‖(S3.val g).im‖) - 2) * ‖(S3.val g).im‖ = 2 * (φ - Real.sin φ) := by
      rw [him]; have : Real.sin φ ≠ 0 := by rw [← him]; exact hn.ne'
      field_simp
    have hsin_le : Real.sin φ ≤ φ := Real.sin_le hφ0
    have hsin_lt := Real.sin_gt_sub_cube hφpos
    have hnn : 0 ≤ 2 * (φ / ‖(S3.val g).im‖) - 2 := by
      rw [him]
      have : 1 ≤ φ / Real.sin φ := by rw [le_div_iff₀ (by rw [← him]; exact hn)]; linarith
      linarith
    rw [abs_of_nonneg hnn, h1]
    have hs0 : 0 ≤ s := le_trans (norm_nonneg _) hd
    have : φ ^ 3 ≤ (2 * s) ^ 3 := pow_le_pow_left₀ hφ0 hφs 3
    nlinarith

theorem su2_dist_mul (g h : S3) : ‖S3.val (g * h) - 1‖ ≤ ‖S3.val g - 1‖ + ‖S3.val h - 1‖ := by
  have e : S3.val (g * h) - 1 = S3.val g * (S3.val h - 1) + (S3.val g - 1) := by
    rw [val_mul]; noncomm_ring
  rw [e]
  calc _ ≤ ‖S3.val g * (S3.val h - 1)‖ + ‖S3.val g - 1‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, norm_val, one_mul, add_comm]

theorem su2_ad_sub (g : S3) (v : P) : ‖cj g (v : Quaternion ℝ) - (v : Quaternion ℝ)‖ ≤ 2 * ‖S3.val g - 1‖ * ‖(v : Quaternion ℝ)‖ := by
  have e : cj g (v : Quaternion ℝ) - (v : Quaternion ℝ) =
      ((S3.val g - 1) * (v : Quaternion ℝ) - (v : Quaternion ℝ) * (S3.val g - 1)) * star (S3.val g) := by
    unfold cj
    have := mul_star_val g
    calc S3.val g * (v : Quaternion ℝ) * star (S3.val g) - (v : Quaternion ℝ)
        = S3.val g * (v : Quaternion ℝ) * star (S3.val g) - (v : Quaternion ℝ) * (S3.val g * star (S3.val g)) := by
          rw [this, mul_one]
      _ = _ := by noncomm_ring
  rw [e, norm_mul, norm_star, norm_val, mul_one]
  calc ‖(S3.val g - 1) * (v : Quaternion ℝ) - (v : Quaternion ℝ) * (S3.val g - 1)‖
      ≤ ‖(S3.val g - 1) * (v : Quaternion ℝ)‖ + ‖(v : Quaternion ℝ) * (S3.val g - 1)‖ := norm_sub_le _ _
    _ = 2 * ‖S3.val g - 1‖ * ‖(v : Quaternion ℝ)‖ := by rw [norm_mul, norm_mul]; ring

theorem su2_log_sum6 (g₁ g₂ g₃ g₄ g₅ g₆ : S3) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 100)
    (h₁ : ‖S3.val g₁ - 1‖ ≤ s) (h₂ : ‖S3.val g₂ - 1‖ ≤ s) (h₃ : ‖S3.val g₃ - 1‖ ≤ s)
    (h₄ : ‖S3.val g₄ - 1‖ ≤ s) (h₅ : ‖S3.val g₅ - 1‖ ≤ s) (h₆ : ‖S3.val g₆ - 1‖ ≤ s)
    (hp : g₁ * g₂ * g₃ * g₄ * g₅ * g₆ = 1) :
    ‖logq g₁ + logq g₂ + logq g₃ + logq g₄ + logq g₅ + logq g₆‖ ≤ 33 * s ^ 2 := by
  have hl : ∀ x ∈ [S3.val g₁ - 1, S3.val g₂ - 1, S3.val g₃ - 1, S3.val g₄ - 1, S3.val g₅ - 1,
      S3.val g₆ - 1], ‖x‖ ≤ s := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hP := (prod_one_add (R := Quaternion ℝ) s hs0 _ hl).2
  have hprod : (([S3.val g₁ - 1, S3.val g₂ - 1, S3.val g₃ - 1, S3.val g₄ - 1, S3.val g₅ - 1,
      S3.val g₆ - 1].map (fun a => 1 + a)).prod) = 1 := by
    have := congrArg S3.val hp
    simp only [val_mul, val_one] at this
    simpa [add_sub_cancel, mul_assoc] using this
  rw [hprod] at hP
  simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hP
  obtain ⟨T, hT⟩ : ∃ T : Quaternion ℝ, T = (S3.val g₁ - 1) + ((S3.val g₂ - 1) + ((S3.val g₃ - 1) + ((S3.val g₄ - 1) +
      ((S3.val g₅ - 1) + ((S3.val g₆ - 1) + 0))))) := ⟨_, rfl⟩
  rw [← hT] at hP
  have hT1 : ‖T‖ ≤ 16 * s ^ 2 := by
    have e : ‖(1 : Quaternion ℝ) - 1 - T‖ = ‖T‖ := by simp [norm_neg]
    rw [e] at hP
    refine hP.trans ?_
    norm_num
    nlinarith [pow_nonneg hs0 3, pow_nonneg hs0 4, pow_nonneg hs0 5, pow_nonneg hs0 6, sq_nonneg s]
  have hsub : ∀ g : S3, ‖S3.val g - 1‖ ≤ s → ‖logq g - (2 : ℝ) • (S3.val g).im‖ ≤ 3 * s ^ 3 :=
    fun g hg => logq_sub_im hs hg
  have hsum : logq g₁ + logq g₂ + logq g₃ + logq g₄ + logq g₅ + logq g₆ =
      (2:ℝ) • T.im + ((logq g₁ - (2:ℝ) • (S3.val g₁).im) + (logq g₂ - (2:ℝ) • (S3.val g₂).im) +
        (logq g₃ - (2:ℝ) • (S3.val g₃).im) + (logq g₄ - (2:ℝ) • (S3.val g₄).im) +
        (logq g₅ - (2:ℝ) • (S3.val g₅).im) + (logq g₆ - (2:ℝ) • (S3.val g₆).im)) := by
    have : T.im = (S3.val g₁).im + (S3.val g₂).im + (S3.val g₃).im + (S3.val g₄).im + (S3.val g₅).im +
        (S3.val g₆).im := by
      rw [hT]; simp only [Quaternion.im_add, Quaternion.im_sub, add_zero, Quaternion.im_one, sub_zero]; abel
    rw [this]; simp only [smul_add]; abel
  rw [hsum]
  have hs3 : s ^ 3 ≤ s ^ 2 / 100 := by nlinarith [sq_nonneg s]
  calc _ ≤ ‖(2:ℝ) • T.im‖ + ‖(logq g₁ - (2:ℝ) • (S3.val g₁).im) + (logq g₂ - (2:ℝ) • (S3.val g₂).im) +
        (logq g₃ - (2:ℝ) • (S3.val g₃).im) + (logq g₄ - (2:ℝ) • (S3.val g₄).im) +
        (logq g₅ - (2:ℝ) • (S3.val g₅).im) + (logq g₆ - (2:ℝ) • (S3.val g₆).im)‖ := norm_add_le _ _
    _ ≤ 2 * (16 * s ^ 2) + 6 * (3 * s ^ 3) := by
        refine add_le_add ?_ ?_
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          have := norm_im_le T
          nlinarith
        · calc _ ≤ ‖logq g₁ - (2:ℝ) • (S3.val g₁).im‖ + ‖logq g₂ - (2:ℝ) • (S3.val g₂).im‖ +
              ‖logq g₃ - (2:ℝ) • (S3.val g₃).im‖ + ‖logq g₄ - (2:ℝ) • (S3.val g₄).im‖ +
              ‖logq g₅ - (2:ℝ) • (S3.val g₅).im‖ + ‖logq g₆ - (2:ℝ) • (S3.val g₆).im‖ := by
                refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
                refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
                refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
                refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
                exact norm_add_le _ _
            _ ≤ _ := by
                have := hsub g₁ h₁; have := hsub g₂ h₂; have := hsub g₃ h₃
                have := hsub g₄ h₄; have := hsub g₅ h₅; have := hsub g₆ h₆
                linarith
    _ ≤ 33 * s ^ 2 := by nlinarith

end Lat3
end UVLean
