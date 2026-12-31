/- Session C, job C7: the numerical hypotheses of `noise_small` / `event_one` can all hold. No `sorry`. -/
import LongTable.Rp25

open Filter Topology

namespace UVLean.Rp

theorem noise_hyps_hold (K : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ (s : Fin 3 → ℝ) (g q : ℝ), (1 : ℝ) ≤ a ^ (-4 : ℤ) ∧ 0 < g ∧ 0 ≤ q ∧
      (∀ μ, 0 < s μ) ∧ (∀ μ, s μ * g ^ 2 ≤ a ^ c) ∧
      (∀ μ, 16 * ((K : ℝ) + 5) * s μ * Real.log (1 / a) ≤ q ^ 2) := by
  have h4 : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [h4, self_mem_nhdsWithin] with a a1 (a0 : 0 < a)
  have p0 : 0 < a ^ c := Real.rpow_pos_of_pos a0 _
  have p1 : a ^ c ≤ 1 := Real.rpow_le_one a0.le a1.le hc.le
  have l0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ a0]; linarith)
  refine ⟨fun _ => 1, a ^ c, Real.sqrt (16 * ((K : ℝ) + 5) * Real.log (1 / a)), ?_, p0,
    Real.sqrt_nonneg _, fun _ => one_pos, fun _ => ?_, fun _ => ?_⟩
  · rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact one_le_inv_iff₀.2 ⟨pow_pos a0 _, pow_le_one₀ a0.le a1.le⟩
  · rw [one_mul, sq]
    exact (mul_le_mul_of_nonneg_left p1 p0.le).trans_eq (mul_one _)
  · rw [Real.sq_sqrt (mul_nonneg (by positivity) l0), mul_one]

end UVLean.Rp
