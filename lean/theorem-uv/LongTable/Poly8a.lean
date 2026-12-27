/- Helpers on `IsPolylog` and asymptotics as `a → 0⁺` (theorem 8a). -/
import LongTable.Module8Stmts2

open Filter Topology Set Asymptotics

namespace UVLean
open UVLean.Stmt
namespace Poly
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `(log (1/a))^d ≤ a^(-t)` eventually, for `t > 0`. -/
theorem logpow_le (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), (Real.log (1 / a)) ^ d ≤ a ^ (-t) := by
  have h := isLittleO_abs_log_rpow_rpow_nhdsGT_zero (d : ℝ) (neg_lt_zero.2 ht)
  have h2 := h.def zero_lt_one
  filter_upwards [h2, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha hapos
  have hl : Real.log (1 / a) = |Real.log a| := by
    rw [one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos hapos.1.le hapos.2.le)]
  have hlpos : 0 ≤ Real.log (1 / a) := by
    rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hapos.1.le hapos.2.le]
  rw [hl] at hlpos ⊢
  have e1 : |Real.log a| ^ d = |Real.log a| ^ (d : ℝ) := (Real.rpow_natCast _ _).symm
  rw [e1]
  have : ‖|Real.log a| ^ (d : ℝ)‖ ≤ 1 * ‖a ^ (-t)‖ := ha
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlpos _), Real.norm_of_nonneg (Real.rpow_nonneg hapos.1.le _)] at this
  linarith

/-- bound of `IsPolylog` as an eventual bound by a power of `a`. -/
theorem polylog_le {f : ℝ → ℝ} (hf : IsPolylog f) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), |f a| ≤ a ^ (-t) := by
  obtain ⟨d, hd⟩ := hf
  filter_upwards [hd, logpow_le d ht] with a h1 h2 using h1.trans h2

/-- from an eventual statement to an explicit `a₀`. -/
theorem exists_a0 {p : ℝ → Prop} (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), p a) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 < a → a < a₀ → p a := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε, hε, fun a ha0 ha => hh ?_ ha0⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ha0]; exact ha

theorem polylog_exists_a0 {f : ℝ → ℝ} (hf : IsPolylog f) {t : ℝ} (ht : 0 < t) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 < a → a < a₀ → |f a| ≤ a ^ (-t) :=
  exists_a0 (polylog_le hf ht)

end Poly
end UVLean
