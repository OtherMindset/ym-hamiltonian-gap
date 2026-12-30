/- Reply 22, job A1(2), part 8: `∫_shell f(q/|q|) dq` in the coordinates `(a, y)`. No `sorry`. -/
import LongTable.S10b7

open MeasureTheory

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

local notation "ℍ" => Quaternion ℝ

theorem nrm_Psi (w : ℍ) (hw : w ∈ Dom) : nrm (Psi w) = expoS (imP w) := by
  apply Subtype.ext
  exact nrmQ_Psi w hw.2.2.1 (by linarith [hw.1])

theorem support_cover (f : S3 → ENNReal)
    (hs : ∀ h, f h ≠ 0 → lieSU2.dist1 h < 1 / 4 ∧ ‖lieSU2.Log h‖ ≤ 1 / 8)
    (q : ℍ) (hq : q ∈ shell) (hf : f (nrm q) ≠ 0) : q ∈ Psi '' Dom ∨ imq q = 0 := by
  have hq0 : q ≠ 0 := by
    intro h; have := hq.1; rw [h, norm_zero] at this; linarith
  obtain ⟨hd, hL⟩ := hs _ hf
  set g := nrm q with hg
  have hd' : ‖S3.val g - 1‖ < 1 / 4 := hd
  have hL' : ‖logq g‖ ≤ 1 / 8 := hL
  have he : expq (logq g) = nrmQ q := by
    have := congrArg S3.val (expoS_log hd')
    exact this
  set y := logq g with hy
  have hyre : y.re = 0 := logq_mem g
  have hq' : q = ‖q‖ • nrmQ q := by
    unfold nrmQ
    rw [if_neg hq0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hq0), one_smul]
  by_cases hy0 : y = 0
  · right
    rw [hy0, expq_zero] at he
    have h2 : q = ‖q‖ • (1 : ℍ) := by
      calc q = ‖q‖ • nrmQ q := hq'
        _ = ‖q‖ • (1 : ℍ) := by rw [← he]
    have h3 : imq q = imq (‖q‖ • (1 : ℍ)) := congrArg imq h2
    rw [h3]
    ext <;> simp [imq]
  · left
    set w : ℍ := ⟨‖q‖, y.imI, y.imJ, y.imK⟩ with hw
    have hyw : imq w = y := by ext <;> simp [imq, hw, hyre]
    have htq : tq w = ‖y‖ ^ 2 := by rw [← norm_imq_sq, hyw]
    have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    refine ⟨w, ⟨hq.1, hq.2, ?_, ?_⟩, ?_⟩
    · rw [htq]; positivity
    · rw [htq]; nlinarith [norm_nonneg y]
    · have ht : 0 < tq w := by rw [htq]; positivity
      rw [Psi_eq w ht, hyw, he]
      exact hq'.symm

end LieSU2
end Lat3
end UVLean
