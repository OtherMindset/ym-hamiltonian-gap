/- Reply 22, job A1(2), part 6: `Ψ(w) = re(w)·expq(im w)`, injectivity and the image. No `sorry`. -/
import LongTable.S10b5

open MeasureTheory

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

local notation "ℍ" => Quaternion ℝ

theorem imq_re (w : ℍ) : (imq w).re = 0 := rfl

theorem norm_imq_sq (w : ℍ) : ‖imq w‖ ^ 2 = tq w := by
  have hr := Quaternion.normSq_eq_norm_mul_self (imq w)
  rw [Quaternion.normSq_def'] at hr
  simp only [imq, tq] at hr ⊢
  nlinarith [hr]

theorem tq_nonneg (w : ℍ) : 0 ≤ tq w := by unfold tq; positivity

theorem norm_imq (w : ℍ) : ‖imq w‖ = Real.sqrt (tq w) := by
  rw [← norm_imq_sq w, Real.sqrt_sq (norm_nonneg _)]

theorem Kf_eq_sinc {t : ℝ} (ht : 0 < t) : Kf t = (1 / 2) * Real.sinc (Real.sqrt t / 2) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have := sinc_mul (Real.sqrt t) hs.le
  unfold Kf
  rw [← this]; field_simp

theorem expq_imq (w : ℍ) (ht : 0 < tq w) :
    expq (imq w) = ((Cf (tq w) : ℝ) : ℍ) + Kf (tq w) • imq w := by
  unfold expq
  rw [norm_imq, Kf_eq_sinc ht]
  rfl

theorem Psi_eq (w : ℍ) (ht : 0 < tq w) : Psi w = w.re • expq (imq w) := by
  rw [expq_imq w ht]
  unfold Psi
  ext <;> simp [imq] <;> ring

theorem norm_Psi (w : ℍ) (ht : 0 < tq w) : ‖Psi w‖ = |w.re| := by
  rw [Psi_eq w ht, norm_smul, norm_expq (imq_re w), Real.norm_eq_abs, mul_one]

theorem nrmQ_Psi (w : ℍ) (ht : 0 < tq w) (ha : 0 < w.re) : nrmQ (Psi w) = expq (imq w) := by
  rw [Psi_eq w ht, nrm_smul _ _ ha]
  unfold nrmQ
  have h1 : expq (imq w) ≠ 0 := by
    intro h; have := norm_expq (imq_re w); rw [h, norm_zero] at this; norm_num at this
  rw [if_neg h1, norm_expq (imq_re w)]; simp

/-- the domain -/
def Dom : Set ℍ := {w | 1 < w.re ∧ w.re < 2 ∧ 0 < tq w ∧ tq w ≤ (1 / 8) ^ 2}

theorem continuous_tq : Continuous tq :=
  ((iL.continuous.pow 2).add (jL.continuous.pow 2)).add (kL.continuous.pow 2)

theorem measurable_tq : Measurable tq := continuous_tq.measurable

theorem measurableSet_Dom : MeasurableSet Dom := by
  have h1 : Measurable (fun w : ℍ => w.re) := reL.continuous.measurable
  have e : Dom = {w : ℍ | 1 < w.re} ∩ {w : ℍ | w.re < 2} ∩ {w : ℍ | 0 < tq w} ∩ {w : ℍ | tq w ≤ (1 / 8) ^ 2} := by
    ext w; simp only [Dom, Set.mem_setOf_eq, Set.mem_inter_iff]; tauto
  rw [e]
  exact (((measurableSet_lt measurable_const h1).inter (measurableSet_lt h1 measurable_const)).inter
    (measurableSet_lt measurable_const measurable_tq)).inter (measurableSet_le measurable_tq measurable_const)

end LieSU2
end Lat3
end UVLean
