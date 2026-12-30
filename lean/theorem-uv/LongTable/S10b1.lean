/- Reply 22, job A1(2), part 1: the Haar measure of `SU(2)` as a shell average. No `sorry`. -/
import Mathlib
import LongTable.LieSU2
import LongTable.HaarTwoSided

open MeasureTheory

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

local notation "ℍ" => Quaternion ℝ

/-- the shell `1 < |q| < 2` -/
def shell : Set ℍ := {q | 1 < ‖q‖ ∧ ‖q‖ < 2}

theorem measurableSet_shell : MeasurableSet shell :=
  (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)

open Classical in
noncomputable def nrmQ (q : ℍ) : ℍ := if q = 0 then 1 else ‖q‖⁻¹ • q

open Classical in
theorem norm_nrmQ (q : ℍ) : ‖nrmQ q‖ = 1 := by
  unfold nrmQ
  by_cases h : q = 0
  · simp [h]
  · rw [if_neg h, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 h)

noncomputable def nrm (q : ℍ) : S3 := mkS3 (nrmQ q) (norm_nrmQ q)

open Classical in
theorem measurable_nrmQ : Measurable nrmQ := by
  unfold nrmQ
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (measurable_norm.inv).smul measurable_id

theorem measurable_nrm : Measurable nrm := by
  refine measurable_of_isOpen fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  exact measurable_nrmQ hV.measurableSet

open Classical in
theorem nrm_smul (q : ℍ) (s : ℝ) (hs : 0 < s) : nrmQ (s • q) = nrmQ q := by
  unfold nrmQ
  by_cases h : q = 0
  · simp [h]
  · have h2 : s • q ≠ 0 := smul_ne_zero hs.ne' h
    rw [if_neg h, if_neg h2, norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul]
    congr 1
    field_simp [norm_ne_zero_iff.2 h]

/-- the unnormalised measure -/
noncomputable def nuS : Measure S3 := Measure.map nrm (volume.restrict shell)

/-- left multiplication by a unit quaternion is a linear isometry -/
noncomputable def lmul (g : S3) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun q := S3.val g * q
  map_add' a b := mul_add _ _ _
  map_smul' c a := by simp
  invFun q := star (S3.val g) * q
  left_inv q := by simp only [← mul_assoc, star_mul_val, one_mul]
  right_inv q := by simp only [← mul_assoc, mul_star_val, one_mul]
  norm_map' q := by simp [norm_mul, S3.norm_val]

theorem lmul_apply (g : S3) (q : ℍ) : lmul g q = S3.val g * q := rfl

open Classical in
theorem nrmQ_mul (g : S3) (q : ℍ) (hq : q ≠ 0) : nrmQ (S3.val g * q) = S3.val g * nrmQ q := by
  unfold nrmQ
  have hn : ‖S3.val g * q‖ = ‖q‖ := by simp [norm_mul, S3.norm_val]
  by_cases h : q = 0
  · exact absurd h hq
  · have h2 : S3.val g * q ≠ 0 := by
      intro h0; apply h
      have := congrArg (fun x => star (S3.val g) * x) h0
      simpa [← mul_assoc, star_mul_val] using this
    rw [if_neg h, if_neg h2, hn, mul_smul_comm]

theorem nrm_mul (g : S3) (q : ℍ) (hq : q ≠ 0) : nrm (S3.val g * q) = g * nrm q := by
  apply Subtype.ext
  exact nrmQ_mul g q hq

theorem shell_inv (g : S3) : lmul g ⁻¹' shell = shell := by
  ext q
  simp [shell, lmul_apply, norm_mul, S3.norm_val]

theorem nuS_leftInv : Measure.IsMulLeftInvariant nuS := by
  refine ⟨fun g => ?_⟩
  have hm : Measurable (fun x : S3 => g * x) := measurable_const_mul g
  have hL : Measurable (lmul g) := (lmul g).continuous.measurable
  unfold nuS
  rw [Measure.map_map hm measurable_nrm]
  have e : ((fun x : S3 => g * x) ∘ nrm) =ᵐ[volume.restrict shell] (nrm ∘ (lmul g)) := by
    refine (ae_restrict_iff' measurableSet_shell).2 (Filter.Eventually.of_forall fun q hq => ?_)
    have : q ≠ 0 := by
      intro h; have := hq.1; rw [h, norm_zero] at this; linarith
    simp [Function.comp, lmul_apply, nrm_mul g q this]
  rw [Measure.map_congr e, ← Measure.map_map measurable_nrm hL]
  congr 1
  have hmp : MeasurePreserving (lmul g) volume volume := (lmul g).measurePreserving
  have := hmp.restrict_preimage_emb (lmul g).toHomeomorph.measurableEmbedding shell
  rw [shell_inv] at this
  exact this.map_eq

end LieSU2
end Lat3
end UVLean
