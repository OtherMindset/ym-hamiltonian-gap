/- Section 7, job C (part 12): three further facts about `U(1)` and `SU(2)` that Lemma C uses:
   `ρ ≥ 1`, joint continuity of `Ad`, and `Ad` trivial when the group is commutative.  No `sorry`. -/
import LongTable.S7a4
import LongTable.SU2Moments

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open SU2k LieSU2

structure LieEst2 {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (Lg : LieData G) : Prop where
  ρ_ge : 1 ≤ Lg.ρ
  Ad_cont : Continuous fun p : G × Lg.𝔤 => Lg.Ad p.1 p.2
  Ad_comm : (∀ a b : G, a * b = b * a) → ∀ g v, Lg.Ad g v = v

theorem lieEst2U1 : LieEst2 lieU1 where
  ρ_ge := le_of_eq rfl
  Ad_cont := by
    have : (fun p : Circle × lieU1.𝔤 => lieU1.Ad p.1 p.2) = fun p => p.2 := funext fun p => rfl
    rw [this]; exact continuous_snd
  Ad_comm := fun _ g v => rfl

theorem norm_qi : ‖qi‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self qi
  have : Quaternion.normSq qi = 1 := by simp [qi, Quaternion.normSq_def']
  rw [this] at h
  nlinarith [norm_nonneg qi]

theorem norm_qj : ‖qj‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self qj
  have : Quaternion.normSq qj = 1 := by simp [qj, Quaternion.normSq_def']
  rw [this] at h
  nlinarith [norm_nonneg qj]

theorem S3_noncomm : ¬ ∀ a b : S3, a * b = b * a := by
  intro h
  have h1 := congrArg S3.val (h (mkS3 qi norm_qi) (mkS3 qj norm_qj))
  rw [val_mul, val_mul, val_mkS3, val_mkS3] at h1
  have := congrArg QuaternionAlgebra.imK h1
  simp [qi, qj] at this
  norm_num at this

theorem lieEst2SU2 : LieEst2 lieSU2 where
  ρ_ge := by show (1 : ℝ) ≤ 2; norm_num
  Ad_cont := by
    show Continuous fun p : S3 × P => (⟨cj p.1 p.2, cj_mem p.1 p.2⟩ : P)
    refine Continuous.subtype_mk ?_ _
    unfold cj
    exact ((S3.continuous_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_star.comp (S3.continuous_val.comp continuous_fst))
  Ad_comm := fun hc => absurd hc S3_noncomm

end Lat3
end UVLean
