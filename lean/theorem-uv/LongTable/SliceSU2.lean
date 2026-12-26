/- Slice independence, part 6: `SliceData SU2`. -/
import LongTable.SliceGeneric
import LongTable.SU2Pos

open MeasureTheory TopologicalSpace Set Filter Topology Polynomial.Chebyshev

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SU2k

/-- The inclusion `S3 →* ℍ`. -/
noncomputable def emb : S3 →* Quaternion ℝ where
  toFun g := S3.val g
  map_one' := rfl
  map_mul' := fun _ _ => rfl

theorem re_sq_le (q : Quaternion ℝ) : q.re ^ 2 ≤ ‖q‖ ^ 2 := by
  have h := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def'] at h
  nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

theorem re_sub_le (x y : Quaternion ℝ) : |x.re - y.re| ≤ ‖x - y‖ := by
  have h := re_sq_le (x - y)
  have e : (x - y).re = x.re - y.re := by simp
  rw [e] at h
  exact abs_le_of_sq_le_sq' (by simpa using h) (norm_nonneg _) |> fun h' => abs_le.2 h'

theorem sq_norm_sub_one (x : Quaternion ℝ) : ‖x - 1‖ ^ 2 = ‖x‖ ^ 2 - 2 * x.re + 1 := by
  have h1 := Quaternion.normSq_eq_norm_mul_self (x - 1)
  have h2 := Quaternion.normSq_eq_norm_mul_self x
  rw [Quaternion.normSq_def'] at h1 h2
  have e0 : (x - 1).re = x.re - 1 := by simp
  have e1 : (x - 1).imI = x.imI := by simp
  have e2 : (x - 1).imJ = x.imJ := by simp
  have e3 : (x - 1).imK = x.imK := by simp
  rw [e0, e1, e2, e3] at h1
  nlinarith

theorem chi_zero (g : S3) : chi 0 g = 1 := by simp [chi, Un]

theorem chi_one (g : S3) : chi 1 g = 2 * (S3.val g).re := by simp [chi, Un]

theorem abs_re_le (g : S3) : |(S3.val g).re| ≤ 1 := by
  have h := re_sq_le (S3.val g)
  rw [S3.norm_val] at h
  exact abs_le.2 (abs_le_of_sq_le_sq' (by simpa using h) zero_le_one)

theorem f_eq (g : S3) : SU2.f g = 2 * chi 0 g - chi 1 g := by
  rw [chi_zero, chi_one]; unfold SU2; ring

theorem int_p_f {t : ℝ} (ht : 0 < t) :
    ∫ g : S3, SU2.p t g * SU2.f g ∂(haarP S3) = 2 - 2 * Real.exp (-(3 * t / 8)) := by
  have e1 : ∀ g : S3, SU2.p t g * SU2.f g = ∑' n : ℕ, acoef t n * chi n g * SU2.f g := by
    intro g
    rw [SU2_p_eq, ← tsum_mul_right]
  simp_rw [e1]
  have hf : Continuous SU2.f := by
    unfold SU2
    exact continuous_const.sub (continuous_const.mul (Quaternion.continuous_re.comp S3.continuous_val))
  have hb : ∀ g : S3, |SU2.f g| ≤ 4 := by
    intro g; have := abs_re_le g
    unfold SU2; rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  rw [int_tsum (F := fun n g => acoef t n * chi n g * SU2.f g)
    (fun n => (cont_term t n).mul hf) ((summable_umaj ht).mul_right 4)
    (fun n g => by
      rw [abs_mul]
      exact mul_le_mul (abs_term_le t n g) (hb g) (abs_nonneg _) ((abs_nonneg _).trans (abs_term_le t n g)))]
  have hn : ∀ n : ℕ, ∫ g, acoef t n * chi n g * SU2.f g ∂(haarP S3) =
      acoef t n * (2 * (if n = 0 then 1 else 0) - (if n = 1 then 1 else 0)) := by
    intro n
    have : ∀ g : S3, acoef t n * chi n g * SU2.f g =
        acoef t n * (2 * (chi n g * chi 0 g) - chi n g * chi 1 g) := by
      intro g; rw [f_eq]; ring
    simp_rw [this]
    rw [integral_const_mul]
    congr 1
    have i0 : Integrable (fun g => chi n g * chi 0 g) (haarP S3) :=
      ((cont_chi n).mul (cont_chi 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have i1 : Integrable (fun g => chi n g * chi 1 g) (haarP S3) :=
      ((cont_chi n).mul (cont_chi 1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (i0.const_mul 2) i1, integral_const_mul, J, J]
  simp_rw [hn]
  rw [tsum_eq_sum (s := {0, 1})]
  · simp [acoef]
    rw [show -(t * ((1 + 1) ^ 2 - 1)) / 8 = -(3 * t / 8) by ring]; ring
  · intro n hn0
    simp at hn0
    simp [hn0.1, hn0.2]

theorem sq_bound {t : ℝ} (ht : 0 < t) : ∫ g : S3, SU2.p t g * SU2.f g ∂(haarP S3) ≤ t := by
  rw [int_p_f ht]
  have := Real.add_one_le_exp (-(3 * t / 8))
  linarith

end SU2k

/-- `SliceData SU2`. -/
noncomputable def sliceSU2 : SliceData SU2 :=
  sliceOfEmbed SU2 SU2k.kernelFacts_SU2 SU2k.emb S3.continuous_val
    (fun g => S3.norm_val g) (fun q : Quaternion ℝ => q.re) SU2k.re_sub_le
    (fun g => rfl) (by simp) SU2k.sq_norm_sub_one
    (fun t ht => SU2k.sq_bound ht)

end UVLean
