/- Job Eb2 (bridge): the geodesic distances `Gauss.dist1`, `Gauss.dist2` against the chart of
   `LieData` (whose `dist1` is the chord length `‖g - 1‖`).  No `sorry`. -/
import LongTable.Gauss
import LongTable.LieU1
import LongTable.LieSU2

open UVLean.Lat3

namespace UVLean.Eb

/-! ### `U(1)` -/

theorem u1_dist_eq_norm_Log (g : Circle) (_hg : lieU1.dist1 g < 1 / 4) :
    Gauss.dist1 g = ‖lieU1.Log g‖ := by
  show |Complex.arg (g : ℂ)| = ‖Complex.arg (g : ℂ)‖
  rw [Real.norm_eq_abs]

theorem u1_dist_expo_le (y : lieU1.𝔤) : Gauss.dist1 (lieU1.expo y) ≤ ‖y‖ := by
  change ℝ at y
  show |Complex.arg ((Circle.exp y : Circle) : ℂ)| ≤ ‖y‖
  rw [Real.norm_eq_abs]
  rcases lt_or_ge |y| Real.pi with h | h
  · have h' := abs_lt.1 h
    rw [Circle.arg_exp h'.1 h'.2.le]
  · exact (Complex.abs_arg_le_pi _).trans h

theorem u1_chord_le_dist (g : Circle) : lieU1.dist1 g ≤ Gauss.dist1 g := by
  show ‖(g : ℂ) - 1‖ ≤ |Complex.arg (g : ℂ)|
  have e : Complex.exp (Complex.arg (g : ℂ) * Complex.I) = (g : ℂ) := by
    rw [← Circle.coe_exp, Circle.exp_arg]
  have h := Lat3.LieU1.norm_sub_one (Complex.arg (g : ℂ)) (Complex.abs_arg_le_pi _)
  rw [e] at h
  rw [h]
  have := Real.sin_le (show (0 : ℝ) ≤ |Complex.arg (g : ℂ)| / 2 by positivity)
  linarith

/-! ### `SU(2)` -/

theorem su2_dist_eq_norm_Log (g : S3) (hg : lieSU2.dist1 g < 1 / 4) :
    Gauss.dist2 g = ‖lieSU2.Log g‖ := by
  change ‖S3.val g - 1‖ < 1 / 4 at hg
  show 2 * Real.arccos (S3.val g).re = ‖LieSU2.logq g‖
  rw [LieSU2.norm_logq hg]

theorem su2_dist_expo_le (y : lieSU2.𝔤) : Gauss.dist2 (lieSU2.expo y) ≤ ‖y‖ := by
  change LieSU2.P at y
  show 2 * Real.arccos (LieSU2.expq (y : Quaternion ℝ)).re ≤ ‖y‖
  have hy : (y : Quaternion ℝ).re = 0 := y.2
  have hre : (LieSU2.expq (y : Quaternion ℝ)).re = Real.cos (‖y‖ / 2) := by
    simp [LieSU2.expq, hy]
  rw [hre]
  have h0 : 0 ≤ ‖y‖ / 2 := by positivity
  rcases le_or_gt (‖y‖ / 2) Real.pi with h | h
  · rw [Real.arccos_cos h0 h]; linarith
  · linarith [Real.arccos_le_pi (Real.cos (‖y‖ / 2))]

theorem su2_chord_le_dist (g : S3) : lieSU2.dist1 g ≤ Gauss.dist2 g := by
  show ‖S3.val g - 1‖ ≤ 2 * Real.arccos (S3.val g).re
  have hab := abs_le.1 (LieSU2.re_abs_le g)
  set x := Real.arccos (S3.val g).re with hx
  have hx0 : 0 ≤ x := Real.arccos_nonneg _
  have hcos : Real.cos x = (S3.val g).re := Real.cos_arccos hab.1 hab.2
  have h1 := LieSU2.dist_sq g
  have h2 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h3 : ‖S3.val g - 1‖ ^ 2 ≤ x ^ 2 := by rw [h1, ← hcos]; linarith
  have h4 := (abs_le_of_sq_le_sq' h3 hx0).2
  linarith

/-- the hypothesis in the first statement cannot be dropped: at `g = -1` the chart is `0` -/
theorem su2_dist_ne_at_neg_one :
    ∃ g : S3, Gauss.dist2 g = 2 * Real.pi ∧ lieSU2.Log g = 0 := by
  refine ⟨LieSU2.mkS3 (-1) (by simp), ?_, ?_⟩
  · show 2 * Real.arccos (-1 : Quaternion ℝ).re = 2 * Real.pi
    simp [Real.arccos_neg_one]
  · refine Subtype.ext ?_
    show LieSU2.logq (LieSU2.mkS3 (-1) _) = 0
    unfold LieSU2.logq
    have : (S3.val (LieSU2.mkS3 (-1) (by simp))).im = 0 := by
      rw [LieSU2.val_mkS3]; ext <;> simp
    rw [this, smul_zero]

end UVLean.Eb
