/- Bounds for the SU(2) heat kernel series: `|U_n(x)| ≤ n+1` on `[-1,1]`, and summability. -/
import LongTable.SU2Char

open MeasureTheory Set Filter Topology Polynomial.Chebyshev

namespace UVLean
namespace SU2k

theorem abs_sin_mul_le (k : ℕ) (θ : ℝ) (hs : 0 ≤ Real.sin θ) :
    |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * Real.sin θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
        Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ := by
      rw [← Real.sin_add]; congr 1; push_cast; ring
    rw [e]
    calc |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((k : ℝ) * θ) * Real.cos θ| + |Real.cos ((k : ℝ) * θ) * Real.sin θ| := abs_add_le _ _
      _ ≤ (k : ℝ) * Real.sin θ + Real.sin θ := by
          have h1 : |Real.sin ((k : ℝ) * θ) * Real.cos θ| ≤ (k : ℝ) * Real.sin θ := by
            rw [abs_mul]
            calc |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| ≤ |Real.sin ((k : ℝ) * θ)| * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
              _ ≤ _ := by rw [mul_one]; exact ih
          have h2 : |Real.cos ((k : ℝ) * θ) * Real.sin θ| ≤ Real.sin θ := by
            rw [abs_mul, abs_of_nonneg hs]
            calc |Real.cos ((k : ℝ) * θ)| * Real.sin θ ≤ 1 * Real.sin θ :=
                  mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hs
              _ = _ := one_mul _
          linarith
      _ = ((k + 1 : ℕ) : ℝ) * Real.sin θ := by push_cast; ring

theorem abs_Un_le (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) : |Un n x| ≤ (n : ℝ) + 1 := by
  rcases abs_le.1 hx with ⟨hl, hu⟩
  rcases hl.eq_or_lt with hl' | hl'
  · -- x = -1
    have : x = -1 := hl'.symm
    rw [this, show (-1 : ℝ) = -(1 : ℝ) by ring, Un_neg, Un_one, abs_mul]
    simp [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  rcases hu.eq_or_lt with hu' | hu'
  · rw [hu', Un_one]; rw [abs_of_pos (by positivity)]
  · have hθ0 : 0 < Real.arccos x := Real.arccos_pos.2 hu'
    have hθ1 : Real.arccos x < Real.pi := Real.arccos_lt_pi.2 hl'
    have hs : 0 < Real.sin (Real.arccos x) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
    have hc : Real.cos (Real.arccos x) = x := Real.cos_arccos hl hu
    have h := Un_cos n (Real.arccos x)
    rw [hc] at h
    have h2 := abs_sin_mul_le (n + 1) (Real.arccos x) hs.le
    push_cast at h2
    rw [← h, abs_mul, abs_of_pos hs] at h2
    exact le_of_mul_le_mul_right h2 hs

theorem abs_chi_le (n : ℕ) (g : S3) : |chi n g| ≤ (n : ℝ) + 1 :=
  abs_Un_le n _ (by have := SU2_re_bound g; exact this)

end SU2k
end UVLean

#print axioms UVLean.SU2k.abs_chi_le
