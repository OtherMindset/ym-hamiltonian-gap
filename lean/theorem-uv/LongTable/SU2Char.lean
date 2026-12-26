/- Orthogonality of the characters `χ_n = U_{n-1}(Re g)` on SU(2), and convolution. -/
import LongTable.SU2CG

open MeasureTheory TopologicalSpace Set Filter Topology Polynomial.Chebyshev

namespace UVLean
namespace SU2k

/-- The character `χ_{n+1}` (index shifted by one). -/
noncomputable def chi (n : ℕ) (g : S3) : ℝ := Un n (S3.val g).re

theorem cont_chi (n : ℕ) : Continuous (chi n) :=
  (U ℝ (n : ℤ)).continuous.comp (Quaternion.continuous_re.comp S3.continuous_val)

theorem Un_zero_zero : Un 0 0 = 1 := by simp [Un]
theorem Un_one_zero : Un 1 0 = 0 := by simp [Un]

theorem Un_add_two_zero (k : ℕ) : Un (k + 2) 0 = - Un k 0 := by
  unfold Un
  have := U_add_two (R := ℝ) (k : ℤ)
  have e : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
  rw [e, this]; simp

theorem Un_zero_abs (k : ℕ) : |Un k 0| ≤ 1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Un_zero_zero]
  | one => simp [Un_one_zero]
  | more k ih1 ih2 => rw [Un_add_two_zero]; simpa using ih1

theorem integrable_chi (n : ℕ) : Integrable (chi n) (haarP S3) :=
  (cont_chi n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `∫ χ_{k+1} = 0` for `k ≥ 1`. -/
theorem I_pos (k : ℕ) (hk : 1 ≤ k) : ∫ g, chi k g ∂(haarP S3) = 0 := by
  set I := ∫ g, chi k g ∂(haarP S3) with hI
  set b : S3 := sj with hb
  have hbre : (S3.val b).re = 0 := by simp [hb, sj, S3.val, qj]
  -- the double integral
  have hcont : Continuous (fun p : S3 × S3 => chi k (p.1 * p.2 * b * p.2⁻¹)) := by
    apply (cont_chi k).comp
    exact ((continuous_fst.mul continuous_snd).mul continuous_const).mul continuous_snd.inv
  have hint : Integrable (fun p : S3 × S3 => chi k (p.1 * p.2 * b * p.2⁻¹)) ((haarP S3).prod (haarP S3)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : ∫ a, ∫ h, chi k (a * h * b * h⁻¹) ∂(haarP S3) ∂(haarP S3) =
      I * (Un k 0 / ((k : ℝ) + 1)) := by
    have : ∀ a : S3, ∫ h, chi k (a * h * b * h⁻¹) ∂(haarP S3) = chi k a * (Un k 0 / ((k : ℝ) + 1)) := by
      intro a
      have := product k a b
      rw [hbre] at this
      unfold chi
      rw [this]; ring
    simp_rw [this]
    rw [integral_mul_const]
  have e2 : ∫ a, ∫ h, chi k (a * h * b * h⁻¹) ∂(haarP S3) ∂(haarP S3) = I := by
    rw [integral_integral_swap hint]
    have : ∀ h : S3, ∫ a, chi k (a * h * b * h⁻¹) ∂(haarP S3) = I := by
      intro h
      have := integral_mul_right_eq_self (μ := haarP S3) (chi k) (h * b * h⁻¹)
      simp only [mul_assoc] at this ⊢
      exact this
    simp_rw [this]
    simp
  have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hb1 : |Un k 0 / ((k : ℝ) + 1)| < 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), div_lt_one (by positivity)]
    have := Un_zero_abs k
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h := e1.symm.trans e2
  have : I * (Un k 0 / ((k : ℝ) + 1) - 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact h0
  · exfalso
    have := abs_lt.1 hb1
    linarith [this.2]

theorem I_zero : ∫ g, chi 0 g ∂(haarP S3) = 1 := by simp [chi, Un]


theorem J_le (m n : ℕ) (h : m ≤ n) :
    ∫ g, chi m g * chi n g ∂(haarP S3) = if m = n then 1 else 0 := by
  have e : ∀ g : S3, chi m g * chi n g = ∑ j ∈ Finset.range (m + 1), chi (n - m + 2 * j) g := fun g => by
    unfold chi; exact cg m n h _
  simp_rw [e]
  rw [integral_finsetSum _ (fun j _ => integrable_chi _)]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp [I_zero]
    · intro j _ hj
      exact I_pos _ (by omega)
    · intro h0; simp at h0
  · simp only [hmn, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => I_pos _ (by omega)

theorem J (m n : ℕ) : ∫ g, chi m g * chi n g ∂(haarP S3) = if m = n then 1 else 0 := by
  rcases le_total m n with h | h
  · exact J_le m n h
  · have := J_le n m h
    simp_rw [mul_comm (chi m _)]
    rw [this]
    by_cases hmn : m = n
    · simp [hmn]
    · simp [hmn, Ne.symm hmn]

theorem re_mul_comm (x y : S3) : (S3.val (x * y)).re = (S3.val (y * x)).re := by
  simp only [val_mul, Quaternion.re_mul]; ring

theorem re_inv (g : S3) : (S3.val g⁻¹).re = (S3.val g).re := by
  rw [val_inv]; simp

theorem re_conj_self (k h : S3) : (S3.val (k * h * k⁻¹)).re = (S3.val h).re := by
  rw [mul_assoc, re_mul_comm, show h * k⁻¹ * k = h by simp]

theorem integral_conj (f : S3 → ℝ) (k : S3) :
    ∫ h, f (k * h * k⁻¹) ∂(haarP S3) = ∫ h, f h ∂(haarP S3) := by
  have := integral_mul_left_eq_self (μ := haarP S3) (fun x => f (x * k⁻¹)) k
  rw [this]
  exact integral_mul_right_eq_self (μ := haarP S3) f k⁻¹

/-- Convolution of characters. -/
theorem conv (m n : ℕ) (g : S3) :
    ∫ h, chi m h * chi n (h⁻¹ * g) ∂(haarP S3) = (if m = n then chi n g / ((n : ℝ) + 1) else 0) := by
  set L := ∫ h, chi m h * chi n (h⁻¹ * g) ∂(haarP S3) with hL
  have step1 : ∀ k : S3, L = ∫ h, chi m h * chi n (k * h⁻¹ * k⁻¹ * g) ∂(haarP S3) := by
    intro k
    rw [hL, ← integral_conj (fun h => chi m h * chi n (h⁻¹ * g)) k]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    have e : (k * h * k⁻¹)⁻¹ * g = k * h⁻¹ * k⁻¹ * g := by group
    have e2 : chi m (k * h * k⁻¹) = chi m h := by unfold chi; rw [re_conj_self]
    simp only [e, e2]
  have hcont : Continuous (fun p : S3 × S3 => chi m p.2 * chi n (p.1 * p.2⁻¹ * p.1⁻¹ * g)) := by
    refine ((cont_chi m).comp continuous_snd).mul ((cont_chi n).comp ?_)
    exact (((continuous_fst.mul continuous_snd.inv).mul continuous_fst.inv).mul continuous_const)
  have hint : Integrable (fun p : S3 × S3 => chi m p.2 * chi n (p.1 * p.2⁻¹ * p.1⁻¹ * g))
      ((haarP S3).prod (haarP S3)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have step2 : L = ∫ k, ∫ h, chi m h * chi n (k * h⁻¹ * k⁻¹ * g) ∂(haarP S3) ∂(haarP S3) := by
    have h1 : (∫ _k : S3, L ∂(haarP S3)) = L := by simp
    calc L = ∫ _k : S3, L ∂(haarP S3) := h1.symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall step1)
  rw [step2, integral_integral_swap hint]
  have step3 : ∀ h : S3, ∫ k, chi m h * chi n (k * h⁻¹ * k⁻¹ * g) ∂(haarP S3) =
      chi m h * (chi n g * chi n h / ((n : ℝ) + 1)) := by
    intro h
    rw [integral_const_mul]
    congr 1
    have := product n g h⁻¹
    have e : ∀ k : S3, chi n (k * h⁻¹ * k⁻¹ * g) = chi n (g * k * h⁻¹ * k⁻¹) := fun k => by
      unfold chi
      have := re_mul_comm (k * h⁻¹ * k⁻¹) g
      simp only [mul_assoc] at this ⊢
      rw [this]
    simp_rw [e]
    unfold chi
    rw [this, re_inv]
  simp_rw [step3]
  have : ∀ h : S3, chi m h * (chi n g * chi n h / ((n : ℝ) + 1)) =
      (chi n g / ((n : ℝ) + 1)) * (chi m h * chi n h) := fun h => by ring
  simp_rw [this]
  rw [integral_const_mul, J]
  by_cases hmn : m = n
  · simp [hmn]
  · simp [hmn]

#print axioms conv
#print axioms J
#print axioms I_pos

end SU2k
end UVLean
