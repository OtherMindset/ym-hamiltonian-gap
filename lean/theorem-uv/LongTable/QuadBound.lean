/- `QuadBound`: the linear-algebra estimate of Part E.

   For `L : E → F` linear with `‖L y‖² ≤ 8 ‖y‖²`, `S ≥ 2`, `0 ≤ κ ≤ 1/16`, `w₀ = w_S = 0`:
     (i)  `¼‖θ‖² + (κ/2)‖f‖² ≤ Q(w)`,   (ii)  `Q(0) ≤ ‖θ‖² + 2κ‖f‖²`. -/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Finset

namespace UVLean
namespace QuadBound
set_option linter.unusedSectionVars false

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The weights of `Σ'`: `½` for `i = 0` and `i = S`, `1` otherwise. -/
noncomputable def wt (S i : ℕ) : ℝ := if i = 0 ∨ i = S then 1 / 2 else 1

/-- `Σ'`: the sum over `i = 0, …, S` with the terms `i = 0` and `i = S` taken with weight `½`. -/
noncomputable def Sp (S : ℕ) (g : ℕ → ℝ) : ℝ := ∑ i ∈ range (S + 1), wt S i * g i

/-- `Q(w) = (1/2S) Σ_{i<S} ‖θ + S(w_{i+1} - w_i)‖² + (κ/S) Σ'_{i=0}^{S} ‖f + L(s_i θ + w_i)‖²`,
`s_i = i/S`. -/
noncomputable def Qfun (L : E →ₗ[ℝ] F) (S : ℕ) (κ : ℝ) (θ : E) (f : F) (w : ℕ → E) : ℝ :=
  (1 / (2 * (S : ℝ))) * ∑ i ∈ range S, ‖θ + (S : ℝ) • (w (i + 1) - w i)‖ ^ 2 +
    (κ / S) * Sp S (fun i => ‖f + L (((i : ℝ) / S) • θ + w i)‖ ^ 2)

lemma sp_eq (S : ℕ) (hS : 0 < S) (g : ℕ → ℝ) :
    Sp S g = ∑ i ∈ range (S + 1), g i - (g 0 + g S) / 2 := by
  have h1 : ∀ i, wt S i * g i = g i - (if i = 0 ∨ i = S then g i / 2 else 0) := by
    intro i; unfold wt; split_ifs <;> ring
  have h2 : ∑ i ∈ range (S + 1), (if i = 0 ∨ i = S then g i / 2 else 0) = (g 0 + g S) / 2 := by
    rw [← sum_filter]
    have : (range (S + 1)).filter (fun i => i = 0 ∨ i = S) = {0, S} := by
      ext i; simp only [mem_filter, mem_range, mem_insert, mem_singleton]; omega
    rw [this, sum_pair (by omega)]; ring
  unfold Sp
  simp only [h1, sum_sub_distrib, h2]

lemma sp_const (S : ℕ) (hS : 0 < S) (c : ℝ) : Sp S (fun _ => c) = S * c := by
  rw [sp_eq S hS]; simp [sum_const]; try ring

lemma sp_id (S : ℕ) (hS : 0 < S) : Sp S (fun i => (i : ℝ)) = (S : ℝ) ^ 2 / 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ range (n + 1), (i : ℝ) = (n : ℝ) * (n + 1) / 2 := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sp_eq S hS, h]; simp; try ring

lemma sp_sq (S : ℕ) (hS : 0 < S) :
    Sp S (fun i => (i : ℝ) ^ 2) = (S : ℝ) * (S + 1) * (2 * S + 1) / 6 - (S : ℝ) ^ 2 / 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ range (n + 1), (i : ℝ) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sp_eq S hS, h]; simp

lemma wt_nonneg (S i : ℕ) : 0 ≤ wt S i := by unfold wt; split_ifs <;> norm_num

lemma sp_mono (S : ℕ) {g h : ℕ → ℝ} (hgh : ∀ i, i ≤ S → g i ≤ h i) : Sp S g ≤ Sp S h := by
  unfold Sp
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hgh i (by simpa [Nat.lt_succ_iff] using hi)) (wt_nonneg S i)

lemma sp_add (S : ℕ) (g h : ℕ → ℝ) : Sp S (fun i => g i + h i) = Sp S g + Sp S h := by
  simp only [Sp, mul_add, sum_add_distrib]

lemma sp_smul (S : ℕ) (c : ℝ) (g : ℕ → ℝ) : Sp S (fun i => c * g i) = c * Sp S g := by
  simp only [Sp, mul_left_comm _ c, ← mul_sum]

lemma norm_add_lower (a b : F) : (1 / 2) * ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
  have h1 : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
    have := norm_sub_le (a + b) b; simpa using this
  nlinarith [sq_nonneg (‖a + b‖ - ‖b‖), norm_nonneg a, norm_nonneg b, norm_nonneg (a + b)]

lemma norm_add_upper (a b : F) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_add_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b, norm_nonneg (a + b)]

/-- Cauchy–Schwarz for sums of vectors. -/
lemma norm_sum_sq_le (n : ℕ) (v : ℕ → E) :
    ‖∑ j ∈ range n, v j‖ ^ 2 ≤ n * ∑ j ∈ range n, ‖v j‖ ^ 2 := by
  have h1 : ‖∑ j ∈ range n, v j‖ ≤ ∑ j ∈ range n, ‖v j‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := range n) (f := fun j => ‖v j‖)
  simp only [card_range] at h2
  calc ‖∑ j ∈ range n, v j‖ ^ 2 ≤ (∑ j ∈ range n, ‖v j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

section main
variable (L : E →ₗ[ℝ] F) (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) {S : ℕ} (hS : 2 ≤ S)
  {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (θ : E) (f : F) (w : ℕ → E)
  (hw0 : w 0 = 0) (hwS : w S = 0)

include hS hw0 in
/-- The partial sums: `z_i = s_i θ + w_i = S⁻¹ Σ_{j<i} v_j`. -/
lemma z_eq (i : ℕ) :
    ((i : ℝ) / S) • θ + w i =
      (1 / (S : ℝ)) • ∑ j ∈ range i, (θ + (S : ℝ) • (w (j + 1) - w j)) := by
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : ∑ j ∈ range i, (θ + (S : ℝ) • (w (j + 1) - w j)) = (i : ℝ) • θ + (S : ℝ) • w i := by
    rw [sum_add_distrib, sum_const, card_range, ← smul_sum, sum_range_sub (fun j => w j), hw0,
      sub_zero, ← Nat.cast_smul_eq_nsmul ℝ i θ]
  rw [key, smul_add, smul_smul, smul_smul, show (1 / (S : ℝ)) * i = i / S by ring,
    show (1 / (S : ℝ)) * S = 1 by field_simp, one_smul]

include hS hw0 hwS hL in
theorem quad_lower (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) :
    (1 / 4) * ‖θ‖ ^ 2 + (κ / 2) * ‖f‖ ^ 2 ≤ Qfun L S κ θ f w := by
  have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  set v : ℕ → E := fun j => θ + (S : ℝ) • (w (j + 1) - w j) with hv
  set K : ℝ := (1 / (S : ℝ)) * ∑ j ∈ range S, ‖v j‖ ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  -- Σ_{j<S} v_j = S θ
  have hsum : ∑ j ∈ range S, v j = (S : ℝ) • θ := by
    simp only [hv]
    rw [sum_add_distrib, sum_const, card_range, ← smul_sum, sum_range_sub (fun j => w j), hwS, hw0,
      sub_zero, smul_zero, add_zero, Nat.cast_smul_eq_nsmul]
  have hθK : ‖θ‖ ^ 2 ≤ K := by
    have := norm_sum_sq_le S v
    rw [hsum, norm_smul, Real.norm_natCast, mul_pow] at this
    rw [hK]
    have h2 : (S : ℝ) ^ 2 * ‖θ‖ ^ 2 ≤ S * ∑ j ∈ range S, ‖v j‖ ^ 2 := this
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hSpos]
    nlinarith
  -- ‖z_i‖² ≤ s_i K
  have hz : ∀ i, i ≤ S → ‖((i : ℝ) / S) • θ + w i‖ ^ 2 ≤ ((i : ℝ) / S) * K := by
    intro i hi
    rw [z_eq hS θ w hw0 i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h1 := norm_sum_sq_le i v
    have h2 : ∑ j ∈ range i, ‖v j‖ ^ 2 ≤ ∑ j ∈ range S, ‖v j‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun _ _ _ => by positivity)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h3 : ‖∑ j ∈ range i, v j‖ ^ 2 ≤ i * ∑ j ∈ range S, ‖v j‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hi0)
    rw [hK]
    calc (1 / (S : ℝ)) ^ 2 * ‖∑ j ∈ range i, v j‖ ^ 2
        ≤ (1 / (S : ℝ)) ^ 2 * (i * ∑ j ∈ range S, ‖v j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (i : ℝ) / S * (1 / S * ∑ j ∈ range S, ‖v j‖ ^ 2) := by field_simp
  -- pointwise lower bound on the potential terms
  have hterm : ∀ i, i ≤ S →
      (1 / 2) * ‖f‖ ^ 2 - 8 * (((i : ℝ) / S) * K) ≤
        ‖f + L (((i : ℝ) / S) • θ + w i)‖ ^ 2 := by
    intro i hi
    have h1 := norm_add_lower f (L (((i : ℝ) / S) • θ + w i))
    have h2 := hL (((i : ℝ) / S) • θ + w i)
    have h3 := hz i hi
    nlinarith
  have hSp := sp_mono S hterm
  have e1 : Sp S (fun i => (1 / 2) * ‖f‖ ^ 2 - 8 * (((i : ℝ) / S) * K)) =
      S * ((1 / 2) * ‖f‖ ^ 2) - 8 * K / S * (S ^ 2 / 2) := by
    have : (fun i : ℕ => (1 / 2) * ‖f‖ ^ 2 - 8 * (((i : ℝ) / S) * K)) =
        fun i : ℕ => ((1 / 2) * ‖f‖ ^ 2) + (-(8 * K / S)) * (i : ℝ) := by
      funext i; ring
    rw [this, sp_add, sp_const S (by omega), sp_smul, sp_id S (by omega)]; ring
  rw [e1] at hSp
  have hQ : Qfun L S κ θ f w = (1 / 2) * K + (κ / S) * Sp S (fun i => ‖f + L (((i : ℝ) / S) • θ + w i)‖ ^ 2) := by
    unfold Qfun
    rw [hK]; congr 1
    simp only [hv]; field_simp
  rw [hQ]
  have h5 : (κ / S) * (S * ((1 / 2) * ‖f‖ ^ 2) - 8 * K / S * (S ^ 2 / 2)) =
      (κ / 2) * ‖f‖ ^ 2 - 4 * κ * K := by field_simp; ring
  have h6 := mul_le_mul_of_nonneg_left hSp (by positivity : 0 ≤ κ / S)
  rw [h5] at h6
  nlinarith [mul_nonneg hK0 (by linarith : 0 ≤ 1 / 16 - κ)]

include hS hL in
theorem quad_upper (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) :
    Qfun L S κ θ f (fun _ => 0) ≤ ‖θ‖ ^ 2 + 2 * κ * ‖f‖ ^ 2 := by
  have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hS2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hterm : ∀ i, i ≤ S → ‖f + L (((i : ℝ) / S) • θ + (fun _ : ℕ => (0 : E)) i)‖ ^ 2 ≤
      2 * ‖f‖ ^ 2 + 16 * ((i : ℝ) / S) ^ 2 * ‖θ‖ ^ 2 := by
    intro i hi
    show ‖f + L (((i : ℝ) / S) • θ + 0)‖ ^ 2 ≤ _
    rw [add_zero]
    have h1 := norm_add_upper f (L (((i : ℝ) / S) • θ))
    have h2 : ‖L (((i : ℝ) / S) • θ)‖ ^ 2 ≤ 8 * (((i : ℝ) / S) ^ 2 * ‖θ‖ ^ 2) := by
      have := hL (((i : ℝ) / S) • θ)
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this
      exact this
    nlinarith
  have hSp := sp_mono S hterm
  have e1 : Sp S (fun i => 2 * ‖f‖ ^ 2 + 16 * ((i : ℝ) / S) ^ 2 * ‖θ‖ ^ 2) =
      S * (2 * ‖f‖ ^ 2) + (16 * ‖θ‖ ^ 2 / S ^ 2) * Sp S (fun i => (i : ℝ) ^ 2) := by
    have : (fun i : ℕ => 2 * ‖f‖ ^ 2 + 16 * ((i : ℝ) / S) ^ 2 * ‖θ‖ ^ 2) =
        fun i : ℕ => (2 * ‖f‖ ^ 2) + (16 * ‖θ‖ ^ 2 / (S : ℝ) ^ 2) * (i : ℝ) ^ 2 := by
      funext i; field_simp
    rw [this, sp_add, sp_const S (by omega), sp_smul]
  rw [e1, sp_sq S (by omega)] at hSp
  have hfirst : (1 / (2 * (S : ℝ))) * ∑ i ∈ range S, ‖θ + (S : ℝ) • ((fun _ : ℕ => (0 : E)) (i + 1) - (fun _ : ℕ => (0 : E)) i)‖ ^ 2 = (1 / 2) * ‖θ‖ ^ 2 := by
    simp only [sub_self, smul_zero, add_zero, sum_const, card_range, nsmul_eq_mul]
    field_simp
  unfold Qfun
  rw [hfirst]
  have hc : (S : ℝ) * (S + 1) * (2 * S + 1) / 6 - (S : ℝ) ^ 2 / 2 ≤ (3 / 8) * (S : ℝ) ^ 3 := by
    nlinarith [sq_nonneg (S : ℝ), mul_nonneg hSpos.le (sq_nonneg ((S : ℝ) - 2)), hS2]
  have h6 := mul_le_mul_of_nonneg_left hSp (by positivity : 0 ≤ κ / S)
  have h7 : (κ / S) * (S * (2 * ‖f‖ ^ 2) + (16 * ‖θ‖ ^ 2 / S ^ 2) *
      ((S : ℝ) * (S + 1) * (2 * S + 1) / 6 - (S : ℝ) ^ 2 / 2)) ≤
      2 * κ * ‖f‖ ^ 2 + 6 * κ * ‖θ‖ ^ 2 := by
    have : (κ / S) * (S * (2 * ‖f‖ ^ 2) + (16 * ‖θ‖ ^ 2 / S ^ 2) *
        ((S : ℝ) * (S + 1) * (2 * S + 1) / 6 - (S : ℝ) ^ 2 / 2)) =
        2 * κ * ‖f‖ ^ 2 + (16 * κ * ‖θ‖ ^ 2 / S ^ 3) *
          ((S : ℝ) * (S + 1) * (2 * S + 1) / 6 - (S : ℝ) ^ 2 / 2) := by
      field_simp
    rw [this]
    have h8 : (16 * κ * ‖θ‖ ^ 2 / S ^ 3) *
        ((S : ℝ) * (S + 1) * (2 * S + 1) / 6 - (S : ℝ) ^ 2 / 2) ≤
        (16 * κ * ‖θ‖ ^ 2 / S ^ 3) * ((3 / 8) * S ^ 3) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    have h9 : (16 * κ * ‖θ‖ ^ 2 / S ^ 3) * ((3 / 8) * S ^ 3) = 6 * κ * ‖θ‖ ^ 2 := by
      field_simp; ring
    linarith
  nlinarith [mul_nonneg (sq_nonneg ‖θ‖) (by linarith : 0 ≤ 1 / 16 - κ)]

end main

end QuadBound
end UVLean

#print axioms UVLean.QuadBound.quad_lower
#print axioms UVLean.QuadBound.quad_upper
