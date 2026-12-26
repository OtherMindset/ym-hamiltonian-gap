/- `QuadMin`: the exact finite-dimensional identities used by Part E.

   Setting as in `QuadBound`: `L : E → F` linear, `E`, `F` finite-dimensional, `L*` the adjoint,
   `S ≥ 2`, `0 ≤ κ ≤ 1/16`, `‖L y‖² ≤ 8 ‖y‖²`.
   Green matrix `g(i,j) = min(i,j)(S - max(i,j))/S³`.

   Items: 1 Green function; 2 fixed point; 3 completed square; 4 reversal; 5 truncated series.
   Sums over `j = 1..S-1` are written over `Finset.Ioo 0 S`; the Green row sums run over `range S`
   (the term `j = 0` is zero, `gr_zero_right`).
   STATUS: no `sorry`. -/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import LongTable.QuadBound

open Finset

namespace UVLean
namespace QuadMin
set_option linter.unusedSectionVars false

/-! ## 1. The Green matrix -/

/-- `g(i,j) = min(i,j)·(S − max(i,j))/S³`. -/
noncomputable def gr (S i j : ℕ) : ℝ :=
  ((min i j : ℕ) : ℝ) * ((S : ℝ) - ((max i j : ℕ) : ℝ)) / (S : ℝ) ^ 3

theorem gr_zero_left (S j : ℕ) : gr S 0 j = 0 := by simp [gr]

theorem gr_zero_right (S i : ℕ) : gr S i 0 = 0 := by simp [gr]

theorem gr_S_left (S j : ℕ) (hj : j ≤ S) : gr S S j = 0 := by
  simp [gr, max_eq_left hj]

theorem gr_S_right (S i : ℕ) (hi : i ≤ S) : gr S i S = 0 := by
  simp [gr, max_eq_right hi]

theorem gr_comm (S i j : ℕ) : gr S i j = gr S j i := by
  unfold gr; rw [min_comm, max_comm]

theorem gr_nonneg (S i j : ℕ) (hi : i ≤ S) (hj : j ≤ S) : 0 ≤ gr S i j := by
  unfold gr
  have h1 : (0 : ℝ) ≤ ((min i j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : ((max i j : ℕ) : ℝ) ≤ S := by exact_mod_cast max_le hi hj
  positivity

theorem gr_refl (S i j : ℕ) (hi : i ≤ S) (hj : j ≤ S) : gr S (S - i) (S - j) = gr S i j := by
  unfold gr
  rcases le_total i j with h | h
  · have e1 : min (S - i) (S - j) = S - j := min_eq_right (by omega)
    have e2 : max (S - i) (S - j) = S - i := max_eq_left (by omega)
    rw [e1, e2, min_eq_left h, max_eq_right h]
    push_cast [Nat.cast_sub hi, Nat.cast_sub hj]
    ring
  · have e1 : min (S - i) (S - j) = S - i := min_eq_left (by omega)
    have e2 : max (S - i) (S - j) = S - j := max_eq_right (by omega)
    rw [e1, e2, min_eq_right h, max_eq_left h]
    push_cast [Nat.cast_sub hi, Nat.cast_sub hj]
    ring

/-- `S²(2g(i,j) − g(i−1,j) − g(i+1,j)) = δ_ij` for `1 ≤ i, j ≤ S−1`. -/
theorem gr_second_diff (S i j : ℕ) (hS : 0 < S) (hi : 1 ≤ i) (hi' : i + 1 ≤ S) (hj : 1 ≤ j)
    (hj' : j + 1 ≤ S) :
    (S : ℝ) ^ 2 * (2 * gr S i j - gr S (i - 1) j - gr S (i + 1) j) = if i = j then 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hSr : (S : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, gr]
  rcases lt_trichotomy (k + 1) j with h | h | h
  · have hne : ¬ (k + 1 = j) := by omega
    simp only [hne, ↓reduceIte]
    rw [min_eq_left (by omega : k ≤ j), min_eq_left h.le,
      min_eq_left (by omega : k + 1 + 1 ≤ j), max_eq_right (by omega : k ≤ j), max_eq_right h.le,
      max_eq_right (by omega : k + 1 + 1 ≤ j)]
    push_cast
    field_simp
    ring
  · subst h
    simp only [↓reduceIte]
    rw [min_eq_left (by omega : k ≤ k + 1), min_self, min_eq_right (by omega : k + 1 ≤ k + 1 + 1),
      max_eq_right (by omega : k ≤ k + 1), max_self, max_eq_left (by omega : k + 1 ≤ k + 1 + 1)]
    push_cast
    field_simp
    ring
  · have hne : ¬ (k + 1 = j) := by omega
    simp only [hne, ↓reduceIte]
    rw [min_eq_right (by omega : j ≤ k), min_eq_right h.le,
      min_eq_right (by omega : j ≤ k + 1 + 1), max_eq_left (by omega : j ≤ k), max_eq_left h.le,
      max_eq_left (by omega : j ≤ k + 1 + 1)]
    push_cast
    field_simp
    ring

theorem sum_sub_range (m : ℕ) : ∑ k ∈ range m, ((m : ℝ) - k) = (m : ℝ) * (m + 1) / 2 := by
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have := Finset.sum_range_id_mul_two m
  have h2 : ∑ k ∈ range m, (k : ℝ) = (m : ℝ) * (m - 1) / 2 := by
    have h3 : ((∑ k ∈ range m, k : ℕ) : ℝ) * 2 = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h3
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Nat.cast_sub hm] at h3
      push_cast at h3
      linarith
  rw [h2]; ring

/-- Row sums: `Σ_{j<S} g(i,j) = i(S−i)/(2S²)` (the term `j = 0` vanishes). -/
theorem gr_rowsum (S i : ℕ) (hS : 0 < S) (hi : i ≤ S) :
    ∑ j ∈ range S, gr S i j = (i : ℝ) * (S - i) / (2 * (S : ℝ) ^ 2) := by
  have hSr : (S : ℝ) ≠ 0 := by positivity
  rw [← sum_range_add_sum_Ico _ hi]
  have h1 : ∑ j ∈ range i, gr S i j = ∑ j ∈ range i, (j : ℝ) * (S - i) / (S : ℝ) ^ 3 := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    unfold gr
    rw [min_eq_right hj'.le, max_eq_left hj'.le]
  have h2 : ∑ j ∈ Ico i S, gr S i j = ∑ k ∈ range (S - i), (i : ℝ) * ((S - i : ℕ) - k) / (S : ℝ) ^ 3 := by
    rw [sum_Ico_eq_sum_range]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    unfold gr
    rw [min_eq_left (by omega : i ≤ i + k), max_eq_right (by omega : i ≤ i + k)]
    push_cast [Nat.cast_sub hi]
    ring
  rw [h1, h2, ← sum_div, ← sum_div, ← mul_sum, ← sum_mul, sum_sub_range]
  have h3 : ∑ j ∈ range i, (j : ℝ) = (i : ℝ) * (i - 1) / 2 := by
    have := Finset.sum_range_id_mul_two i
    have h3 : ((∑ k ∈ range i, k : ℕ) : ℝ) * 2 = ((i * (i - 1) : ℕ) : ℝ) := by exact_mod_cast this
    rcases Nat.eq_zero_or_pos i with rfl | hm
    · simp
    · push_cast [Nat.cast_sub hm] at h3
      linarith
  rw [h3]
  push_cast [Nat.cast_sub hi]
  field_simp
  ring

theorem gr_rowsum_le (S i : ℕ) (hS : 0 < S) (hi : i ≤ S) :
    ∑ j ∈ range S, gr S i j ≤ 1 / 8 := by
  rw [gr_rowsum S i hS hi]
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * (i : ℝ) - S)]

theorem sum_Ioo_eq_range {V : Type*} [AddCommMonoid V] [Module ℝ V] (S i : ℕ) (hS : 0 < S)
    (v : ℕ → V) :
    ∑ j ∈ Ioo 0 S, gr S i j • v j = ∑ j ∈ range S, gr S i j • v j := by
  have : range S = insert 0 (Ioo 0 S) := by
    ext j; simp only [mem_range, mem_insert, mem_Ioo]; omega
  rw [this, sum_insert (by simp), gr_zero_right, zero_smul, zero_add]

theorem gr_sum_Ioo_le (S i : ℕ) (hS : 0 < S) (hi : i ≤ S) :
    ∑ j ∈ Ioo 0 S, gr S i j ≤ 1 / 8 := by
  have := sum_Ioo_eq_range S i hS (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at this
  rw [this]; exact gr_rowsum_le S i hS hi

/-! ## 4. Reversal -/

open QuadBound in
theorem wt_reflect (S i : ℕ) (hi : i ≤ S) : wt S (S - i) = wt S i := by
  unfold wt
  have : (S - i = 0 ∨ S - i = S) ↔ (i = 0 ∨ i = S) := by omega
  simp only [this]

open QuadBound in
theorem Sp_reflect (S : ℕ) (g : ℕ → ℝ) : Sp S (fun i => g (S - i)) = Sp S g := by
  unfold Sp
  have h1 : ∑ i ∈ range (S + 1), wt S i * g (S - i) =
      ∑ i ∈ range (S + 1), (fun k => wt S k * g k) (S + 1 - 1 - i) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ S := by have := mem_range.1 hi; omega
    simp only [Nat.add_sub_cancel]
    rw [wt_reflect S i hi']
  rw [h1, sum_range_reflect (fun k => wt S k * g k) (S + 1)]

open QuadBound in
theorem Sp_congr (S : ℕ) {g h : ℕ → ℝ} (hgh : ∀ i, i ≤ S → g i = h i) : Sp S g = Sp S h := by
  unfold Sp
  refine sum_congr rfl fun i hi => ?_
  rw [hgh i (by have := mem_range.1 hi; omega)]

section rev
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

open QuadBound in
/-- **4. Reversal**, for every `w`: `Q(f + Lθ, −θ, w̃) = Q(f, θ, w)` with `w̃_i = w_{S−i}`. -/
theorem Qfun_reverse (L : E →ₗ[ℝ] F) (S : ℕ) (hS : 0 < S) (κ : ℝ) (θ : E) (f : F) (w : ℕ → E) :
    Qfun L S κ (-θ) (f + L θ) (fun i => w (S - i)) = Qfun L S κ θ f w := by
  unfold Qfun
  have hSr : (S : ℝ) ≠ 0 := by positivity
  congr 1
  · congr 1
    have h1 : ∀ i ∈ range S, ‖-θ + (S : ℝ) • (w (S - (i + 1)) - w (S - i))‖ ^ 2 =
        (fun j => ‖θ + (S : ℝ) • (w (j + 1) - w j)‖ ^ 2) (S - 1 - i) := by
      intro i hi
      have hi' := mem_range.1 hi
      have e2 : S - 1 - i = S - (i + 1) := by omega
      have e1 : S - (i + 1) + 1 = S - i := by omega
      show _ = ‖θ + (S : ℝ) • (w (S - 1 - i + 1) - w (S - 1 - i))‖ ^ 2
      rw [e2, e1]
      have : -θ + (S : ℝ) • (w (S - (i + 1)) - w (S - i)) =
          -(θ + (S : ℝ) • (w (S - i) - w (S - (i + 1)))) := by
        rw [smul_sub, smul_sub]; abel
      rw [this, norm_neg]
    rw [sum_congr rfl h1, sum_range_reflect (fun j => ‖θ + (S : ℝ) • (w (j + 1) - w j)‖ ^ 2) S]
  · congr 1
    rw [← Sp_reflect S (fun i => ‖f + L (((i : ℝ) / S) • θ + w i)‖ ^ 2)]
    refine Sp_congr S fun i hi => ?_
    have : (((S - i : ℕ) : ℝ) / S) = 1 - (i : ℝ) / S := by
      rw [Nat.cast_sub hi]; field_simp
    simp only [this]
    have key : f + L θ + L (((i : ℝ) / S) • -θ + w (S - i)) =
        f + L ((1 - (i : ℝ) / S) • θ + w (S - i)) := by
      simp only [smul_neg, sub_smul, one_smul, map_add, map_sub, map_neg]; abel
    rw [key]
end rev

/-! ## 2. The fixed point -/

section fp
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : E →ₗ[ℝ] F)

/-- The adjoint `L*`. -/
noncomputable abbrev Ls : F →ₗ[ℝ] E := LinearMap.adjoint L

theorem adj_sq (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) (v : F) : ‖Ls L v‖ ^ 2 ≤ 8 * ‖v‖ ^ 2 := by
  set a := ‖Ls L v‖ with ha
  set b := ‖v‖ with hb
  set c := ‖L (Ls L v)‖ with hc
  have h1 : a ^ 2 ≤ c * b := by
    have : inner ℝ (Ls L v) (Ls L v) = inner ℝ (L (Ls L v)) v := LinearMap.adjoint_inner_right L _ _
    have h2 : inner ℝ (Ls L v) (Ls L v) = a ^ 2 := by rw [real_inner_self_eq_norm_sq]
    calc a ^ 2 = inner ℝ (L (Ls L v)) v := by rw [← h2, this]
      _ ≤ ‖L (Ls L v)‖ * ‖v‖ := real_inner_le_norm _ _
  have h3 : c ^ 2 ≤ 8 * a ^ 2 := hL _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hc0 : 0 ≤ c := norm_nonneg _
  by_cases ha' : a = 0
  · have h0 : a ^ 2 = 0 := by rw [ha']; norm_num
    rw [h0]; positivity
  · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha')
    have h4 : a ^ 4 ≤ 8 * a ^ 2 * b ^ 2 := by
      calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ ≤ (c * b) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = c ^ 2 * b ^ 2 := by ring
        _ ≤ 8 * a ^ 2 * b ^ 2 := by nlinarith [sq_nonneg b]
    have : a ^ 2 * a ^ 2 ≤ a ^ 2 * (8 * b ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)

theorem adjL_bound (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) (u : E) : ‖Ls L (L u)‖ ≤ 8 * ‖u‖ := by
  have h1 := adj_sq L hL (L u)
  have h2 := hL u
  have : ‖Ls L (L u)‖ ^ 2 ≤ (8 * ‖u‖) ^ 2 := by nlinarith [norm_nonneg u]
  exact le_of_sq_le_sq (by simpa using this) (by positivity) |>.trans le_rfl

theorem LLs_bound (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) (v : F) : ‖L (Ls L v)‖ ≤ 8 * ‖v‖ := by
  have h1 := hL (Ls L v)
  have h2 := adj_sq L hL v
  have : ‖L (Ls L v)‖ ^ 2 ≤ (8 * ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
  exact le_of_sq_le_sq (by simpa using this) (by positivity) |>.trans le_rfl

/-- Right-hand side of the fixed-point equation:
`−2κ Σ_{j=1}^{S−1} g(i,j) L*(f + (j/S) Lθ + L w_j)`. -/
noncomputable def Rhs (S : ℕ) (κ : ℝ) (θ : E) (f : F) (w : ℕ → E) (i : ℕ) : E :=
  (-(2 * κ)) • ∑ j ∈ Ioo 0 S, gr S i j • Ls L (f + ((j : ℝ) / S) • L θ + L (w j))

/-- `w` solves the fixed-point equation, with `w₀ = w_S = 0`. -/
def IsFP (S : ℕ) (κ : ℝ) (θ : E) (f : F) (w : ℕ → E) : Prop :=
  w 0 = 0 ∧ w S = 0 ∧ ∀ i, 1 ≤ i → i < S → w i = Rhs L S κ θ f w i

theorem Rhs_congr (S : ℕ) (κ : ℝ) (θ : E) (f : F) {w w' : ℕ → E}
    (h : ∀ j, 0 < j → j < S → w j = w' j) (i : ℕ) : Rhs L S κ θ f w i = Rhs L S κ θ f w' i := by
  unfold Rhs
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [h j (mem_Ioo.1 hj).1 (mem_Ioo.1 hj).2]

theorem Rhs_sub_le (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) (S : ℕ) (hS : 0 < S) (κ : ℝ) (hκ : 0 ≤ κ)
    (θ : E) (f : F) (w w' : ℕ → E) (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ j, 0 < j → j < S → ‖w j - w' j‖ ≤ D) (i : ℕ)
    (hi : i ≤ S) : ‖Rhs L S κ θ f w i - Rhs L S κ θ f w' i‖ ≤ 2 * κ * D := by
  unfold Rhs
  rw [← smul_sub, ← sum_sub_distrib]
  have h1 : ∀ j ∈ Ioo 0 S, gr S i j • Ls L (f + ((j : ℝ) / S) • L θ + L (w j)) -
      gr S i j • Ls L (f + ((j : ℝ) / S) • L θ + L (w' j)) =
      gr S i j • Ls L (L (w j - w' j)) := by
    intro j _
    rw [← smul_sub, ← map_sub, map_sub (L), add_sub_add_left_eq_sub]
  rw [sum_congr rfl h1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have h2 : ‖∑ j ∈ Ioo 0 S, gr S i j • Ls L (L (w j - w' j))‖ ≤ 8 * D * (1 / 8) := by
    calc _ ≤ ∑ j ∈ Ioo 0 S, ‖gr S i j • Ls L (L (w j - w' j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Ioo 0 S, gr S i j * (8 * D) := by
        refine sum_le_sum fun j hj => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (gr_nonneg S i j hi (mem_Ioo.1 hj).2.le)]
        exact mul_le_mul_of_nonneg_left
          ((adjL_bound L hL _).trans (by nlinarith [hD j (mem_Ioo.1 hj).1 (mem_Ioo.1 hj).2]))
          (gr_nonneg S i j hi (mem_Ioo.1 hj).2.le)
      _ = (∑ j ∈ Ioo 0 S, gr S i j) * (8 * D) := by rw [sum_mul]
      _ ≤ (1 / 8) * (8 * D) := mul_le_mul_of_nonneg_right (gr_sum_Ioo_le S i hS hi) (by positivity)
      _ = 8 * D * (1 / 8) := by ring
  nlinarith [h2]

/-- Extension of a vector on `Fin (S+1)` by `0` to `ℕ`. -/
def extN {S : ℕ} (x : Fin (S + 1) → E) (i : ℕ) : E := if h : i < S + 1 then x ⟨i, h⟩ else 0

/-- The fixed-point map on `Fin (S+1) → E`. -/
noncomputable def Phi (S : ℕ) (κ : ℝ) (θ : E) (f : F) (x : Fin (S + 1) → E) : Fin (S + 1) → E :=
  fun k => if 1 ≤ k.val ∧ k.val < S then Rhs L S κ θ f (extN x) k.val else 0

theorem Phi_contract (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) (S : ℕ) (hS : 0 < S) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 16) (θ : E) (f : F) :
    ContractingWith (Real.toNNReal (2 * κ)) (Phi L S κ θ f) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]
    norm_num; linarith
  · rw [Real.coe_toNNReal _ (by positivity), dist_pi_le_iff (by positivity)]
    intro k
    unfold Phi
    split_ifs with h
    · rw [dist_eq_norm]
      refine Rhs_sub_le L hL S hS κ hκ0 θ f (extN x) (extN y) (dist x y) dist_nonneg ?_ k.val
        (by omega)
      intro j hj0 hjS
      have hj : j < S + 1 := by omega
      simp only [extN, hj, ↓reduceDIte]
      rw [← dist_eq_norm]
      exact dist_le_pi_dist x y ⟨j, hj⟩
    · simp only [dist_self]; positivity

theorem fp_exists_unique (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) (S : ℕ) (hS : 0 < S) (κ : ℝ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (θ : E) (f : F) :
    (∃ w, IsFP L S κ θ f w) ∧
      ∀ w w', IsFP L S κ θ f w → IsFP L S κ θ f w' → ∀ i, i ≤ S → w i = w' i := by
  have hc := Phi_contract L hL S hS κ hκ0 hκ1 θ f
  have hne : Nonempty (Fin (S + 1) → E) := ⟨fun _ => 0⟩
  -- restriction of an `IsFP` sequence is a fixed point of `Phi`
  have restr : ∀ w, IsFP L S κ θ f w → Function.IsFixedPt (Phi L S κ θ f) (fun k : Fin (S + 1) => w k.val) := by
    rintro w ⟨h0, hS', hw⟩
    funext k
    unfold Phi
    split_ifs with h
    · rw [hw k.val h.1 h.2]
      refine (Rhs_congr L S κ θ f (fun j hj0 hjS => ?_) k.val).symm
      have hj : j < S + 1 := by omega
      simp only [extN, hj, ↓reduceDIte]
    · by_cases hk0 : k.val = 0
      · simp only [hk0, h0]
      · have : k.val = S := by have := k.isLt; omega
        simp only [this, hS']
  refine ⟨?_, ?_⟩
  · refine ⟨extN (ContractingWith.fixedPoint _ hc), ?_, ?_, ?_⟩
    · have := congrFun (ContractingWith.fixedPoint_isFixedPt (hf := hc)) ⟨0, by omega⟩
      simp only [Phi] at this
      simp only [extN, Nat.zero_lt_succ, ↓reduceDIte]
      rw [← this]
      simp
    · have := congrFun (ContractingWith.fixedPoint_isFixedPt (hf := hc)) ⟨S, by omega⟩
      simp only [Phi] at this
      simp only [extN, Nat.lt_succ_self, ↓reduceDIte]
      rw [← this]
      simp
    · intro i hi1 hiS
      have := congrFun (ContractingWith.fixedPoint_isFixedPt (hf := hc)) ⟨i, by omega⟩
      simp only [Phi] at this
      have hi : i < S + 1 := by omega
      simp only [extN, hi, ↓reduceDIte]
      have hc' : 1 ≤ i ∧ i < S := ⟨hi1, hiS⟩
      rw [← this]
      simp only [hc', and_self, ↓reduceIte]
  · intro w w' hw hw' i hi
    have e := (ContractingWith.fixedPoint_unique hc (restr w hw)).trans
      (ContractingWith.fixedPoint_unique hc (restr w' hw')).symm
    exact congrFun e ⟨i, by omega⟩

/-- `c_j = L*(f + (j/S) Lθ + L w_j)`. -/
noncomputable def cvec (S : ℕ) (θ : E) (f : F) (w : ℕ → E) (j : ℕ) : E :=
  Ls L (f + ((j : ℝ) / S) • L θ + L (w j))

theorem Rhs_eq (S : ℕ) (κ : ℝ) (θ : E) (f : F) (w : ℕ → E) (i : ℕ) :
    Rhs L S κ θ f w i = (-(2 * κ)) • ∑ j ∈ Ioo 0 S, gr S i j • cvec L S θ f w j := rfl

theorem fp_all {S : ℕ} (hS : 0 < S) {κ : ℝ} {θ : E} {f : F} {w : ℕ → E}
    (hw : IsFP L S κ θ f w) : ∀ i, i ≤ S → w i = Rhs L S κ θ f w i := by
  obtain ⟨h0, hS', hw⟩ := hw
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [h0, Rhs_eq]; simp [gr_zero_left]
  · rcases hi.lt_or_eq with hlt | rfl
    · exact hw i hi0 hlt
    · rw [hS', Rhs_eq]
      have : ∀ j ∈ Ioo 0 i, gr i i j • cvec L i θ f w j = 0 := fun j hj => by
        rw [gr_S_left i j (mem_Ioo.1 hj).2.le, zero_smul]
      rw [sum_eq_zero this, smul_zero]

/-- **Euler–Lagrange:** `w_{k+2} − 2w_{k+1} + w_k = (2κ/S²) c_{k+1}`. -/
theorem fp_EL {S : ℕ} (hS : 0 < S) {κ : ℝ} {θ : E} {f : F} {w : ℕ → E}
    (hw : IsFP L S κ θ f w) (k : ℕ) (hk : k + 2 ≤ S) :
    w (k + 2) - (2 : ℝ) • w (k + 1) + w k =
      (2 * κ / (S : ℝ) ^ 2) • cvec L S θ f w (k + 1) := by
  have hSr : (S : ℝ) ≠ 0 := by positivity
  rw [fp_all L hS hw (k + 2) hk, fp_all L hS hw (k + 1) (by omega), fp_all L hS hw k (by omega),
    Rhs_eq, Rhs_eq, Rhs_eq]
  have key : (-(2 * κ)) • ∑ j ∈ Ioo 0 S, gr S (k + 2) j • cvec L S θ f w j -
      (2 : ℝ) • ((-(2 * κ)) • ∑ j ∈ Ioo 0 S, gr S (k + 1) j • cvec L S θ f w j) +
      (-(2 * κ)) • ∑ j ∈ Ioo 0 S, gr S k j • cvec L S θ f w j =
      (-(2 * κ)) • ∑ j ∈ Ioo 0 S, (gr S (k + 2) j - 2 * gr S (k + 1) j + gr S k j) •
        cvec L S θ f w j := by
    simp only [sub_smul, add_smul, mul_smul, sum_add_distrib, sum_sub_distrib, smul_sub, smul_add,
      ← smul_sum]
    module
  rw [key]
  have hsum : ∑ j ∈ Ioo 0 S, (gr S (k + 2) j - 2 * gr S (k + 1) j + gr S k j) • cvec L S θ f w j =
      (-(1 / (S : ℝ) ^ 2)) • cvec L S θ f w (k + 1) := by
    rw [sum_eq_single (k + 1)]
    · have := gr_second_diff S (k + 1) (k + 1) hS (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel, ↓reduceIte] at this
      have this' : (S : ℝ) ^ 2 * (2 * gr S (k + 1) (k + 1) - gr S k (k + 1) - gr S (k + 2) (k + 1)) = 1 :=
        this
      congr 1
      field_simp
      linarith
    · intro j hj hjk
      have := gr_second_diff S (k + 1) j hS (by omega) (by omega) (mem_Ioo.1 hj).1
        (by have := (mem_Ioo.1 hj).2; omega)
      have hne : ¬ (k + 1 = j) := fun h => hjk h.symm
      simp only [Nat.add_sub_cancel, hne, ↓reduceIte] at this
      have h2 : gr S (k + 2) j - 2 * gr S (k + 1) j + gr S k j = 0 := by
        have hS2 : (S : ℝ) ^ 2 ≠ 0 := by positivity
        have : (S : ℝ) ^ 2 * (2 * gr S (k + 1) j - gr S k j - gr S (k + 1 + 1) j) = 0 := this
        have := (mul_eq_zero.1 this).resolve_left hS2
        linarith
      rw [h2, zero_smul]
    · intro hnot
      exfalso; exact hnot (mem_Ioo.2 ⟨by omega, by omega⟩)
  rw [hsum, smul_smul]
  congr 1
  ring

theorem sum_range_eq_Ioo {V : Type*} [AddCommMonoid V] (S : ℕ) (F : ℕ → V) (h0 : F 0 = 0)
    (hS : F S = 0) : ∑ j ∈ range (S + 1), F j = ∑ j ∈ Ioo 0 S, F j := by
  symm
  refine sum_subset (fun j hj => ?_) (fun j hj hn => ?_)
  · have := mem_Ioo.1 hj; exact mem_range.2 (by omega)
  · have h1 := mem_range.1 hj
    have : j = 0 ∨ j = S := by
      by_contra hc; rw [not_or] at hc
      exact hn (mem_Ioo.2 ⟨by omega, by omega⟩)
    rcases this with rfl | rfl <;> assumption

/-- Summation by parts. -/
theorem sbp (S : ℕ) (a δ : ℕ → E) (h0 : δ 0 = 0) (hS : δ S = 0) :
    ∑ i ∈ range S, inner ℝ (a i) (δ (i + 1) - δ i) =
      -∑ j ∈ Ioo 0 S, inner ℝ (a j - a (j - 1)) (δ j) := by
  have e1 : ∑ i ∈ range S, inner ℝ (a i) (δ (i + 1) - δ i) =
      ∑ i ∈ range S, inner ℝ (a i) (δ (i + 1)) - ∑ i ∈ range S, inner ℝ (a i) (δ i) := by
    rw [← sum_sub_distrib]; simp only [inner_sub_right]
  have e2 : ∑ i ∈ range S, inner ℝ (a i) (δ (i + 1)) =
      ∑ j ∈ range (S + 1), inner ℝ (a (j - 1)) (δ j) := by
    rw [sum_range_succ' (fun j => inner ℝ (a (j - 1)) (δ j)) S]
    simp [h0]
  have e3 : ∑ i ∈ range S, inner ℝ (a i) (δ i) = ∑ j ∈ range (S + 1), inner ℝ (a j) (δ j) := by
    rw [sum_range_succ]; simp [hS]
  rw [e1, e2, e3, ← sum_sub_distrib]
  have : ∀ j, inner ℝ (a (j - 1)) (δ j) - inner ℝ (a j) (δ j) =
      -inner ℝ (a j - a (j - 1)) (δ j) := by
    intro j; rw [inner_sub_left]; ring
  simp only [this]
  rw [sum_neg_distrib]
  congr 1
  exact sum_range_eq_Ioo S (fun j => inner ℝ (a j - a (j - 1)) (δ j)) (by simp [h0])
    (by simp [hS])

open QuadBound in
/-- The first variation vanishes at the fixed point. -/
theorem cross_zero {S : ℕ} (hS : 2 ≤ S) {κ : ℝ} {θ : E} {f : F} {w : ℕ → E}
    (hw : IsFP L S κ θ f w) (δ : ℕ → E) (h0 : δ 0 = 0) (hSδ : δ S = 0) :
    (1 / (S : ℝ)) * ∑ i ∈ range S,
        inner ℝ (θ + (S : ℝ) • (w (i + 1) - w i)) ((S : ℝ) • (δ (i + 1) - δ i)) +
      (2 * κ / S) * Sp S (fun i => inner ℝ (f + L (((i : ℝ) / S) • θ + w i)) (L (δ i))) = 0 := by
  have hS0 : 0 < S := by omega
  have hSr : (S : ℝ) ≠ 0 := by positivity
  have h1 : (1 / (S : ℝ)) * ∑ i ∈ range S,
        inner ℝ (θ + (S : ℝ) • (w (i + 1) - w i)) ((S : ℝ) • (δ (i + 1) - δ i)) =
      ∑ i ∈ range S, inner ℝ (θ + (S : ℝ) • (w (i + 1) - w i)) (δ (i + 1) - δ i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_smul_right]; field_simp
  rw [h1, sbp S (fun i => θ + (S : ℝ) • (w (i + 1) - w i)) δ h0 hSδ]
  have h2 : Sp S (fun i => inner ℝ (f + L (((i : ℝ) / S) • θ + w i)) (L (δ i))) =
      ∑ j ∈ Ioo 0 S, inner ℝ (cvec L S θ f w j) (δ j) := by
    rw [sp_eq S hS0]
    have hb : ∀ j : ℕ, inner ℝ (f + L (((j : ℝ) / S) • θ + w j)) (L (δ j)) =
        inner ℝ (cvec L S θ f w j) (δ j) := by
      intro j
      unfold cvec
      rw [LinearMap.adjoint_inner_left, map_add, map_smul, add_assoc]
    simp only [hb]
    have z0 : inner ℝ (cvec L S θ f w 0) (δ 0) = 0 := by rw [h0]; simp
    have zS : inner ℝ (cvec L S θ f w S) (δ S) = 0 := by rw [hSδ]; simp
    rw [z0, zS, add_zero, zero_div, sub_zero]
    exact sum_range_eq_Ioo S (fun j => inner ℝ (cvec L S θ f w j) (δ j)) z0 zS
  rw [h2]
  have h3 : ∀ j ∈ Ioo 0 S, inner ℝ (θ + (S : ℝ) • (w (j + 1) - w j) -
      (θ + (S : ℝ) • (w (j - 1 + 1) - w (j - 1)))) (δ j) =
      (2 * κ / S) * inner ℝ (cvec L S θ f w j) (δ j) := by
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by have := (mem_Ioo.1 hj).1; omega⟩
    have hk : k + 2 ≤ S := by have := (mem_Ioo.1 hj).2; omega
    have EL := fp_EL L hS0 hw k hk
    have : θ + (S : ℝ) • (w (k + 1 + 1) - w (k + 1)) -
        (θ + (S : ℝ) • (w (k + 1 - 1 + 1) - w (k + 1 - 1))) =
        (2 * κ / S) • cvec L S θ f w (k + 1) := by
      simp only [Nat.add_sub_cancel]
      have : θ + (S : ℝ) • (w (k + 1 + 1) - w (k + 1)) - (θ + (S : ℝ) • (w (k + 1) - w k)) =
          (S : ℝ) • (w (k + 2) - (2 : ℝ) • w (k + 1) + w k) := by
        have e : k + 1 + 1 = k + 2 := rfl
        rw [e]; module
      rw [this, EL, smul_smul]
      congr 1; field_simp
    rw [this, inner_smul_left]; simp
  rw [sum_congr rfl h3, ← mul_sum]
  ring

open QuadBound in
/-- **3. Completed square.** For the fixed point `w` and `δ` with `δ₀ = δ_S = 0`:
`Q(w+δ) = Q(w) + (1/2S) Σ_{i<S} ‖S(δ_{i+1} − δ_i)‖² + (κ/S) Σ_{i=1}^{S−1} ‖Lδ_i‖²`. -/
theorem completed_square {S : ℕ} (hS : 2 ≤ S) {κ : ℝ} {θ : E} {f : F} {w : ℕ → E}
    (hw : IsFP L S κ θ f w) (δ : ℕ → E) (h0 : δ 0 = 0) (hSδ : δ S = 0) :
    Qfun L S κ θ f (fun i => w i + δ i) =
      Qfun L S κ θ f w +
        (1 / (2 * (S : ℝ))) * ∑ i ∈ range S, ‖(S : ℝ) • (δ (i + 1) - δ i)‖ ^ 2 +
        (κ / S) * ∑ i ∈ Ioo 0 S, ‖L (δ i)‖ ^ 2 := by
  have hS0 : 0 < S := by omega
  have cz := cross_zero L hS hw δ h0 hSδ
  have e1 : ∑ i ∈ range S, ‖θ + (S : ℝ) • ((w (i + 1) + δ (i + 1)) - (w i + δ i))‖ ^ 2 =
      ∑ i ∈ range S, ‖θ + (S : ℝ) • (w (i + 1) - w i)‖ ^ 2 +
      2 * ∑ i ∈ range S, inner ℝ (θ + (S : ℝ) • (w (i + 1) - w i)) ((S : ℝ) • (δ (i + 1) - δ i)) +
      ∑ i ∈ range S, ‖(S : ℝ) • (δ (i + 1) - δ i)‖ ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : θ + (S : ℝ) • ((w (i + 1) + δ (i + 1)) - (w i + δ i)) =
        (θ + (S : ℝ) • (w (i + 1) - w i)) + (S : ℝ) • (δ (i + 1) - δ i) := by
      rw [smul_sub, smul_sub, smul_sub]; module
    rw [this, norm_add_sq_real]
  have e2 : Sp S (fun i => ‖f + L (((i : ℝ) / S) • θ + (w i + δ i))‖ ^ 2) =
      Sp S (fun i => ‖f + L (((i : ℝ) / S) • θ + w i)‖ ^ 2) +
      2 * Sp S (fun i => inner ℝ (f + L (((i : ℝ) / S) • θ + w i)) (L (δ i))) +
      Sp S (fun i => ‖L (δ i)‖ ^ 2) := by
    rw [← sp_smul S 2, ← sp_add, ← sp_add]
    congr 1
    funext i
    have : f + L (((i : ℝ) / S) • θ + (w i + δ i)) =
        (f + L (((i : ℝ) / S) • θ + w i)) + L (δ i) := by
      rw [← add_assoc, map_add, map_add]; abel
    rw [this, norm_add_sq_real]
  have e3 : Sp S (fun i => ‖L (δ i)‖ ^ 2) = ∑ i ∈ Ioo 0 S, ‖L (δ i)‖ ^ 2 := by
    rw [sp_eq S hS0]
    have z0 : ‖L (δ 0)‖ ^ 2 = 0 := by rw [h0]; simp
    have zS : ‖L (δ S)‖ ^ 2 = 0 := by rw [hSδ]; simp
    rw [z0, zS]
    simp only [add_zero, zero_div, sub_zero]
    exact sum_range_eq_Ioo S (fun j => ‖L (δ j)‖ ^ 2) z0 zS
  unfold Qfun
  rw [e1, e2, e3]
  have hSr : (S : ℝ) ≠ 0 := by positivity
  field_simp
  field_simp at cz
  linear_combination 2 * cz

open QuadBound in
/-- The fixed point is a minimiser. -/
theorem Q_le_of_bdry {S : ℕ} (hS : 2 ≤ S) {κ : ℝ} (hκ0 : 0 ≤ κ) {θ : E} {f : F} {w : ℕ → E}
    (hw : IsFP L S κ θ f w) (v : ℕ → E) (hv0 : v 0 = 0) (hvS : v S = 0) :
    Qfun L S κ θ f w ≤ Qfun L S κ θ f v := by
  have hS0 : 0 < S := by omega
  have := completed_square L hS hw (fun i => v i - w i) (by simp [hv0, hw.1]) (by simp [hvS, hw.2.1])
  have hv : (fun i => w i + (v i - w i)) = v := by funext i; abel
  rw [hv] at this
  rw [this]
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have h1 : 0 ≤ (1 / (2 * (S : ℝ))) * ∑ i ∈ range S, ‖(S : ℝ) • ((v (i + 1) - w (i + 1)) - (v i - w i))‖ ^ 2 :=
    by positivity
  have h2 : 0 ≤ (κ / S) * ∑ i ∈ Ioo 0 S, ‖L (v i - w i)‖ ^ 2 := by positivity
  linarith

open QuadBound in
/-- `Qfun` depends on `w` only through `w₀, …, w_S`. -/
theorem Qfun_congr {S : ℕ} (κ : ℝ) (θ : E) (f : F) {w w' : ℕ → E}
    (h : ∀ i, i ≤ S → w i = w' i) : Qfun L S κ θ f w = Qfun L S κ θ f w' := by
  unfold Qfun
  congr 1
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [h i (by omega), h (i + 1) (by omega)]
  · congr 1
    exact Sp_congr S fun i hi => by rw [h i hi]

open Classical in
/-- `Q_min := Q(w)` for the fixed point `w` (and `0` if there is none; there always is one). -/
noncomputable def Qmin (S : ℕ) (κ : ℝ) (θ : E) (f : F) : ℝ :=
  if h : ∃ w, IsFP L S κ θ f w then QuadBound.Qfun L S κ θ f (Classical.choose h) else 0

theorem Qmin_eq (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) {S : ℕ} (hS : 2 ≤ S) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 16) {θ : E} {f : F} {w : ℕ → E} (hw : IsFP L S κ θ f w) :
    Qmin L S κ θ f = QuadBound.Qfun L S κ θ f w := by
  have hS0 : 0 < S := by omega
  have hex : ∃ w, IsFP L S κ θ f w := ⟨w, hw⟩
  unfold Qmin
  simp only [hex, ↓reduceDIte]
  exact Qfun_congr L κ θ f fun i hi =>
    (fp_exists_unique L hL S hS0 κ hκ0 hκ1 θ f).2 _ _ (Classical.choose_spec hex) hw i hi

/-- **4 (minimiser).** `Q_min(f + Lθ, −θ) = Q_min(f, θ)`. -/
theorem Qmin_reverse (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) {S : ℕ} (hS : 2 ≤ S) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (θ : E) (f : F) :
    Qmin L S κ (-θ) (f + L θ) = Qmin L S κ θ f := by
  have hS0 : 0 < S := by omega
  obtain ⟨w, hw⟩ := (fp_exists_unique L hL S hS0 κ hκ0 hκ1 θ f).1
  obtain ⟨w', hw'⟩ := (fp_exists_unique L hL S hS0 κ hκ0 hκ1 (-θ) (f + L θ)).1
  rw [Qmin_eq L hL hS hκ0 hκ1 hw, Qmin_eq L hL hS hκ0 hκ1 hw']
  apply le_antisymm
  · -- Q'(w') ≤ Q'(w̃) = Q(w)
    have := Q_le_of_bdry L hS hκ0 hw' (fun i => w (S - i)) (by simpa using hw.2.1) (by simpa using hw.1)
    rwa [QuadMin.Qfun_reverse L S hS0 κ θ f w] at this
  · have := Q_le_of_bdry L hS hκ0 hw (fun i => w' (S - i)) (by simpa using hw'.2.1)
      (by simpa using hw'.1)
    have e := QuadMin.Qfun_reverse L S hS0 κ (-θ) (f + L θ) w'
    simp only [neg_neg, map_neg, add_neg_cancel_right] at e
    rwa [e] at this

/-! ## 5. The truncated series -/

/-- `(A h)_i = Σ_{j=1}^{S−1} g(i,j) L L* h_j`, as an endomorphism of sequences `ℕ → F`. -/
noncomputable def Aop (S : ℕ) : Module.End ℝ (ℕ → F) where
  toFun h := fun i => ∑ j ∈ Ioo 0 S, gr S i j • L (Ls L (h j))
  map_add' h h' := by
    funext i
    simp only [Pi.add_apply, map_add, smul_add, sum_add_distrib]
  map_smul' c h := by
    funext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_comm _ c, ← smul_sum]

theorem Aop_apply (S : ℕ) (h : ℕ → F) (i : ℕ) :
    Aop L S h i = ∑ j ∈ Ioo 0 S, gr S i j • L (Ls L (h j)) := rfl

/-- `f_i = f + (i/S) Lθ`. -/
noncomputable def fseq (S : ℕ) (θ : E) (f : F) : ℕ → F := fun i => f + ((i : ℝ) / S) • L θ

/-- `T_k(f,θ) = (1/S) Σ'_{i=0}^S ⟨f_i, (A^k f)_i⟩`. -/
noncomputable def Tk (S : ℕ) (θ : E) (f : F) (k : ℕ) : ℝ :=
  (1 / (S : ℝ)) * QuadBound.Sp S (fun i => inner ℝ (fseq L S θ f i) (((Aop L S) ^ k) (fseq L S θ f) i))

/-- `Q⁽ⁿ⁾ = ½‖θ‖² + κ Σ_{k ≤ n} (−2κ)^k T_k`. -/
noncomputable def Qn (S : ℕ) (κ : ℝ) (θ : E) (f : F) (n : ℕ) : ℝ :=
  (1 / 2) * ‖θ‖ ^ 2 + κ * ∑ k ∈ range (n + 1), (-(2 * κ)) ^ k * Tk L S θ f k

theorem Aop_congr (S : ℕ) {h h' : ℕ → F} (hh : ∀ i, i ≤ S → h i = h' i) (i : ℕ) :
    Aop L S h i = Aop L S h' i := by
  rw [Aop_apply, Aop_apply]
  refine sum_congr rfl fun j hj => ?_
  rw [hh j (mem_Ioo.1 hj).2.le]

theorem Aop_reverse (S : ℕ) {h h' : ℕ → F} (hh : ∀ i, i ≤ S → h' i = h (S - i))
    (i : ℕ) (hi : i ≤ S) : Aop L S h' i = Aop L S h (S - i) := by
  rw [Aop_apply, Aop_apply]
  have : ∑ j ∈ Ioo 0 S, gr S i j • L (Ls L (h' j)) =
      ∑ j ∈ Ioo 0 S, gr S (S - i) (S - j) • L (Ls L (h (S - j))) := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_Ioo.1 hj
    rw [hh j hj'.2.le, ← gr_refl S (S - i) (S - j) (by omega) (by omega)]
    simp only [Nat.sub_sub_self hi, Nat.sub_sub_self hj'.2.le]
  rw [this]
  refine sum_nbij' (fun j => S - j) (fun j => S - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; have := mem_Ioo.1 hj; exact mem_Ioo.2 ⟨by omega, by omega⟩
  · intro j hj; have := mem_Ioo.1 hj; exact mem_Ioo.2 ⟨by omega, by omega⟩
  · intro j hj; have := mem_Ioo.1 hj; omega
  · intro j hj; have := mem_Ioo.1 hj; omega
  · intro j hj; rfl

theorem fseq_reverse (S : ℕ) (hS : 0 < S) (θ : E) (f : F) (i : ℕ) (hi : i ≤ S) :
    fseq L S (-θ) (f + L θ) i = fseq L S θ f (S - i) := by
  unfold fseq
  have hSr : (S : ℝ) ≠ 0 := by positivity
  have : (((S - i : ℕ) : ℝ) / S) = 1 - (i : ℝ) / S := by
    rw [Nat.cast_sub hi]; field_simp
  rw [this]
  simp only [map_neg, smul_neg, sub_smul, one_smul]
  abel

theorem Apow_reverse (S : ℕ) (hS : 0 < S) (θ : E) (f : F) (k : ℕ) :
    ∀ i, i ≤ S → ((Aop L S) ^ k) (fseq L S (-θ) (f + L θ)) i =
      ((Aop L S) ^ k) (fseq L S θ f) (S - i) := by
  induction k with
  | zero =>
    intro i hi
    simpa using fseq_reverse L S hS θ f i hi
  | succ k ih =>
    intro i hi
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact Aop_reverse L S ih i hi

/-- **5(a).** `T_k(f + Lθ, −θ) = T_k(f, θ)` for each `k`. -/
theorem Tk_reverse (S : ℕ) (hS : 0 < S) (θ : E) (f : F) (k : ℕ) :
    Tk L S (-θ) (f + L θ) k = Tk L S θ f k := by
  unfold Tk
  congr 1
  set G : ℕ → ℝ := fun i => inner ℝ (fseq L S θ f i) (((Aop L S) ^ k) (fseq L S θ f) i) with hG
  have h1 : QuadBound.Sp S (fun i => inner ℝ (fseq L S (-θ) (f + L θ) i)
      (((Aop L S) ^ k) (fseq L S (-θ) (f + L θ)) i)) = QuadBound.Sp S (fun i => G (S - i)) := by
    refine Sp_congr S fun i hi => ?_
    rw [fseq_reverse L S hS θ f i hi, Apow_reverse L S hS θ f k i hi]
  rw [h1, Sp_reflect]

/-- `φ_i = f_i + L w_i`. -/
noncomputable def phi (S : ℕ) (θ : E) (f : F) (w : ℕ → E) : ℕ → F := fun i => fseq L S θ f i + L (w i)

theorem phi_eq {S : ℕ} (hS : 0 < S) {κ : ℝ} {θ : E} {f : F} {w : ℕ → E}
    (hw : IsFP L S κ θ f w) (i : ℕ) (hi : i ≤ S) :
    phi L S θ f w i = fseq L S θ f i + (-(2 * κ)) • Aop L S (phi L S θ f w) i := by
  unfold phi
  congr 1
  rw [fp_all L hS hw i hi, Rhs_eq, map_smul, map_sum, Aop_apply, smul_sum]
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

theorem Apow_congr (S : ℕ) {h h' : ℕ → F} (hh : ∀ i, i ≤ S → h i = h' i) (m : ℕ) :
    ∀ i, i ≤ S → ((Aop L S) ^ m) h i = ((Aop L S) ^ m) h' i := by
  induction m with
  | zero => intro i hi; simpa using hh i hi
  | succ m ih =>
    intro i _
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact Aop_congr L S ih i

/-- Neumann expansion with remainder, valid on `0 ≤ i ≤ S`. -/
theorem phi_expand {S : ℕ} (hS : 0 < S) {κ : ℝ} {θ : E} {f : F} {w : ℕ → E}
    (hw : IsFP L S κ θ f w) (n : ℕ) :
    ∀ i, i ≤ S → phi L S θ f w i =
      ∑ k ∈ range (n + 1), (-(2 * κ)) ^ k • ((Aop L S) ^ k) (fseq L S θ f) i +
        (-(2 * κ)) ^ (n + 1) • ((Aop L S) ^ (n + 1)) (phi L S θ f w) i := by
  induction n with
  | zero =>
    intro i hi
    simpa using phi_eq L hS hw i hi
  | succ n ih =>
    intro i hi
    rw [ih i hi]
    have hcongr : ∀ j, j ≤ S → phi L S θ f w j =
        (fseq L S θ f + (-(2 * κ)) • Aop L S (phi L S θ f w)) j := fun j hj => by
      simpa using phi_eq L hS hw j hj
    have h1 := Apow_congr L S hcongr (n + 1) i hi
    rw [h1, map_add, map_smul, Pi.add_apply, Pi.smul_apply, sum_range_succ _ (n + 1)]
    have : ((Aop L S) ^ (n + 1)) (Aop L S (phi L S θ f w)) = ((Aop L S) ^ (n + 2)) (phi L S θ f w) := by
      rw [show n + 2 = (n + 1) + 1 by rfl, pow_succ _ (n + 1), Module.End.mul_apply]
    rw [this, smul_add, smul_smul]
    have e : (-(2 * κ)) ^ (n + 1) * (-(2 * κ)) = (-(2 * κ)) ^ (n + 1 + 1) := by ring
    rw [e]
    abel

theorem Aop_norm_le (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) {S : ℕ} (hS : 0 < S) {B : ℝ} (hB : 0 ≤ B)
    {h : ℕ → F} (hh : ∀ j, j ≤ S → ‖h j‖ ≤ B) (i : ℕ) (hi : i ≤ S) : ‖Aop L S h i‖ ≤ B := by
  rw [Aop_apply]
  calc _ ≤ ∑ j ∈ Ioo 0 S, ‖gr S i j • L (Ls L (h j))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Ioo 0 S, gr S i j * (8 * B) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_Ioo.1 hj
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (gr_nonneg S i j hi hj'.2.le)]
      refine mul_le_mul_of_nonneg_left ?_ (gr_nonneg S i j hi hj'.2.le)
      calc ‖L (Ls L (h j))‖ ≤ 8 * ‖h j‖ := LLs_bound L hL _
        _ ≤ 8 * B := by nlinarith [hh j hj'.2.le]
    _ = (∑ j ∈ Ioo 0 S, gr S i j) * (8 * B) := by rw [sum_mul]
    _ ≤ (1 / 8) * (8 * B) := mul_le_mul_of_nonneg_right (gr_sum_Ioo_le S i hS hi) (by positivity)
    _ = B := by ring

theorem Apow_norm_le (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) {S : ℕ} (hS : 0 < S) {B : ℝ} (hB : 0 ≤ B)
    {h : ℕ → F} (hh : ∀ j, j ≤ S → ‖h j‖ ≤ B) (k : ℕ) :
    ∀ i, i ≤ S → ‖((Aop L S) ^ k) h i‖ ≤ B := by
  induction k with
  | zero => intro i hi; simpa using hh i hi
  | succ k ih =>
    intro i hi
    rw [pow_succ', Module.End.mul_apply]
    exact Aop_norm_le L hL hS hB ih i hi

theorem phi_bound (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) {S : ℕ} (hS : 0 < S) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 16) {θ : E} {f : F} {w : ℕ → E} (hw : IsFP L S κ θ f w) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, i ≤ S → ‖fseq L S θ f i‖ ≤ M) :
    ∀ i, i ≤ S → ‖phi L S θ f w i‖ ≤ 2 * M := by
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (range (S + 1)) (fun i => ‖phi L S θ f w i‖)
    ⟨0, by simp⟩
  have hi₀' : i₀ ≤ S := by have := mem_range.1 hi₀; omega
  have hmax' : ∀ i, i ≤ S → ‖phi L S θ f w i‖ ≤ ‖phi L S θ f w i₀‖ := fun i hi =>
    hmax i (mem_range.2 (by omega))
  have h1 := phi_eq L hS hw i₀ hi₀'
  have h2 := Aop_norm_le L hL hS (norm_nonneg (phi L S θ f w i₀)) hmax' i₀ hi₀'
  have h3 : ‖phi L S θ f w i₀‖ ≤ M + 2 * κ * ‖phi L S θ f w i₀‖ := by
    calc ‖phi L S θ f w i₀‖ = ‖fseq L S θ f i₀ + (-(2 * κ)) • Aop L S (phi L S θ f w) i₀‖ := by
          rw [← h1]
      _ ≤ ‖fseq L S θ f i₀‖ + ‖(-(2 * κ)) • Aop L S (phi L S θ f w) i₀‖ := norm_add_le _ _
      _ ≤ M + 2 * κ * ‖phi L S θ f w i₀‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        have := hM i₀ hi₀'
        nlinarith
  have h4 : ‖phi L S θ f w i₀‖ ≤ 2 * M := by nlinarith [norm_nonneg (phi L S θ f w i₀)]
  intro i hi
  exact (hmax' i hi).trans h4

theorem sp_sum_range (S : ℕ) (m : ℕ) (g : ℕ → ℕ → ℝ) :
    QuadBound.Sp S (fun i => ∑ k ∈ range m, g k i) = ∑ k ∈ range m, QuadBound.Sp S (g k) := by
  unfold QuadBound.Sp
  simp only [mul_sum]
  exact sum_comm

open QuadBound in
/-- At the fixed point: `Q(w) = ½‖θ‖² + (κ/S) Σ'_i ⟨f_i, φ_i⟩`. -/
theorem Qfp_eq {S : ℕ} (hS : 2 ≤ S) {κ : ℝ} {θ : E} {f : F} {w : ℕ → E}
    (hw : IsFP L S κ θ f w) :
    Qfun L S κ θ f w =
      (1 / 2) * ‖θ‖ ^ 2 + (κ / S) * Sp S (fun i => inner ℝ (fseq L S θ f i) (phi L S θ f w i)) := by
  have hS0 : 0 < S := by omega
  have hSr : (S : ℝ) ≠ 0 := by positivity
  have cz := cross_zero L hS hw w hw.1 hw.2.1
  have hsum : ∑ i ∈ range S, (w (i + 1) - w i) = 0 := by
    rw [sum_range_sub (fun i => w i), hw.2.1, hw.1, sub_zero]
  have hθ : ∑ i ∈ range S, inner ℝ θ ((S : ℝ) • (w (i + 1) - w i)) = 0 := by
    rw [← inner_sum, ← smul_sum, hsum]; simp
  have T1 : ∑ i ∈ range S, ‖θ + (S : ℝ) • (w (i + 1) - w i)‖ ^ 2 =
      S * ‖θ‖ ^ 2 + ∑ i ∈ range S, ‖(S : ℝ) • (w (i + 1) - w i)‖ ^ 2 := by
    have : ∀ i ∈ range S, ‖θ + (S : ℝ) • (w (i + 1) - w i)‖ ^ 2 =
        ‖θ‖ ^ 2 + 2 * inner ℝ θ ((S : ℝ) • (w (i + 1) - w i)) +
          ‖(S : ℝ) • (w (i + 1) - w i)‖ ^ 2 := fun i _ => norm_add_sq_real _ _
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, hθ]
    simp
  have T2 : ∑ i ∈ range S, inner ℝ (θ + (S : ℝ) • (w (i + 1) - w i)) ((S : ℝ) • (w (i + 1) - w i)) =
      ∑ i ∈ range S, ‖(S : ℝ) • (w (i + 1) - w i)‖ ^ 2 := by
    have : ∀ i ∈ range S, inner ℝ (θ + (S : ℝ) • (w (i + 1) - w i)) ((S : ℝ) • (w (i + 1) - w i)) =
        inner ℝ θ ((S : ℝ) • (w (i + 1) - w i)) + ‖(S : ℝ) • (w (i + 1) - w i)‖ ^ 2 := by
      intro i _
      rw [inner_add_left, real_inner_self_eq_norm_sq]
    rw [sum_congr rfl this, sum_add_distrib, hθ, zero_add]
  have hb : ∀ i : ℕ, f + L (((i : ℝ) / S) • θ + w i) = phi L S θ f w i := by
    intro i; unfold phi fseq; rw [map_add, map_smul, add_assoc]
  have hLw : ∀ i : ℕ, L (w i) = phi L S θ f w i - fseq L S θ f i := by
    intro i; unfold phi; abel
  simp only [hb, hLw] at cz
  have hY : Sp S (fun i => inner ℝ (phi L S θ f w i) (phi L S θ f w i - fseq L S θ f i)) =
      Sp S (fun i => ‖phi L S θ f w i‖ ^ 2) -
        Sp S (fun i => inner ℝ (fseq L S θ f i) (phi L S θ f w i)) := by
    have : (fun i => inner ℝ (phi L S θ f w i) (phi L S θ f w i - fseq L S θ f i)) =
        fun i => ‖phi L S θ f w i‖ ^ 2 + (-1) * inner ℝ (fseq L S θ f i) (phi L S θ f w i) := by
      funext i
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]; ring
    rw [this, sp_add, sp_smul]; ring
  rw [T2, hY] at cz
  unfold Qfun
  simp only [hb]
  rw [T1]
  set X := ∑ i ∈ range S, ‖(S : ℝ) • (w (i + 1) - w i)‖ ^ 2
  set Z := Sp S (fun i => ‖phi L S θ f w i‖ ^ 2)
  set W := Sp S (fun i => inner ℝ (fseq L S θ f i) (phi L S θ f w i))
  field_simp at cz ⊢
  linear_combination cz

open QuadBound in
/-- **5(b).** `|Q_min − Q⁽ⁿ⁾| ≤ 2κ (2κ)^{n+1} M²`, where `M` bounds `‖f_i‖` for `0 ≤ i ≤ S`
(take `M = max_i ‖f_i‖`). -/
theorem Qmin_series_bound (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) {S : ℕ} (hS : 2 ≤ S) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (θ : E) (f : F) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, i ≤ S → ‖fseq L S θ f i‖ ≤ M) (n : ℕ) :
    |Qmin L S κ θ f - Qn L S κ θ f n| ≤ 2 * κ * (2 * κ) ^ (n + 1) * M ^ 2 := by
  have hS0 : 0 < S := by omega
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  obtain ⟨w, hw⟩ := (fp_exists_unique L hL S hS0 κ hκ0 hκ1 θ f).1
  rw [Qmin_eq L hL hS hκ0 hκ1 hw, Qfp_eq L hS hw]
  unfold Qn Tk
  set R : ℕ → F := fun i => (-(2 * κ)) ^ (n + 1) • ((Aop L S) ^ (n + 1)) (phi L S θ f w) i with hR
  have hsplit : Sp S (fun i => inner ℝ (fseq L S θ f i) (phi L S θ f w i)) =
      ∑ k ∈ range (n + 1), (-(2 * κ)) ^ k *
        Sp S (fun i => inner ℝ (fseq L S θ f i) (((Aop L S) ^ k) (fseq L S θ f) i)) +
      Sp S (fun i => inner ℝ (fseq L S θ f i) (R i)) := by
    have h1 : Sp S (fun i => inner ℝ (fseq L S θ f i) (phi L S θ f w i)) =
        Sp S (fun i => ∑ k ∈ range (n + 1), (-(2 * κ)) ^ k *
            inner ℝ (fseq L S θ f i) (((Aop L S) ^ k) (fseq L S θ f) i) +
          inner ℝ (fseq L S θ f i) (R i)) := by
      refine Sp_congr S fun i hi => ?_
      rw [phi_expand L hS0 hw n i hi, inner_add_right, inner_sum]
      simp only [hR, inner_smul_right]
    rw [h1, sp_add, sp_sum_range]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← sp_smul]
  rw [hsplit]
  have hbound : ∀ i, i ≤ S → |inner ℝ (fseq L S θ f i) (R i)| ≤ 2 * M ^ 2 * (2 * κ) ^ (n + 1) := by
    intro i hi
    have hphi := phi_bound L hL hS0 hκ0 hκ1 hw hM0 hM
    have hA := Apow_norm_le L hL hS0 (by positivity : 0 ≤ 2 * M) hphi (n + 1) i hi
    calc |inner ℝ (fseq L S θ f i) (R i)| ≤ ‖fseq L S θ f i‖ * ‖R i‖ := abs_real_inner_le_norm _ _
      _ ≤ M * ((2 * κ) ^ (n + 1) * (2 * M)) := by
        refine mul_le_mul (hM i hi) ?_ (norm_nonneg _) hM0
        rw [hR]
        simp only
        rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hA (by positivity)
      _ = 2 * M ^ 2 * (2 * κ) ^ (n + 1) := by ring
  set c : ℝ := 2 * M ^ 2 * (2 * κ) ^ (n + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hup : Sp S (fun i => inner ℝ (fseq L S θ f i) (R i)) ≤ S * c := by
    rw [← sp_const S hS0 c]
    exact sp_mono S fun i hi => (le_abs_self _).trans (hbound i hi)
  have hlo : -(S * c) ≤ Sp S (fun i => inner ℝ (fseq L S θ f i) (R i)) := by
    have : Sp S (fun _ => -c) = -(S * c) := by rw [sp_const S hS0]; ring
    rw [← this]
    exact sp_mono S fun i hi => by
      have := (abs_le.1 (hbound i hi)).1; simpa using this
  have e : (1 / 2) * ‖θ‖ ^ 2 + κ / S *
        (∑ k ∈ range (n + 1), (-(2 * κ)) ^ k *
          Sp S (fun i => inner ℝ (fseq L S θ f i) (((Aop L S) ^ k) (fseq L S θ f) i)) +
        Sp S (fun i => inner ℝ (fseq L S θ f i) (R i))) -
      ((1 / 2) * ‖θ‖ ^ 2 + κ * ∑ k ∈ range (n + 1), (-(2 * κ)) ^ k *
        (1 / (S : ℝ) * Sp S (fun i => inner ℝ (fseq L S θ f i)
          (((Aop L S) ^ k) (fseq L S θ f) i)))) =
      κ / S * Sp S (fun i => inner ℝ (fseq L S θ f i) (R i)) := by
    have : ∑ k ∈ range (n + 1), (-(2 * κ)) ^ k * (1 / (S : ℝ) * Sp S (fun i => inner ℝ (fseq L S θ f i)
          (((Aop L S) ^ k) (fseq L S θ f) i))) =
        (1 / (S : ℝ)) * ∑ k ∈ range (n + 1), (-(2 * κ)) ^ k *
          Sp S (fun i => inner ℝ (fseq L S θ f i) (((Aop L S) ^ k) (fseq L S θ f) i)) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; ring
    rw [this]; ring
  rw [e, abs_le]
  constructor
  · have : -(2 * κ * (2 * κ) ^ (n + 1) * M ^ 2) = κ / S * (-(S * c)) := by
      rw [hc]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hlo (by positivity)
  · have : 2 * κ * (2 * κ) ^ (n + 1) * M ^ 2 = κ / S * (S * c) := by
      rw [hc]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hup (by positivity)

/-- **5(b), limit.** `Q⁽ⁿ⁾ → Q_min`. -/
theorem Qn_tendsto (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) {S : ℕ} (hS : 2 ≤ S) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (θ : E) (f : F) :
    Filter.Tendsto (fun n => Qn L S κ θ f n) Filter.atTop (nhds (Qmin L S κ θ f)) := by
  set M : ℝ := ∑ i ∈ range (S + 1), ‖fseq L S θ f i‖ with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hM : ∀ i, i ≤ S → ‖fseq L S θ f i‖ ≤ M := fun i hi =>
    single_le_sum (f := fun i => ‖fseq L S θ f i‖) (fun j _ => norm_nonneg _)
      (mem_range.2 (by omega))
  have hlt : 2 * κ < 1 := by linarith
  have hpow : Filter.Tendsto (fun n : ℕ => 2 * κ * (2 * κ) ^ (n + 1) * M ^ 2) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 2 * κ) hlt).comp
      (Filter.tendsto_add_atTop_nat 1)
    have h2 := (this.const_mul (2 * κ)).mul_const (M ^ 2)
    simpa using h2
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hpow
  rw [dist_comm, Real.dist_eq]
  exact Qmin_series_bound L hL hS hκ0 hκ1 θ f hM0 hM n

end fp

end QuadMin
end UVLean
