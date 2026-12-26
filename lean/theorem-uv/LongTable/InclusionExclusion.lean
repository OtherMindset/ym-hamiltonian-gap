/- Theorem UV, module 3: Lemma D8 (inclusion-exclusion), abstract form.
  The geometric reduction (g(B ∩ Y) depends on the cell c only through min(l, r)) belongs to module
  `Lattice`; here only the finite sums are treated. -/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace UVLean

/-- One direction of D8: the signed sum over the box positions that contain the cell c.
`l₁`, `l₂` are the numbers of cells to the left and right of c; `l₁ + l₂ = M - 1` for s = 0
and `M - 2` for s = 1. -/
def inc1 (M : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range M, F i (M - 1 - i) - ∑ i ∈ range (M - 1), F i (M - 2 - i)

/-- `F` sees only min(l, r) in each argument. -/
def Sat (r : ℕ) (F : ℕ → ℕ → ℝ) : Prop := ∀ a b, F a b = F (min a r) (min b r)

theorem tele (f : ℕ → ℝ) (t : ℕ) : ∑ j ∈ range t, (f (t - j) - f (t - 1 - j)) = f t - f 0 := by
  have h1 : ∑ j ∈ range t, (f (t - 1 - j + 1) - f (t - 1 - j)) = ∑ j ∈ range t, (f (j + 1) - f j) :=
    Finset.sum_range_reflect (fun j => f (j + 1) - f j) t
  rw [Finset.sum_range_sub (fun j => f j) t] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun j hj => ?_
  have : t - 1 - j + 1 = t - j := by have := Finset.mem_range.1 hj; omega
  rw [this]

theorem inc1_eq {r M : ℕ} (hM : 2 * r + 2 ≤ M) {F : ℕ → ℕ → ℝ} (hF : Sat r F) :
    inc1 M F = F r r := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = r + t := ⟨m - r, by omega⟩
  have ht : r + 1 ≤ t := by omega
  unfold inc1
  have e1 : r + t + 1 - 1 = r + t := by omega
  have e2 : r + t + 1 - 2 = r + t - 1 := by omega
  rw [e1, e2, Finset.sum_range_succ, Nat.sub_self]
  -- the terms with i < r cancel; the rest telescope
  have hD : ∀ i ∈ range (r + t), F i (r + t - i) - F i (r + t - 1 - i) =
      if i < r then 0 else F r (t - (i - r)) - F r (t - 1 - (i - r)) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    split_ifs with h
    · rw [hF i (r + t - i), hF i (r + t - 1 - i)]
      have h1 : min (r + t - i) r = r := by omega
      have h2 : min (r + t - 1 - i) r = r := by omega
      rw [h1, h2, sub_self]
    · have hmi : min i r = r := by omega
      rw [hF i (r + t - i), hF i (r + t - 1 - i), hmi]
      have h1 : r + t - i = t - (i - r) := by omega
      have h2 : r + t - 1 - i = t - 1 - (i - r) := by omega
      rw [h1, h2]
      rw [hF r (t - (i - r)), hF r (t - 1 - (i - r))]
      simp
  have hsum : ∑ i ∈ range (r + t), (F i (r + t - i) - F i (r + t - 1 - i)) = F r t - F r 0 := by
    rw [Finset.sum_congr rfl hD, Finset.sum_range_add]
    have h0 : ∑ i ∈ range r, (if i < r then (0:ℝ) else F r (t - (i - r)) - F r (t - 1 - (i - r))) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.1 hi]
    have h1 : ∑ j ∈ range t, (if r + j < r then (0:ℝ) else
        F r (t - (r + j - r)) - F r (t - 1 - (r + j - r))) = F r t - F r 0 := by
      rw [← tele (F r) t]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : ¬ (r + j < r) := by omega
      simp [hj]
    rw [h0, h1, zero_add]
  have hs := Finset.sum_sub_distrib (s := range (r + t)) (fun i => F i (r + t - i))
    (fun i => F i (r + t - 1 - i))
  have h4 : F (r + t) 0 = F r 0 := by
    rw [hF (r + t) 0]; simp
  have h5 : F r t = F r r := by
    rw [hF r t]; simp [min_eq_right (show r ≤ t by omega)]
  linarith

/-- **Lemma D8, three directions.** The sum over the positions `(y, s)` of the boxes `B_{y,s}` that
contain `c`, with sign `(-1)^{|s|}`, factors into three one-dimensional sums, one per direction, with
`(l₁, l₂)` the numbers of cells on the two sides of `c`. If `G` sees each `l` only through `min l r`
and `M ≥ 3r + 3`, the sum is `G(r,r,r,r,r,r)`. -/
def inc3 (M : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  inc1 M fun a₁ b₁ => inc1 M fun a₂ b₂ => inc1 M fun a₃ b₃ => G a₁ b₁ a₂ b₂ a₃ b₃

theorem inc3_eq {r M : ℕ} (hM : 3 * r + 3 ≤ M) {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ}
    (hG : ∀ a₁ b₁ a₂ b₂ a₃ b₃, G a₁ b₁ a₂ b₂ a₃ b₃ =
      G (min a₁ r) (min b₁ r) (min a₂ r) (min b₂ r) (min a₃ r) (min b₃ r)) :
    inc3 M G = G r r r r r r := by
  have hM' : 2 * r + 2 ≤ M := by omega
  unfold inc3
  -- the last variable pair, then the middle one, then the first
  have h3 : ∀ a₁ b₁ a₂ b₂, (inc1 M fun a₃ b₃ => G a₁ b₁ a₂ b₂ a₃ b₃) = G a₁ b₁ a₂ b₂ r r :=
    fun a₁ b₁ a₂ b₂ => inc1_eq hM' fun a b => by
      have e1 := hG a₁ b₁ a₂ b₂ a b
      have e2 := hG a₁ b₁ a₂ b₂ (min a r) (min b r)
      simp only [min_assoc, min_self] at e2
      exact e1.trans e2.symm
  have h2 : ∀ a₁ b₁, (inc1 M fun a₂ b₂ => G a₁ b₁ a₂ b₂ r r) = G a₁ b₁ r r r r :=
    fun a₁ b₁ => inc1_eq hM' fun a b => by
      have e1 := hG a₁ b₁ a b r r
      have e2 := hG a₁ b₁ (min a r) (min b r) r r
      simp only [min_assoc, min_self] at e1 e2
      exact e1.trans e2.symm
  have h1 : (inc1 M fun a₁ b₁ => G a₁ b₁ r r r r) = G r r r r r r :=
    inc1_eq hM' fun a b => by
      have e1 := hG a b r r r r
      simp only [min_self] at e1
      exact e1
  simp only [h3, h2, h1]

/-! ## Other totals (a face or an edge in place of the cell)

In a direction transverse to a face or an edge the totals are `n + 1` (s = 0) and `n` (s = 1),
`n = M - 1`; this is `inc1 (n + 2)`. -/

/-- Totals `n + 1` and `n`. -/
def incT (n : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n + 2), F i (n + 1 - i) - ∑ i ∈ range (n + 1), F i (n - i)

theorem incT_eq {r n : ℕ} (hn : 2 * r ≤ n) {F : ℕ → ℕ → ℝ} (hF : Sat r F) : incT n F = F r r := by
  have h := inc1_eq (M := n + 2) (by omega) hF
  unfold inc1 at h
  have e1 : n + 2 - 1 = n + 1 := by omega
  have e2 : n + 2 - 2 = n := by omega
  simp only [e1, e2] at h
  exact h

/-- Three directions with their own totals `M₁, M₂, M₃`. -/
def inc3g (M₁ M₂ M₃ : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  inc1 M₁ fun a₁ b₁ => inc1 M₂ fun a₂ b₂ => inc1 M₃ fun a₃ b₃ => G a₁ b₁ a₂ b₂ a₃ b₃

/-- Saturation in all six arguments. -/
def Sat6 (r : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ a₁ b₁ a₂ b₂ a₃ b₃, G a₁ b₁ a₂ b₂ a₃ b₃ =
    G (min a₁ r) (min b₁ r) (min a₂ r) (min b₂ r) (min a₃ r) (min b₃ r)

theorem inc3g_eq {r M₁ M₂ M₃ : ℕ} (h₁ : 2 * r + 2 ≤ M₁) (h₂ : 2 * r + 2 ≤ M₂) (h₃ : 2 * r + 2 ≤ M₃)
    {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (hG : Sat6 r G) : inc3g M₁ M₂ M₃ G = G r r r r r r := by
  unfold inc3g
  have e3 : ∀ a₁ b₁ a₂ b₂, (inc1 M₃ fun a₃ b₃ => G a₁ b₁ a₂ b₂ a₃ b₃) = G a₁ b₁ a₂ b₂ r r :=
    fun a₁ b₁ a₂ b₂ => inc1_eq h₃ fun a b => by
      have e1 := hG a₁ b₁ a₂ b₂ a b
      have e2 := hG a₁ b₁ a₂ b₂ (min a r) (min b r)
      simp only [min_assoc, min_self] at e2
      exact e1.trans e2.symm
  have e2 : ∀ a₁ b₁, (inc1 M₂ fun a₂ b₂ => G a₁ b₁ a₂ b₂ r r) = G a₁ b₁ r r r r :=
    fun a₁ b₁ => inc1_eq h₂ fun a b => by
      have e1 := hG a₁ b₁ a b r r
      have e2 := hG a₁ b₁ (min a r) (min b r) r r
      simp only [min_assoc, min_self] at e1 e2
      exact e1.trans e2.symm
  have e1 : (inc1 M₁ fun a₁ b₁ => G a₁ b₁ r r r r) = G r r r r r r :=
    inc1_eq h₁ fun a b => by
      have e1 := hG a b r r r r
      simp only [min_self] at e1
      exact e1
  simp only [e3, e2, e1]

/-! ## With an error

If `G` is saturated only up to `e`, the identity holds up to `8 M₁ M₂ M₃ e` (the text has `16 M³ e`). -/

theorem inc1_bound {M : ℕ} {F : ℕ → ℕ → ℝ} {e : ℝ} (hF : ∀ a b, |F a b| ≤ e) :
    |inc1 M F| ≤ 2 * M * e := by
  have he : 0 ≤ e := (abs_nonneg _).trans (hF 0 0)
  have h1 : |∑ i ∈ range M, F i (M - 1 - i)| ≤ M * e := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range M, |F i (M - 1 - i)| ≤ ∑ _i ∈ range M, e := Finset.sum_le_sum fun i _ => hF _ _
      _ = M * e := by simp
  have h2 : |∑ i ∈ range (M - 1), F i (M - 2 - i)| ≤ M * e := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range (M - 1), |F i (M - 2 - i)| ≤ ∑ _i ∈ range (M - 1), e :=
          Finset.sum_le_sum fun i _ => hF _ _
      _ = (M - 1 : ℕ) * e := by simp
      _ ≤ M * e := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 1) he
  unfold inc1
  calc |∑ i ∈ range M, F i (M - 1 - i) - ∑ i ∈ range (M - 1), F i (M - 2 - i)|
      ≤ |∑ i ∈ range M, F i (M - 1 - i)| + |∑ i ∈ range (M - 1), F i (M - 2 - i)| := abs_sub _ _
    _ ≤ 2 * M * e := by linarith

theorem inc1_sub (M : ℕ) (F F' : ℕ → ℕ → ℝ) : inc1 M (fun a b => F a b - F' a b) = inc1 M F - inc1 M F' := by
  unfold inc1
  simp only [Finset.sum_sub_distrib]
  ring

theorem inc3g_sub (M₁ M₂ M₃ : ℕ) (G G' : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    inc3g M₁ M₂ M₃ (fun a₁ b₁ a₂ b₂ a₃ b₃ => G a₁ b₁ a₂ b₂ a₃ b₃ - G' a₁ b₁ a₂ b₂ a₃ b₃) =
      inc3g M₁ M₂ M₃ G - inc3g M₁ M₂ M₃ G' := by
  unfold inc3g
  rw [← inc1_sub]
  congr 1; funext a₁ b₁
  rw [← inc1_sub]
  congr 1; funext a₂ b₂
  rw [← inc1_sub]

theorem inc3g_bound {M₁ M₂ M₃ : ℕ} {H : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} {e : ℝ}
    (hH : ∀ a₁ b₁ a₂ b₂ a₃ b₃, |H a₁ b₁ a₂ b₂ a₃ b₃| ≤ e) :
    |inc3g M₁ M₂ M₃ H| ≤ 8 * M₁ * M₂ * M₃ * e := by
  have h3 : ∀ a₁ b₁ a₂ b₂, |inc1 M₃ fun a₃ b₃ => H a₁ b₁ a₂ b₂ a₃ b₃| ≤ 2 * M₃ * e :=
    fun a₁ b₁ a₂ b₂ => inc1_bound fun a b => hH _ _ _ _ _ _
  have h2 : ∀ a₁ b₁, |inc1 M₂ fun a₂ b₂ => inc1 M₃ fun a₃ b₃ => H a₁ b₁ a₂ b₂ a₃ b₃| ≤ 2 * M₂ * (2 * M₃ * e) :=
    fun a₁ b₁ => inc1_bound fun a b => h3 _ _ _ _
  have h1 := inc1_bound (M := M₁) (F := fun a₁ b₁ => inc1 M₂ fun a₂ b₂ => inc1 M₃ fun a₃ b₃ => H a₁ b₁ a₂ b₂ a₃ b₃)
    fun a b => h2 a b
  unfold inc3g
  calc _ ≤ 2 * M₁ * (2 * M₂ * (2 * M₃ * e)) := h1
    _ = 8 * M₁ * M₂ * M₃ * e := by ring

/-- **D8 with an error.** If `|G - G ∘ min| ≤ e` everywhere, the signed sum is within `8 M₁ M₂ M₃ e`
of `G(r, …, r)`. -/
theorem inc3g_eq_approx {r M₁ M₂ M₃ : ℕ} (h₁ : 2 * r + 2 ≤ M₁) (h₂ : 2 * r + 2 ≤ M₂)
    (h₃ : 2 * r + 2 ≤ M₃) {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} {e : ℝ}
    (hG : ∀ a₁ b₁ a₂ b₂ a₃ b₃, |G a₁ b₁ a₂ b₂ a₃ b₃ -
      G (min a₁ r) (min b₁ r) (min a₂ r) (min b₂ r) (min a₃ r) (min b₃ r)| ≤ e) :
    |inc3g M₁ M₂ M₃ G - G r r r r r r| ≤ 8 * M₁ * M₂ * M₃ * e := by
  set G' : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a₁ b₁ a₂ b₂ a₃ b₃ =>
    G (min a₁ r) (min b₁ r) (min a₂ r) (min b₂ r) (min a₃ r) (min b₃ r) with hG'
  have hs : Sat6 r G' := by
    intro a₁ b₁ a₂ b₂ a₃ b₃
    simp only [hG', min_assoc, min_self]
  have h1 := inc3g_eq h₁ h₂ h₃ hs
  have h2 : G' r r r r r r = G r r r r r r := by simp [hG']
  have h3 := inc3g_bound (M₁ := M₁) (M₂ := M₂) (M₃ := M₃)
    (H := fun a₁ b₁ a₂ b₂ a₃ b₃ => G a₁ b₁ a₂ b₂ a₃ b₃ - G' a₁ b₁ a₂ b₂ a₃ b₃) hG
  rw [inc3g_sub, h1, h2] at h3
  exact h3

end UVLean

#print axioms UVLean.inc1_eq
#print axioms UVLean.inc3_eq
#print axioms UVLean.incT_eq
#print axioms UVLean.inc3g_eq
#print axioms UVLean.inc3g_eq_approx

