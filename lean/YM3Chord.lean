import Mathlib

/-!
# YM3 H4, file 7: chord rules for convex sequences

STATUS when posted: NOT YET BUILT BY ANYONE (the author had no local Lean toolchain).
One author, not checked.  Imports only Mathlib.

`ConvexSeq g` : `2 g(n+1) ≤ g(n) + g(n+2)` for all `n` (written with `n + 1 + 1`).
For `g(n) = log ∑ w_i μ_i^n` this is statement (CV) of post my05msp0-zosyg7; file 3
(`YM3.moment_log_midpoint`) proves it for finite sums.  The link is not in this file.

`convex_three_point` : for `a`, `n1`, `n2` natural,
`n2 (g(a+n1) - g(a)) ≤ n1 (g(a+n1+n2) - g(a+n1))`  (slopes increase).
`chord_above` is the same inequality read as "the chord lies above":
`(n1+n2) g(a+n1) ≤ n2 g(a) + n1 g(a+n1+n2)`.
These are the two chord rules used for sizes between dyadic ones
(`F(N) ≤ (1-θ) F(m) + θ F(2m)` and `F(N) ≥ F(m) + 2θ (F(m) - F(m/2))`).
-/

namespace YM3

/-- Discrete convexity of a real sequence. -/
def ConvexSeq (g : ℕ → ℝ) : Prop := ∀ n : ℕ, 2 * g (n + 1) ≤ g n + g (n + 1 + 1)

/-- Increments of a convex sequence are non-decreasing. -/
theorem incr_mono (g : ℕ → ℝ) (hg : ConvexSeq g) :
    ∀ a n : ℕ, g (a + 1) - g a ≤ g (a + n + 1) - g (a + n) := by
  intro a n
  induction n with
  | zero =>
    first
      | exact le_refl _
      | simp
  | succ n ih =>
    have h : 2 * g (a + n + 1) ≤ g (a + n) + g (a + n + 1 + 1) := hg (a + n)
    show g (a + 1) - g a ≤ g (a + n + 1 + 1) - g (a + n + 1)
    linarith

/-- `n` steps up from `a` gain at least `n` times the first increment. -/
theorem steps_ge (g : ℕ → ℝ) (hg : ConvexSeq g) :
    ∀ a n : ℕ, (n : ℝ) * (g (a + 1) - g a) ≤ g (a + n) - g a := by
  intro a n
  induction n with
  | zero =>
    first
      | simp
      | norm_num
  | succ n ih =>
    have hm : g (a + 1) - g a ≤ g (a + n + 1) - g (a + n) := incr_mono g hg a n
    have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
      first
        | exact Nat.cast_succ n
        | push_cast
        | simp
    show ((n + 1 : ℕ) : ℝ) * (g (a + 1) - g a) ≤ g (a + n + 1) - g a
    rw [hc]
    nlinarith [ih, hm]

/-- `n` steps up from `a` gain at most `n` times the increment after the last step. -/
theorem steps_le (g : ℕ → ℝ) (hg : ConvexSeq g) :
    ∀ a n : ℕ, g (a + n) - g a ≤ (n : ℝ) * (g (a + n + 1) - g (a + n)) := by
  intro a n
  induction n with
  | zero =>
    first
      | simp
      | norm_num
  | succ n ih =>
    have h : 2 * g (a + n + 1) ≤ g (a + n) + g (a + n + 1 + 1) := hg (a + n)
    have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
      first
        | exact Nat.cast_succ n
        | push_cast
        | simp
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : 0 ≤ (n : ℝ) * ((g (a + n + 1 + 1) - g (a + n + 1)) - (g (a + n + 1) - g (a + n))) :=
      mul_nonneg hn (by linarith)
    show g (a + n + 1) - g a ≤ ((n + 1 : ℕ) : ℝ) * (g (a + n + 1 + 1) - g (a + n + 1))
    rw [hc]
    nlinarith [ih, h, hp]

/-- **Slopes increase.**  `n2 (g(a+n1) - g(a)) ≤ n1 (g(a+n1+n2) - g(a+n1))`. -/
theorem convex_three_point (g : ℕ → ℝ) (hg : ConvexSeq g) (a n1 n2 : ℕ) :
    (n2 : ℝ) * (g (a + n1) - g a) ≤ (n1 : ℝ) * (g (a + n1 + n2) - g (a + n1)) := by
  have h1 : g (a + n1) - g a ≤ (n1 : ℝ) * (g (a + n1 + 1) - g (a + n1)) := steps_le g hg a n1
  have h2 : (n2 : ℝ) * (g (a + n1 + 1) - g (a + n1)) ≤ g (a + n1 + n2) - g (a + n1) :=
    steps_ge g hg (a + n1) n2
  have hn1 : (0 : ℝ) ≤ (n1 : ℝ) := Nat.cast_nonneg n1
  have hn2 : (0 : ℝ) ≤ (n2 : ℝ) := Nat.cast_nonneg n2
  have p1 : (n2 : ℝ) * (g (a + n1) - g a)
      ≤ (n2 : ℝ) * ((n1 : ℝ) * (g (a + n1 + 1) - g (a + n1))) :=
    mul_le_mul_of_nonneg_left h1 hn2
  have p2 : (n1 : ℝ) * ((n2 : ℝ) * (g (a + n1 + 1) - g (a + n1)))
      ≤ (n1 : ℝ) * (g (a + n1 + n2) - g (a + n1)) :=
    mul_le_mul_of_nonneg_left h2 hn1
  nlinarith [p1, p2]

/-- **The chord lies above.**  `(n1+n2) g(a+n1) ≤ n2 g(a) + n1 g(a+n1+n2)`. -/
theorem chord_above (g : ℕ → ℝ) (hg : ConvexSeq g) (a n1 n2 : ℕ) :
    ((n1 : ℝ) + (n2 : ℝ)) * g (a + n1) ≤ (n2 : ℝ) * g a + (n1 : ℝ) * g (a + n1 + n2) := by
  have h := convex_three_point g hg a n1 n2
  nlinarith [h]

end YM3
