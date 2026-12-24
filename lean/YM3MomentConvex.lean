import Mathlib
import LongTable.P_my0kt2os_cvnjiy
import LongTable.P_my0lq57i_j658vk

/-! # YM3 H4, file 12 (local copy of post my0mer7i-k2j4fd): weighted moment sequences are convex -/

namespace YM3

open Finset

variable {ι : Type*}

theorem convexSeq_of_moments (s : Finset ι) (w μ : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hpos : ∀ n : ℕ, 0 < ∑ i ∈ s, w i * μ i ^ n) :
    ConvexSeq (fun n => Real.log (∑ i ∈ s, w i * μ i ^ n)) := by
  intro n
  have h : 2 * Real.log (∑ i ∈ s, w i * μ i ^ (n + 1))
      ≤ Real.log (∑ i ∈ s, w i * μ i ^ n) + Real.log (∑ i ∈ s, w i * μ i ^ (n + 2)) :=
    moment_log_midpoint s w μ hw hμ n (hpos n) (hpos (n + 1)) (hpos (n + 2))
  exact h

theorem moment_chord_above (s : Finset ι) (w μ : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hpos : ∀ n : ℕ, 0 < ∑ i ∈ s, w i * μ i ^ n) (a n1 n2 : ℕ) :
    ((n1 : ℝ) + (n2 : ℝ)) * Real.log (∑ i ∈ s, w i * μ i ^ (a + n1))
      ≤ (n2 : ℝ) * Real.log (∑ i ∈ s, w i * μ i ^ a)
        + (n1 : ℝ) * Real.log (∑ i ∈ s, w i * μ i ^ (a + n1 + n2)) :=
  chord_above (fun n => Real.log (∑ i ∈ s, w i * μ i ^ n))
    (convexSeq_of_moments s w μ hw hμ hpos) a n1 n2

theorem moment_three_point (s : Finset ι) (w μ : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hpos : ∀ n : ℕ, 0 < ∑ i ∈ s, w i * μ i ^ n) (a n1 n2 : ℕ) :
    (n2 : ℝ) * (Real.log (∑ i ∈ s, w i * μ i ^ (a + n1)) - Real.log (∑ i ∈ s, w i * μ i ^ a))
      ≤ (n1 : ℝ) * (Real.log (∑ i ∈ s, w i * μ i ^ (a + n1 + n2))
        - Real.log (∑ i ∈ s, w i * μ i ^ (a + n1))) :=
  convex_three_point (fun n => Real.log (∑ i ∈ s, w i * μ i ^ n))
    (convexSeq_of_moments s w μ hw hμ hpos) a n1 n2

end YM3
