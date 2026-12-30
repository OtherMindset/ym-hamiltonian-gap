/- Reply 27, B3: the per-cell bound of the truncated source.  No `sorry`. -/
import LongTable.S11aa11

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor} [∀ i, NeZero (n' i)]

theorem w_sq_outer (N : ℕ) (hN : 0 < N) (W : ℝ) (hW0 : 0 < W) (r : ℕ) (d : ℕ)
    (h : r * N ≤ d + 1) :
    Real.exp (-((d : ℝ) / (N * W))) ^ 2 ≤ Real.exp (-(2 * ((r : ℝ) - 1) / W)) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hr : (r : ℝ) * N ≤ d + 1 := by exact_mod_cast h
  have hd : ((r : ℝ) - 1) * N ≤ d := by nlinarith
  rw [pow_two, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have : 2 * ((r : ℝ) - 1) / W ≤ (d : ℝ) / (N * W) + (d : ℝ) / (N * W) := by
    rw [← two_mul, mul_div_assoc', div_le_div_iff₀ hW0 (by positivity)]
    nlinarith
  linarith

theorem cell_g_bound (N : ℕ) (hN : 2 ≤ N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    [∀ i, NeZero (n' i / N)] (W : ℝ) (hW : 8 ≤ W) (r : ℕ) (c0 q : Cube.CS n' N)
    (a : Link (cn n' N) → ℝ) (M B : ℝ) (hM : 0 ≤ M) (hq : Cube.cdc q c0 ≤ r + 3)
    (hA : ∑ u ∈ plaqsOf N q, dT (Atil N a) u ^ 2 ≤ 12 * M ^ 2) :
    ∑ u ∈ plaqsOf N q,
      ((if Cube.dst u.1 (cellRoot N c0) + 1 < r * N then
          Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 * dT (Atil N a) u ^ 2 else 0) +
       (if Cube.dst u.1 (cellRoot N c0) + 1 ≥ r * N then
          Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 * B ^ 2 else 0)) ≤
      36 * M ^ 2 * Real.exp (-(2 * (Cube.cdc q c0 : ℝ) / W)) +
        3 * ((N : ℝ) + 1) ^ 3 * B ^ 2 * Real.exp (-(2 * ((r : ℝ) - 1) / W)) := by
  have hN0 : 0 < N := by omega
  have hW0 : 0 < W := by linarith
  rw [Finset.sum_add_distrib]
  have h1 : ∑ u ∈ plaqsOf N q, (if Cube.dst u.1 (cellRoot N c0) + 1 < r * N then
          Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 * dT (Atil N a) u ^ 2 else 0) ≤
      36 * M ^ 2 * Real.exp (-(2 * (Cube.cdc q c0 : ℝ) / W)) := by
    calc _ ≤ ∑ u ∈ plaqsOf N q, 3 * Real.exp (-(2 * (Cube.cdc q c0 : ℝ) / W)) * dT (Atil N a) u ^ 2 := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hwu := w_sq_cell N hN0 hd hge W hW c0 q u hu
          split_ifs
          · exact mul_le_mul_of_nonneg_right hwu (sq_nonneg _)
          · positivity
      _ = 3 * Real.exp (-(2 * (Cube.cdc q c0 : ℝ) / W)) * ∑ u ∈ plaqsOf N q, dT (Atil N a) u ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 3 * Real.exp (-(2 * (Cube.cdc q c0 : ℝ) / W)) * (12 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by ring
  have h2 : ∑ u ∈ plaqsOf N q, (if Cube.dst u.1 (cellRoot N c0) + 1 ≥ r * N then
          Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 * B ^ 2 else 0) ≤
      3 * ((N : ℝ) + 1) ^ 3 * B ^ 2 * Real.exp (-(2 * ((r : ℝ) - 1) / W)) := by
    calc _ ≤ ∑ u ∈ plaqsOf N q, Real.exp (-(2 * ((r : ℝ) - 1) / W)) * B ^ 2 := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          split_ifs with hh
          · exact mul_le_mul_of_nonneg_right (w_sq_outer N hN0 W hW0 r _ hh) (sq_nonneg _)
          · positivity
      _ = (plaqsOf N q).card * (Real.exp (-(2 * ((r : ℝ) - 1) / W)) * B ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * ((N : ℝ) + 1) ^ 3) * (Real.exp (-(2 * ((r : ℝ) - 1) / W)) * B ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := plaqsOf_card N q
          exact_mod_cast this
      _ = _ := by ring
  linarith

end Blk
end Lat3
end UVLean
