/- Reply 27, B3: the sum over cells of the truncated source.  No `sorry`. -/
import LongTable.S11aa12

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor} [∀ i, NeZero (n' i)]

theorem g_total_bound (N : ℕ) (hN : 2 ≤ N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    [∀ i, NeZero (n' i / N)] (R : ℕ) (hRN : R + 1 ≤ N) (W : ℝ) (hW : 8 ≤ W) (r : ℕ) (c0 : Cube.CS n' N)
    (a : Link (cn n' N) → ℝ) (M B : ℝ) (hM : 0 ≤ M)
    (hA : ∀ q, Cube.cdc q c0 ≤ r + 3 → ∑ u ∈ plaqsOf N q, dT (Atil N a) u ^ 2 ≤ 12 * M ^ 2)
    (hout : (2 * (r : ℝ) + 7) ^ 3 * (3 * ((N : ℝ) + 1) ^ 3) * B ^ 2 *
        Real.exp (-(2 * ((r : ℝ) - 1) / W)) ≤ W ^ 3 * M ^ 2) :
    ∑ u : Site n' × Fin 3,
      ((if Cube.dst u.1 (cellRoot N c0) + 1 < r * N then
          Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 * dT (Atil N a) u ^ 2 else 0) +
       (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R ∧
          ¬ (Cube.dst u.1 (cellRoot N c0) + 1 < r * N) then
         Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 * B ^ 2 else 0)) ≤
      1545 * W ^ 3 * M ^ 2 := by
  have hN0 : 0 < N := by omega
  have hW0 : 0 < W := by linarith
  set g : Site n' × Fin 3 → ℝ := fun u =>
      ((if Cube.dst u.1 (cellRoot N c0) + 1 < r * N then
          Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 * dT (Atil N a) u ^ 2 else 0) +
       (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R ∧
          ¬ (Cube.dst u.1 (cellRoot N c0) + 1 < r * N) then
         Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 * B ^ 2 else 0)) with hg
  have hg0 : ∀ u, 0 ≤ g u := fun u => by
    simp only [hg]
    have h1 : 0 ≤ (if Cube.dst u.1 (cellRoot N c0) + 1 < r * N then
          Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 * dT (Atil N a) u ^ 2 else 0) := by
      split_ifs <;> positivity
    have h2 : 0 ≤ (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R ∧
          ¬ (Cube.dst u.1 (cellRoot N c0) + 1 < r * N) then
         Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 * B ^ 2 else 0) := by
      split_ifs <;> positivity
    linarith
  -- the support
  have hsupp : ∀ u, u ∉ plaqsY N (Ball N (r + 3) c0) → g u = 0 := by
    intro u hu
    by_contra hne
    apply hu
    have hDu : Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R := by
      by_contra hDn
      apply hne
      have h1 : ¬ (Cube.dst u.1 (cellRoot N c0) + 1 < r * N) := fun h => hDn (inner_D N r R u _ h)
      simp only [hg]
      rw [if_neg h1, if_neg (fun h : _ ∧ _ => hDn h.1)]; simp
    have hdst : Cube.dst u.1 (cellRoot N c0) ≤ (r + 2) * N + 1 := by
      have : (r + 2) * N = (r + 1) * N + N := by ring
      omega
    have hq := own_cdc_le N hN hd c0 (u.1, (0 : Fin 3)) (r + 2) hdst
    unfold plaqsY
    rw [Finset.mem_biUnion]
    exact ⟨csS (n := cn n' N) N u.1, (mem_Ball N _ c0 _).2 hq, own_plaq N hN0 hd u⟩
  have hs1 : ∑ u : Site n' × Fin 3, g u = ∑ u ∈ plaqsY N (Ball N (r + 3) c0), g u := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hsupp u hu)
  have hs2 := sum_plaqsY_le N (Ball N (r + 3) c0) g hg0
  have hcell : ∀ q ∈ Ball N (r + 3) c0, ∑ u ∈ plaqsOf N q, g u ≤
      36 * M ^ 2 * Real.exp (-(2 * (Cube.cdc q c0 : ℝ) / W)) +
        3 * ((N : ℝ) + 1) ^ 3 * B ^ 2 * Real.exp (-(2 * ((r : ℝ) - 1) / W)) := by
    intro q hq
    refine le_trans ?_ (cell_g_bound N hN hd hge W hW r c0 q a M B hM ((mem_Ball N _ c0 _).1 hq)
      (hA q ((mem_Ball N _ c0 _).1 hq)))
    refine Finset.sum_le_sum (fun u _ => ?_)
    simp only [hg]
    refine add_le_add le_rfl ?_
    by_cases h1 : Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R ∧
          ¬ (Cube.dst u.1 (cellRoot N c0) + 1 < r * N)
    · have h2 : Cube.dst u.1 (cellRoot N c0) + 1 ≥ r * N := not_lt.mp h1.2
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]
      split_ifs <;> positivity
  have hsum1 : ∑ q ∈ Ball N (r + 3) c0, Real.exp (-(2 * (Cube.cdc q c0 : ℝ) / W)) ≤ (7 * (W / 2)) ^ 3 := by
    have e : ∑ q ∈ Ball N (r + 3) c0, Real.exp (-(2 * (Cube.cdc q c0 : ℝ) / W)) =
        ∑ q ∈ Ball N (r + 3) c0, Real.exp (-(Cube.cdc q c0 : ℝ) / (W / 2)) := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      congr 1; field_simp
    rw [e]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => (Real.exp_pos _).le)).trans (lat_sum c0 (W / 2) (by linarith))
  have hcard : ((Ball N (r + 3) c0).card : ℝ) ≤ (2 * (r : ℝ) + 7) ^ 3 := by
    have h := cdc_ball_card (N := N) c0 (r + 3)
    have e : Ball N (r + 3) c0 = Finset.univ.filter (fun c' : Cube.CS n' N => Cube.cdc c0 c' ≤ r + 3) := by
      ext c'
      simp only [mem_Ball, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Cube.cdc_symm]
    rw [e]
    refine h.trans (le_of_eq ?_)
    push_cast; ring
  calc ∑ u : Site n' × Fin 3, g u = ∑ u ∈ plaqsY N (Ball N (r + 3) c0), g u := hs1
    _ ≤ ∑ q ∈ Ball N (r + 3) c0, ∑ u ∈ plaqsOf N q, g u := hs2
    _ ≤ ∑ q ∈ Ball N (r + 3) c0, (36 * M ^ 2 * Real.exp (-(2 * (Cube.cdc q c0 : ℝ) / W)) +
        3 * ((N : ℝ) + 1) ^ 3 * B ^ 2 * Real.exp (-(2 * ((r : ℝ) - 1) / W))) := Finset.sum_le_sum hcell
    _ = 36 * M ^ 2 * ∑ q ∈ Ball N (r + 3) c0, Real.exp (-(2 * (Cube.cdc q c0 : ℝ) / W)) +
        ((Ball N (r + 3) c0).card : ℝ) *
          (3 * ((N : ℝ) + 1) ^ 3 * B ^ 2 * Real.exp (-(2 * ((r : ℝ) - 1) / W))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 36 * M ^ 2 * (7 * (W / 2)) ^ 3 + (2 * (r : ℝ) + 7) ^ 3 *
          (3 * ((N : ℝ) + 1) ^ 3 * B ^ 2 * Real.exp (-(2 * ((r : ℝ) - 1) / W))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hsum1 (by positivity)) ?_
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 1545 * W ^ 3 * M ^ 2 := by
        have : (2 * (r : ℝ) + 7) ^ 3 * (3 * ((N : ℝ) + 1) ^ 3 * B ^ 2 * Real.exp (-(2 * ((r : ℝ) - 1) / W))) =
            (2 * (r : ℝ) + 7) ^ 3 * (3 * ((N : ℝ) + 1) ^ 3) * B ^ 2 * Real.exp (-(2 * ((r : ℝ) - 1) / W)) := by ring
        rw [this]
        have hW3 : 0 ≤ W ^ 3 * M ^ 2 := by positivity
        nlinarith [hout, hW3]

end Blk
end Lat3
end UVLean
