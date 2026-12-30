/- Reply 27, B3: the size of the source on the cut region.  No `sorry`. -/
import LongTable.S11aa8
import LongTable.S11c2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor} [∀ i, NeZero (n' i)]

theorem own_cdc (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) [∀ i, NeZero (n' i / N)]
    (c0 : Cube.CS n' N) (l : Link n') :
    N * Cube.cdc (csS (n := cn n' N) N l.1) c0 ≤ Cube.dst l.1 (cellRoot N c0) + N :=
  cell_far N hN hd _ c0 l (own_link N hN hd l)

theorem own_cdc_le (N : ℕ) (hN : 2 ≤ N) (hd : ∀ i, N ∣ n' i) [∀ i, NeZero (n' i / N)]
    (c0 : Cube.CS n' N) (l : Link n') (a : ℕ) (h : Cube.dst l.1 (cellRoot N c0) ≤ a * N + 1) :
    Cube.cdc (csS (n := cn n' N) N l.1) c0 ≤ a + 1 := by
  have := own_cdc N (by omega) hd c0 l
  by_contra hh; push Not at hh
  have : N * (a + 2) ≤ N * Cube.cdc (csS (n := cn n' N) N l.1) c0 := Nat.mul_le_mul_left N (by omega)
  nlinarith

theorem J_outer_bound (N : ℕ) (hN : 2 ≤ N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    [∀ i, NeZero (n' i / N)] (R : ℕ) (hRN : R + 1 ≤ N)
    (r : ℕ) (c0 : Cube.CS n' N) (K : ℝ) (hK : 0 ≤ K)
    (hfb : ∀ l : Link n', ∀ X ∈ Efree (n' := n') N, ∀ M : ℝ, 0 ≤ M →
      (∀ u ∈ pcell (n' := n') N (csS (n := cn n' N) N l.1), |dT X u| ≤ M) → |X l| ≤ K * M)
    (a : Link (cn n' N) → ℝ) (xt : Link n' → ℝ) (hxt : XS N Finset.univ xt)
    (htr : ∀ u, dT xt u = dT (Atil N a) u - dT (asharp N a) u)
    (M Pφ : ℝ) (hM : 0 ≤ M) (hP : 0 ≤ Pφ)
    (hA : ∀ q, Cube.cdc q c0 ≤ r + 3 → ∑ u ∈ plaqsOf N q, dT (Atil N a) u ^ 2 ≤ 12 * M ^ 2)
    (hφ : ∀ q, Cube.cdc q c0 ≤ r + 3 → ∀ u ∈ plaqsOf N q, |dT (asharp N a) u| ≤ Pφ)
    (u : Site n' × Fin 3) (hu : Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R) :
    |dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u| ≤ 4 * K * (4 * M + Pφ) + Pφ := by
  have hN0 : 0 < N := by omega
  have h4 := n4_of N hN0 hd hge
  have hT : |dT (cutF N (Ball N r c0) xt) u| ≤ 4 * (K * (4 * M + Pφ)) := by
    refine dT_abs_le N hN0 hd hge _ _ u (fun l hl => ?_)
    have hcut : |cutF N (Ball N r c0) xt l| ≤ |xt l| := by
      unfold cutF; split_ifs
      · simp
      · exact le_rfl
    refine hcut.trans ?_
    have hl1 : Cube.dst l.1 (cellRoot N c0) ≤ ((r + 2) * N) + 1 := by
      have := Cube.dst_tri l.1 u.1 (cellRoot N c0)
      nlinarith
    have hq := own_cdc_le N hN hd c0 l (r + 2) hl1
    refine hfb l xt (fun l' hl' => hxt.1 l' hl') (4 * M + Pφ) (by positivity) (fun u' hu' => ?_)
    have hu'q := pcell_sub_plaqsOf N _ u' hu'
    rw [htr u']
    have e1 : |dT (Atil N a) u'| ≤ 4 * M := by
      have h1 := hA _ (by omega)
      have h2 : dT (Atil N a) u' ^ 2 ≤ ∑ u ∈ plaqsOf N (csS (n := cn n' N) N l.1), dT (Atil N a) u ^ 2 :=
        Finset.single_le_sum (f := fun u => dT (Atil N a) u ^ 2) (fun _ _ => sq_nonneg _) hu'q
      exact abs_le_of_sq_le_sq (by nlinarith) (by positivity)
    have e2 := hφ _ (by omega) u' hu'q
    calc |dT (Atil N a) u' - dT (asharp N a) u'| ≤ |dT (Atil N a) u'| + |dT (asharp N a) u'| := abs_sub _ _
      _ ≤ 4 * M + Pφ := by linarith
  have hq : Cube.cdc (csS (n := cn n' N) N (u.1, (planeDirs u.2).1).1) c0 ≤ r + 3 := by
    refine own_cdc_le N hN hd c0 (u.1, (planeDirs u.2).1) (r + 2) ?_
    show Cube.dst u.1 (cellRoot N c0) ≤ (r + 2) * N + 1
    nlinarith
  have hq' : Cube.cdc (csS (n := cn n' N) N u.1) c0 ≤ r + 3 := hq
  have e3 := hφ _ hq' u (own_plaq N hN0 hd u)
  calc |dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u|
      ≤ |dT (cutF N (Ball N r c0) xt) u| + |dT (asharp N a) u| := abs_add_le _ _
    _ ≤ 4 * K * (4 * M + Pφ) + Pφ := by linarith

end Blk
end Lat3
end UVLean
