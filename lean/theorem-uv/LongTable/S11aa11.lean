/- Reply 27, B3: pointwise bound for the truncated source.  No `sorry`. -/
import LongTable.S11aa10

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor} [∀ i, NeZero (n' i)]

theorem inner_D (N r R : ℕ) (u : Site n' × Fin 3) (root : Site n')
    (hu : Cube.dst u.1 root + 1 < r * N) : Cube.dst u.1 root ≤ (r + 1) * N + 1 + R := by
  have : (r + 1) * N = r * N + N := by ring
  omega

theorem J_pointwise (N : ℕ) (hN : 2 ≤ N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    [∀ i, NeZero (n' i / N)] (R : ℕ) (hRN : R + 1 ≤ N)
    (r : ℕ) (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (c0 : Cube.CS n' N) (K : ℝ) (hK : 0 ≤ K)
    (hfb : ∀ l : Link n', ∀ X ∈ Efree (n' := n') N, ∀ M : ℝ, 0 ≤ M →
      (∀ u ∈ pcell (n' := n') N (csS (n := cn n' N) N l.1), |dT X u| ≤ M) → |X l| ≤ K * M)
    (a : Link (cn n' N) → ℝ) (xt : Link n' → ℝ) (hxt : XS N Finset.univ xt)
    (htr : ∀ u, dT xt u = dT (Atil N a) u - dT (asharp N a) u)
    (M Pφ : ℝ) (hM : 0 ≤ M) (hP : 0 ≤ Pφ)
    (hA : ∀ q, Cube.cdc q c0 ≤ r + 3 → ∑ u ∈ plaqsOf N q, dT (Atil N a) u ^ 2 ≤ 12 * M ^ 2)
    (hφ : ∀ q, Cube.cdc q c0 ≤ r + 3 → ∀ u ∈ plaqsOf N q, |dT (asharp N a) u| ≤ Pφ)
    (w : Site n' → ℝ) (hw0 : ∀ z, 0 < w z) (u : Site n' × Fin 3) :
    w u.1 ^ 2 * (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R then
        -(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u) else 0) ^ 2 ≤
      (if Cube.dst u.1 (cellRoot N c0) + 1 < r * N then w u.1 ^ 2 * dT (Atil N a) u ^ 2 else 0) +
      (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R ∧
          ¬ (Cube.dst u.1 (cellRoot N c0) + 1 < r * N) then
        w u.1 ^ 2 * (4 * K * (4 * M + Pφ) + Pφ) ^ 2 else 0) := by
  have hN0 : 0 < N := by omega
  have h0 : 0 ≤ w u.1 ^ 2 := sq_nonneg _
  by_cases hDu : Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R
  · by_cases hin : Cube.dst u.1 (cellRoot N c0) + 1 < r * N
    · have hJ : dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u = dT (Atil N a) u := by
        rw [J_inner N hN0 hd hge r hbig c0 xt u hin, htr u]; ring
      rw [if_pos hDu, if_pos hin, hJ, neg_sq]
      have : 0 ≤ (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R ∧
          ¬ (Cube.dst u.1 (cellRoot N c0) + 1 < r * N) then
        w u.1 ^ 2 * (4 * K * (4 * M + Pφ) + Pφ) ^ 2 else 0) := by
        split_ifs <;> positivity
      linarith
    · have hb := J_outer_bound N hN hd hge R hRN r c0 K hK hfb a xt hxt htr M Pφ hM hP hA hφ u hDu
      rw [if_pos hDu, if_neg hin, if_pos ⟨hDu, hin⟩]
      have hJb : (-(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u)) ^ 2 ≤
          (4 * K * (4 * M + Pφ) + Pφ) ^ 2 := by
        rw [neg_sq]; exact sq_le_sq' (by linarith [(abs_le.mp hb).1]) (by linarith [(abs_le.mp hb).2])
      nlinarith [mul_le_mul_of_nonneg_left hJb h0]
  · rw [if_neg hDu]
    have : ¬ (Cube.dst u.1 (cellRoot N c0) + 1 < r * N) := fun h => hDu (inner_D N r R u _ h)
    rw [if_neg this]
    simp only [if_neg (fun h : _ ∧ _ => hDu h.1)]
    simp

end Blk
end Lat3
end UVLean
