/- Reply 27, B3: the flat claim (scalar, one colour, V = 1).  No `sorry`.

For a coarse link field `a`, `S = B_r(c0)`, `x ∈ 𝓧_S` stationary for the source `dT a^♯`, and `M`
bounding the faces of the cells within `r+3` of `c0` (hypotheses `hA`, `hφ`), the sum of
`(dT x + dT a^♯)²` over the plaquettes of the closed cells within 1 of `c0` is `≤ C κ⁴ W³ M²`,
provided the outside term `hout` is small. -/
import LongTable.S11aa13

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

set_option maxHeartbeats 1600000 in
theorem flat_claim : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N →
    ∀ κ : ℝ, 1 ≤ κ → ∀ (c0 : Cube.CS n' N) (r : ℕ), 3 ≤ r → (∀ i, 2 * ((r + 1) * N) ≤ n' i) →
    ∀ (m : (Site n' × Fin 3) → (Site n' × Fin 3) → ℝ),
    (∀ u v, m u v = m v u) → (∀ u v, R < Cube.dst u.1 v.1 → m u v = 0) →
    (∀ F, κ⁻¹ * Decay.dotP (plaqsY N Finset.univ) F F ≤
        Decay.dotP (plaqsY N Finset.univ) F (Decay.mulP (plaqsY N Finset.univ) m F)) →
    (∀ F, Decay.dotP (plaqsY N Finset.univ) F (Decay.mulP (plaqsY N Finset.univ) m F) ≤
        κ * Decay.dotP (plaqsY N Finset.univ) F F) →
    ∀ K : ℝ, 0 ≤ K →
    (∀ l : Link n', ∀ X ∈ Efree (n' := n') N, ∀ M : ℝ, 0 ≤ M →
      (∀ u ∈ pcell (n' := n') N (csS (n := cn n' N) N l.1), |dT X u| ≤ M) → |X l| ≤ K * M) →
    ∀ (a : Link (cn n' N) → ℝ) (x : Link n' → ℝ), XS N (Ball N r c0) x →
    (∀ y, XS N (Ball N r c0) y → Decay.dotP (plaqsY N Finset.univ) (dT y)
        (Decay.mulP (plaqsY N Finset.univ) m (fun u => dT x u + dT (asharp N a) u)) = 0) →
    ∀ M Pφ : ℝ, 0 ≤ M → 0 ≤ Pφ →
    (∀ q, Cube.cdc q c0 ≤ r + 3 → ∑ u ∈ plaqsOf N q, dT (Atil N a) u ^ 2 ≤ 12 * M ^ 2) →
    (∀ q, Cube.cdc q c0 ≤ r + 3 → ∀ u ∈ plaqsOf N q, |dT (asharp N a) u| ≤ Pφ) →
    ∀ W : ℝ, C0 * κ ^ 2 * Real.log (2 * N) ≤ W →
    (2 * (r : ℝ) + 7) ^ 3 * (3 * ((N : ℝ) + 1) ^ 3) * (4 * K * (4 * M + Pφ) + Pφ) ^ 2 *
        Real.exp (-(2 * ((r : ℝ) - 1) / W)) ≤ W ^ 3 * M ^ 2 →
    ∑ u ∈ plaqsY N (Ball N 1 c0), (dT x u + dT (asharp N a) u) ^ 2 ≤ 810000 * κ ^ 4 * W ^ 3 * M ^ 2 := by
  obtain ⟨C1, hC1, hflat⟩ := flat_decay
  refine ⟨C1 + 8, by linarith, ?_⟩
  intro n' _ N _ hN2 hd h4 R hR hRN κ hκ c0 r hr hbig m hsym hrange hlow hup K hK hfb a x hx hst
    M Pφ hM hP hA hφ W hW hout
  have hN0 : 0 < N := by omega
  have hL1 : 1 ≤ Real.log (2 * N) := log_ge_one hN2
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
  have hW8 : 8 ≤ W := by
    have : (C1 + 8) * 1 * 1 ≤ (C1 + 8) * κ ^ 2 * Real.log (2 * N) := by
      have h1 : (C1 + 8) * 1 ≤ (C1 + 8) * κ ^ 2 := mul_le_mul_of_nonneg_left hκ2 (by linarith)
      exact mul_le_mul h1 hL1 (by norm_num) (by positivity)
    linarith
  have hWC : C1 * κ ^ 2 * Real.log (2 * N) ≤ W := by
    have : 0 ≤ 8 * κ ^ 2 * Real.log (2 * N) := by positivity
    nlinarith
  have hW0 : 0 < W := by linarith
  have hR2 : R + 1 ≤ N := by
    rcases Nat.lt_or_ge R 2 with h | h
    · omega
    · have h3 : 2 ^ 3 ≤ R ^ 3 := Nat.pow_le_pow_left h 3
      have h4' : R ^ 4 = R * R ^ 3 := by ring
      have h8 : 8 * R ≤ R ^ 4 := by rw [h4']; nlinarith
      omega
  obtain ⟨xt, hxt, htr⟩ := flat_trial N hN0 hd h4 a
  have hX'S : XS N (Ball N r c0) (cutF N (Ball N r c0) xt) := cutF_XS N _ xt hxt
  have hw : Cube.WeightOK N W (fun z : Site n' => Real.exp (-((Cube.dst z (cellRoot N c0) : ℝ) / (N * W)))) :=
    expw_ok N hN0 W hW0 (cellRoot N c0)
  have hDy : ∀ y, XS N (Ball N r c0) y → ∀ u v, dT y u ≠ 0 → m u v ≠ 0 →
      (fun v : Site n' × Fin 3 => Cube.dst v.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R) v := fun y hy u v hu hm =>
    hD_geom N hN0 hd h4 R r hbig c0 m hrange y hy u v hu hm
  have hfd := hflat n' N hN2 hd h4 R hR hRN κ hκ (Ball N r c0) m hsym hrange hlow hup a x
    (cutF N (Ball N r c0) xt) hx hX'S hst
    (fun v : Site n' × Fin 3 => Cube.dst v.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R) hDy W hWC _ hw
  have hSJ : ∑ u : Site n' × Fin 3, Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
      (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R then
        -(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u) else 0) ^ 2 ≤ 1545 * W ^ 3 * M ^ 2 := by
    refine le_trans (Finset.sum_le_sum (fun u _ => J_pointwise N hN2 hd h4 R hR2 r hbig c0 K hK hfb a xt hxt htr
      M Pφ hM hP hA hφ _ (fun z => Real.exp_pos _) u)) ?_
    exact g_total_bound N hN2 hd h4 R hR2 W hW8 r c0 a M _ hM hA hout
  -- the plaquettes of the cells within 1 of c0
  have hZ : ∀ u ∈ plaqsY N (Ball N 1 c0),
      (dT x u + dT (asharp N a) u) ^ 2 ≤
        8 * (Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          dT (fun l => x l - cutF N (Ball N r c0) xt l) u ^ 2) +
        8 * (Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R then
            -(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u) else 0) ^ 2) := by
    intro u hu
    unfold plaqsY at hu
    obtain ⟨q, hq, huq⟩ := Finset.mem_biUnion.mp hu
    have hq1 := (mem_Ball N 1 c0 q).1 hq
    have h1 := plaq_root_dst N hN0 hd h4 q u huq
    have h2 := root_root_le N hN0 hd h4 q c0
    have h3 := Cube.dst_tri u.1 (cellRoot N q) (cellRoot N c0)
    have h5 : N * Cube.cdc q c0 ≤ N * 1 := Nat.mul_le_mul_left N hq1
    have hd4 : Cube.dst u.1 (cellRoot N c0) ≤ 4 * N := by omega
    have hDu : Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R := by
      have : 4 * N ≤ (r + 1) * N := Nat.mul_le_mul_right N (by omega)
      omega
    rw [if_pos hDu]
    have hwlow : 1 / 2 ≤ Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) := by
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
      have hdr : (Cube.dst u.1 (cellRoot N c0) : ℝ) ≤ 4 * N := by exact_mod_cast hd4
      have hq : (Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have := Real.add_one_le_exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W)))
      linarith
    set e := Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) with he
    have he2 : 1 / 4 ≤ e ^ 2 := by nlinarith
    have hdec : dT x u + dT (asharp N a) u = dT (fun l => x l - cutF N (Ball N r c0) xt l) u -
        (-(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u)) := by
      unfold dT; ring
    rw [hdec]
    set A := dT (fun l => x l - cutF N (Ball N r c0) xt l) u
    set J := -(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u)
    have hA2 : 2 * A ^ 2 ≤ 8 * (e ^ 2 * A ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg A) (sub_nonneg.2 he2)]
    have hJ2 : 2 * J ^ 2 ≤ 8 * (e ^ 2 * J ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg J) (sub_nonneg.2 he2)]
    nlinarith [sq_nonneg (A + J)]
  have hnn : ∀ u : Site n' × Fin 3, 0 ≤ 8 * (Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          dT (fun l => x l - cutF N (Ball N r c0) xt l) u ^ 2) +
        8 * (Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R then
            -(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u) else 0) ^ 2) := fun u => by positivity
  have hκ4 : 1 ≤ κ ^ 4 := by nlinarith
  have hSJ0 : 0 ≤ 1545 * W ^ 3 * M ^ 2 := by positivity
  calc ∑ u ∈ plaqsY N (Ball N 1 c0), (dT x u + dT (asharp N a) u) ^ 2
      ≤ ∑ u ∈ plaqsY N (Ball N 1 c0), (8 * (Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          dT (fun l => x l - cutF N (Ball N r c0) xt l) u ^ 2) +
        8 * (Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R then
            -(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u) else 0) ^ 2)) := Finset.sum_le_sum hZ
    _ ≤ ∑ u : Site n' × Fin 3, (8 * (Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          dT (fun l => x l - cutF N (Ball N r c0) xt l) u ^ 2) +
        8 * (Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R then
            -(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u) else 0) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hnn u)
    _ = 8 * ∑ u : Site n' × Fin 3, Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          dT (fun l => x l - cutF N (Ball N r c0) xt l) u ^ 2 +
        8 * ∑ u : Site n' × Fin 3, Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R then
            -(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u) else 0) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 8 * (64 * κ ^ 4 * ∑ u : Site n' × Fin 3, Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R then
            -(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u) else 0) ^ 2) +
        8 * ∑ u : Site n' × Fin 3, Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R then
            -(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u) else 0) ^ 2 := by
        have hfd' : ∑ u : Site n' × Fin 3, Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
            dT (fun l => x l - cutF N (Ball N r c0) xt l) u ^ 2 ≤ 64 * κ ^ 4 *
            ∑ u : Site n' × Fin 3, Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R then
            -(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u) else 0) ^ 2 := by
          convert hfd
        exact add_le_add (mul_le_mul_of_nonneg_left hfd' (by norm_num : (0:ℝ) ≤ 8)) le_rfl
    _ ≤ 810000 * κ ^ 4 * W ^ 3 * M ^ 2 := by
        set T := ∑ u : Site n' × Fin 3, Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 *
          (if Cube.dst u.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R then
            -(dT (cutF N (Ball N r c0) xt) u + dT (asharp N a) u) else 0) ^ 2 with hT
        have hT0 : 0 ≤ T := Finset.sum_nonneg (fun u _ => by positivity)
        have h1 : (512 * κ ^ 4 + 8) * T ≤ 520 * κ ^ 4 * T := by nlinarith
        have h2 : 520 * κ ^ 4 * T ≤ 520 * κ ^ 4 * (1545 * W ^ 3 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hSJ (by positivity)
        nlinarith

end Blk
end Lat3
end UVLean
