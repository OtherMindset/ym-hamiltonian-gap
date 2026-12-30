/- Reply 27, B3: weights on cells, and the union bound over cells.  No `sorry`. -/
import LongTable.S11aa9

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor} [∀ i, NeZero (n' i)]

theorem sum_plaqsY_le (N : ℕ) [∀ i, NeZero (n' i / N)] (Y : Finset (Cube.CS n' N))
    (f : Site n' × Fin 3 → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∑ u ∈ plaqsY N Y, f u ≤ ∑ q ∈ Y, ∑ u ∈ plaqsOf N q, f u := by
  calc ∑ u ∈ plaqsY N Y, f u
      ≤ ∑ u ∈ plaqsY N Y, ∑ q ∈ Y, (if u ∈ plaqsOf N q then f u else 0) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        unfold plaqsY at hu
        obtain ⟨q, hq, huq⟩ := Finset.mem_biUnion.mp hu
        refine le_trans ?_ (Finset.single_le_sum (f := fun q => if u ∈ plaqsOf N q then f u else 0)
          (fun _ _ => by split_ifs <;> simp [hf u]) hq)
        simp [huq]
    _ = ∑ q ∈ Y, ∑ u ∈ plaqsY N Y, (if u ∈ plaqsOf N q then f u else 0) := Finset.sum_comm
    _ = ∑ q ∈ Y, ∑ u ∈ plaqsOf N q, f u := by
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [← Finset.sum_filter]
        congr 1
        ext u
        simp only [Finset.mem_filter]
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨Finset.mem_biUnion.mpr ⟨q, hq, h⟩, h⟩

theorem w_sq_cell (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    [∀ i, NeZero (n' i / N)] (W : ℝ) (hW : 8 ≤ W) (c0 q : Cube.CS n' N)
    (u : Site n' × Fin 3) (hu : u ∈ plaqsOf N q) :
    Real.exp (-((Cube.dst u.1 (cellRoot N c0) : ℝ) / (N * W))) ^ 2 ≤
      3 * Real.exp (-(2 * (Cube.cdc q c0 : ℝ) / W)) := by
  have hW0 : 0 < W := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := plaq_root_dst N hN hd hge q u hu
  have h2 := root_root_ge N hN hd hge q c0
  have h3 := Cube.dst_tri (cellRoot N q) u.1 (cellRoot N c0)
  have h4 := Cube.dst_symm (cellRoot N q) u.1
  have h5 : N * Cube.cdc q c0 ≤ Cube.dst u.1 (cellRoot N c0) + 3 * N := by omega
  have h5r : (N : ℝ) * (Cube.cdc q c0 : ℝ) ≤ (Cube.dst u.1 (cellRoot N c0) : ℝ) + 3 * N := by exact_mod_cast h5
  set d : ℝ := (Cube.dst u.1 (cellRoot N c0) : ℝ) with hd'
  set cc : ℝ := (Cube.cdc q c0 : ℝ) with hcc
  have hsq : Real.exp (-(d / (N * W))) ^ 2 = Real.exp (-(2 * d / (N * W))) := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have key : -(2 * d / (N * W)) = (-(2 * cc / W) + 6 / W) - (2 * (d + 3 * N - N * cc)) / (N * W) := by
    field_simp; ring
  have hnn : 0 ≤ (2 * (d + 3 * N - N * cc)) / (N * W) := by
    apply div_nonneg
    · linarith
    · positivity
  have h6 : (6 : ℝ) / W ≤ 3 / 4 := by
    rw [div_le_iff₀ hW0]; linarith
  have h7 : Real.exp (6 / W) ≤ 3 := by
    calc Real.exp (6 / W) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  rw [hsq]
  calc Real.exp (-(2 * d / (N * W))) ≤ Real.exp (-(2 * cc / W) + 6 / W) :=
        Real.exp_le_exp.mpr (by rw [key]; linarith)
    _ = Real.exp (-(2 * cc / W)) * Real.exp (6 / W) := by rw [← Real.exp_add]
    _ ≤ Real.exp (-(2 * cc / W)) * 3 :=
        mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
    _ = 3 * Real.exp (-(2 * cc / W)) := by ring

end Blk
end Lat3
end UVLean
