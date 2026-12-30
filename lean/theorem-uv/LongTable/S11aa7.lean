/- Reply 27, B3: counting and distance helpers for the flat claim.  No `sorry`. -/
import LongTable.S11aa6
import LongTable.Loc15
import LongTable.S11r7
import LongTable.Loc1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor} [∀ i, NeZero (n' i)]

theorem cellRoot_eq_iota (N : ℕ) [∀ i, NeZero (n' i / N)] (c : Cube.CS n' N) :
    cellRoot N c = Cube.iota N c 0 := by
  funext i
  simp [cellRoot, Cube.iota]

theorem plaqsOf_card (N : ℕ) (q : Cube.CS n' N) : (plaqsOf N q).card ≤ 3 * (N + 1) ^ 3 := by
  unfold plaqsOf
  refine Finset.card_image_le.trans ?_
  unfold bp
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product]
  have : (Vf N).card = (N + 1) ^ 3 := by
    simp [Vf, Fintype.card_piFinset]
  rw [this]; simp [mul_comm]

/-- a plaquette of the closed cell `q` is within `2N` of its root -/
theorem plaq_root_dst (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    [∀ i, NeZero (n' i / N)] (q : Cube.CS n' N) (u : Site n' × Fin 3) (hu : u ∈ plaqsOf N q) :
    Cube.dst u.1 (cellRoot N q) ≤ 2 * N := by
  rw [cellRoot_eq_iota, Cube.dst_symm]
  exact plaqsOf_dst hN hd hge q hu

theorem root_root_le (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    [∀ i, NeZero (n' i / N)] (q c0 : Cube.CS n' N) :
    Cube.dst (cellRoot N q) (cellRoot N c0) ≤ N * Cube.cdc q c0 + N := by
  rw [cellRoot_eq_iota, cellRoot_eq_iota]
  exact dst_le_cells hN hd hge q c0 (zero_mem_Vf N) (zero_mem_Vf N)

theorem root_root_ge (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    [∀ i, NeZero (n' i / N)] (q c0 : Cube.CS n' N) :
    N * Cube.cdc q c0 ≤ Cube.dst (cellRoot N q) (cellRoot N c0) + N := by
  rw [cellRoot_eq_iota, cellRoot_eq_iota]
  exact dst_ge_cells hN hd hge q c0 (zero_mem_Vf N) (zero_mem_Vf N)

end Blk
end Lat3
end UVLean
