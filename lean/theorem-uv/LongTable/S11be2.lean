/- Reply 29, B3 geometry 2: sites of a closed cell have their coarse site within one cell of it. No `sorry`. -/
import LongTable.S11be1
import LongTable.Torus1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

theorem csS_iota {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N) (hd : ∀ i, N ∣ n' i)
    (h4 : ∀ i, 4 ≤ n' i / N) (q : CS n' N) (s : Cube7.ZP) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ N) :
    Cube.cdc (csS (n := cn n' N) N (iota N q (fun i => s i))) q ≤ 1 := by
  have hh : ∀ i, n' i = N * cn n' N i := fun i => by
    obtain ⟨k, hk⟩ := hd i
    show n' i = N * (n' i / N)
    rw [hk]; simp [Nat.mul_div_cancel_left _ hN]
  have hnpos : ∀ i, 0 < cn n' N i := fun i => by
    have := h4 i; show 0 < n' i / N; omega
  haveI : ∀ i, NeZero (cn n' N i) := fun i => ⟨(hnpos i).ne'⟩
  have e : iota N q (fun i => s i) = embSite N n' q + dsp n' s := by
    funext j
    simp [iota, embSite, dsp]
  unfold Cube.cdc
  refine Finset.sup_le fun i _ => ?_
  have := csS_cell (n := cn n' N) N hN hh hnpos q s hs i
  rw [e]
  show cd (n' i / N) ((csS (n := cn n' N) N (embSite N n' q + dsp n' s)) i - q i) ≤ 1
  rw [this]
  by_cases hi : s i = N
  · rw [if_pos hi]
    have := cd_one (n' i / N) (by have := h4 i; omega)
    simpa using this
  · rw [if_neg hi]
    simp [cd]

end Blk
end Lat3
end UVLean
