/- Reply 25, job C3 (part 3): general cell proximity and small helpers. No `sorry`. -/
import LongTable.S11r2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

/-- a link of a closed cell `c` with `cdc c c0 ≤ a` is within `(a+1)N` of the root of `c0` -/
theorem cell_near' (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N)
    (hd : ∀ i, N ∣ n' i) (a : ℕ) (hbig : ∀ i, 2 * ((a + 1) * N) ≤ n' i)
    (c c0 : Cube.CS n' N) (hc : Cube.cdc c c0 ≤ a)
    (l : Link n') (hl : linkInClosedCell N c l) :
    Cube.dst l.1 (cellRoot N c0) ≤ (a + 1) * N := by
  obtain ⟨k, hk, hlk⟩ := hl
  refine Cube.dst_le fun j => ?_
  obtain ⟨t, ht, e⟩ := coord_eq N hd c c0 l k hlk j
  rw [e]
  have h1 : Cube.cd (n' j / N) (c j - c0 j) ≤ a :=
    (Finset.le_sup (f := fun j => Cube.cd (n' j / N) (c j - c0 j)) (Finset.mem_univ j)).trans hc
  have hkj : k j ≤ N := by have := hk j; split_ifs at this <;> omega
  have ht1 : t.natAbs ≤ a := by omega
  have hb : ((N : ℤ) * t + k j).natAbs ≤ (a + 1) * N := by
    have : |(N : ℤ) * t + k j| ≤ ((a + 1) * N : ℕ) := by
      have h2 : |t| ≤ a := by rw [Int.abs_eq_natAbs]; exact_mod_cast ht1
      rw [abs_le] at h2 ⊢
      push_cast
      constructor <;> nlinarith [(by exact_mod_cast hkj : (k j : ℤ) ≤ N), (by positivity : (0:ℤ) ≤ k j),
        (by positivity : (0:ℤ) ≤ N)]
    have := Int.abs_eq_natAbs ((N : ℤ) * t + k j)
    omega
  have := hbig j
  rw [Cube.cd_of_int (n' j) _ (by omega)]
  exact hb

end Blk
end Lat3
end UVLean
