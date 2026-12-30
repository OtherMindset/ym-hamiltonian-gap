/- Reply 27, B3: geometry of the cut.  No `sorry`. -/
import LongTable.S11aa4
import LongTable.S11r3
import LongTable.S11n1
import LongTable.S11f1
import LongTable.Decay4
import LongTable.Torus2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor}

theorem own_link (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) [∀ i, NeZero (n' i / N)] (l : Link n') :
    linkInClosedCell N (csS (n := cn n' N) N l.1) l := by
  have h : ∀ i, n' i = N * (cn n' N) i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < (cn n' N) i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨rm N l.1, fun i => ?_, fun i => ?_⟩
  · have := rm_lt N hN l.1 i; split_ifs <;> omega
  · have hz := site_decomp (n := cn n' N) N hN h hn l.1
    conv_lhs => rw [hz]
    simp [embSite, dsp, rmv]

theorem own_plaq (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) [∀ i, NeZero (n' i / N)]
    (u : Site n' × Fin 3) : u ∈ plaqsOf N (csS (n := cn n' N) N u.1) := by
  have h : ∀ i, n' i = N * (cn n' N) i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < (cn n' N) i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  rw [mem_plaqsOf]
  refine ⟨rm N u.1, fun i => ?_, fun i => ?_⟩
  · have := rm_lt N hN u.1 i; split_ifs <;> omega
  · have hz := site_decomp (n := cn n' N) N hN h hn u.1
    conv_lhs => rw [hz]
    simp [embSite, dsp, rmv]

theorem pcell_sub_plaqsOf [∀ i, NeZero (n' i)] (N : ℕ) (q : Site (cn n' N)) (u : Site n' × Fin 3)
    (hu : u ∈ pcell (n' := n') N q) : u ∈ plaqsOf N q := by
  unfold pcell at hu
  obtain ⟨z, hz, hu1⟩ := (Finset.mem_filter.mp hu).2
  rw [mem_plaqsOf]
  have hz1 := hz.1
  unfold Cube7.PtIn at hz1
  refine ⟨fun i => (z i).toNat, fun i => ?_, fun i => ?_⟩
  · have h1 := hz1 i
    have h2 := hz.2.1
    have h3 := hz.2.2
    dsimp only
    split_ifs with hi
    · rcases hi with hi | hi
      · subst hi; omega
      · subst hi; omega
    · omega
  · rw [hu1]
    have h1 := hz1 i
    have : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg h1.1
    simp only [embSite, dsp, Pi.add_apply]
    push_cast
    have h2 : (((z i).toNat : ℕ) : ZMod (n' i)) = ((z i : ℤ) : ZMod (n' i)) := by
      rw [← Int.cast_natCast, this]
    rw [h2]

end Blk
end Lat3
end UVLean
