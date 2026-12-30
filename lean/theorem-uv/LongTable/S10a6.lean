/- Reply 22, job A7 (coarse form): `U(1,V^k) = (U(1,V))^{k∘cell}`. No `sorry`. -/
import LongTable.S10a5
import LongTable.S8b2
import LongTable.S8b7

namespace UVLean
namespace Lat3
namespace Ext
open Blk
set_option linter.unusedSectionVars false

variable {n n' : Tor} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

open Classical in
/-- a coarse gauge transformation `k`, pulled back to fine sites (constant on cells) -/
theorem Ucfg_one_gauge [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (k : Site n → G) (V : Conf n G) :
    Ucfg N (1 : Link n' → G) (gact k V) = gact (fun z => k (csS (n := n) N z)) (Ucfg N (1 : Link n' → G) V) := by
  funext l
  rw [Ucfg_one, gact]
  simp only [gact]
  rw [Ucfg_one]
  have cs := csS_shift (n := n) N hN h hn l.2 l.1
  by_cases hc : rm N l.1 l.2 + 1 = N
  · have hnl : ¬ (rm N l.1 l.2 + 1 < N) := by omega
    rw [if_pos hc, if_pos hc, cs, if_neg hnl]
    rfl
  · have hlt : rm N l.1 l.2 + 1 < N := by
      have := rm_lt N hN l.1 l.2; omega
    rw [if_neg hc, if_neg hc, cs, if_pos hlt]
    simp

end Ext
end Lat3
end UVLean
