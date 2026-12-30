/- Reply 29, B3 (ℓ² form for `x^♭`): `B3_gen` for `x^{(c0)}`, `B2_cell` for the difference to the neighbouring
cell problems, and the combinatorial step `B3_flat`. The size parameters are explicit; the conditions to be checked later
(exponent check) appear as hypotheses `hsmallB2` and the factor `exp(-2(r₀-1)/W)` in the error. No `sorry`. -/
import LongTable.S11bh2
import LongTable.S11bg2
import LongTable.S11n2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem gauge_dist_good (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]
    (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h2 : ∀ i, 2 ≤ n' i / N) (R : ℕ) (hRN : R + 1 ≤ N)
    (c0 : CS n' N) (r : ℕ) (Vb : Conf (cn n' N) G) (s : ℝ) (hs : 0 ≤ s)
    (hVb : ∀ b ∈ boxLinks N c0 (r + 8), Lg.dist1 (Vb b) ≤ s)
    (l : Link n') (hl : l ∈ flS N c0 (r + 5)) (e : Cube7.ZP) (he : e ∈ Cube7.Bx (R + 1)) (ν : Fin 3) :
    Lg.dist1 (Ucfg N (1 : Link n' → G) Vb (l.1 + dsp n' e, ν)) ≤ s := by
  rw [Ucfg_one]
  by_cases hc : rm N (l.1 + dsp n' e) ν + 1 = N
  · rw [if_pos hc]
    exact hVb _ (G_Gg hN hd h2 R hRN c0 r l hl e he ν)
  · rw [if_neg hc, Lg.dist1_one]; exact hs

end Blk
end Lat3
end UVLean
