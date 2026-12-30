/- Reply 29, B3 geometry 4: the box gauge at `c0`: on the coarse links of the box of radius `ρ`, `dist1 ≤ 4ρ s0`. No `sorry`. -/
import LongTable.S11be3

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem box_small (Lg : LieData G) (E : LieEst Lg) {n' : Tor} (N : ℕ) [hnz : ∀ i, NeZero (n' i / N)]
    (V : Conf (cn n' N) G) (c0 : CS n' N) (ρ : ℕ) (hρ : ∀ i, 2 * ρ < n' i / N)
    (s0 : ℝ) (hs0 : 0 ≤ s0)
    (hpl : ∀ c : CS n' N, Cube.cdc c c0 ≤ ρ → ∀ I : Fin 3, Lg.dist1 (hol V c I) ≤ s0) :
    ∀ b ∈ boxLinks N c0 ρ,
      Lg.dist1 (gact (Cube7.kbox V (boxO N c0 ρ) (2 * ρ)) V b) ≤ 2 * (2 * ρ) * s0 := by
  have hbox : ∀ a b c : ℕ, a ≤ 2 * ρ → b ≤ 2 * ρ → c ≤ 2 * ρ → ∀ I : Fin 3,
      Lg.dist1 (hol V (Cube7.csite (n := cn n' N) (boxO N c0 ρ) (a, b, c)) I) ≤ s0 := by
    intro a b c ha hb hc I
    exact hpl _ (site_back N c0 ρ (fun i => by have := hρ i; omega) (a, b, c) ⟨ha, hb, hc⟩) I
  have hbg := Cube7.box_gauge Lg E V (boxO N c0 ρ) (2 * ρ) (fun i => hρ i) s0 hs0
    (fun a b c ha hb hc => hbox a b c (by omega) (by omega) hc 0)
    (fun a b c ha hb hc => hbox a b c (by omega) hb (by omega) 1)
    (fun a b c ha hb hc => hbox a b c ha (by omega) (by omega) 2)
  intro b hb
  obtain ⟨hbm, u, hok, hu⟩ := Finset.mem_filter.1 hb
  obtain ⟨z, μ⟩ := b
  simp only at hu hok
  subst hu
  have := hbg u μ hok
  push_cast at this
  exact this

end Blk
end Lat3
end UVLean
