/- Reply 21, job B (part 11): B3, the bound on the free links (all cases). No `sorry`. -/
import LongTable.S8b10

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open Cube7

/-- **B3.** If all plaquettes of the closed cell with root `q` have `dist1 ≤ s`, then
`dist1 h_e ≤ 16 N² s` for every link `e` whose cell is `q`.  Here
`h_e = path(z) U_e path(z')⁻¹`, times `V_b⁻¹` on crossing links, `V = dec U`. -/
theorem hfree_bound (Lg : LieData G) (E : LieEst Lg) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (U : Conf n' G) (q : Site n) (s : ℝ) (hs0 : 0 ≤ s)
    (hpl : ∀ z I, PlaqIn (N : ℤ) z I → Lg.dist1 (holZ (pull n' (embSite N n' q) U) z I) ≤ s)
    (l : Link n') (hl : csS N l.1 = q) :
    Lg.dist1 (hfree N U (dec N h U) l) ≤ 16 * (N : ℝ) ^ 2 * s := by
  by_cases hc : isCross N l
  · exact hfree_cross_bound Lg E N hN h hn U q s hs0 hpl l hl hc
  · rw [hfree_interior N hN h hn U _ q l hl hc]
    have hlt : ∀ i, rm N l.1 i < N := fun i => rm_lt N hN l.1 i
    have hμ : rm N l.1 l.2 + 1 < N := by
      have h2 : ¬ (rm N l.1 l.2 + 1 = N) := hc
      have := hlt l.2
      omega
    have hcube : InCube (N : ℤ) (rmv N l.1) l.2 := by
      refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
      · simp [rmv]
      · have := hlt i; simp only [rmv]; omega
      · simp only [rmv]; omega
    have := comb_gauge Lg E N s hs0 (pull n' (embSite N n' q) U) hpl _ _ hcube
    refine this.trans ?_
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ N - 1), mul_nonneg hs0 (sq_nonneg (N : ℝ))]

end Blk
end Lat3
end UVLean
