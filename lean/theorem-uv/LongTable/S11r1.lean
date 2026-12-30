/- Reply 25, job C3 (part 1): support of `E_cζ`. No `sorry`. -/
import LongTable.S11q1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

/-- `E_c ζ` vanishes on every link of a closed cell earlier than `c` -/
theorem Ec_cell_zero (c v : Cube.CS n' N) (hv : lab v < lab c) (ζ : Link n' → Lg.𝔤) (l : Link n')
    (hl : linkInClosedCell N v l) : Ec Lg R m U N lab r c ζ l = 0 := by
  have h := (Ec_stat Lg R m U N lab r c (hcoer c) ζ).1.2 v (by
    simp only [Sc, Finset.mem_filter]; intro h; exact absurd h.2 (not_lt.2 hv.le)) l hl
  have hnot : ¬ Own N lab c l := fun ho => absurd (ho.2.2 v hl) (not_le.2 hv)
  have : Ec Lg R m U N lab r c ζ l = ownVec Lg N lab c ζ l + (Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ) l := by
    simp
  rw [this, h, add_zero]; simp [ownVec, hnot]

/-- support: a nonzero value of `E_cζ` at `l` forces a closed cell of `B_r(c)` at least as late as `c` containing `l` -/
theorem Ec_support (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (c : Cube.CS n' N) (ζ : Link n' → Lg.𝔤) (l : Link n')
    (hl : Ec Lg R m U N lab r c ζ l ≠ 0) :
    ∃ v, v ∈ Ball N r c ∧ lab c ≤ lab v ∧ linkInClosedCell N v l := by
  have hst := (Ec_stat Lg R m U N lab r c (hcoer c) ζ).1
  have : Ec Lg R m U N lab r c ζ l = ownVec Lg N lab c ζ l + (Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ) l := by
    simp
  by_cases ho : Own N lab c l
  · exact ⟨c, by simp [mem_Ball, cdc_self], le_rfl, ho.2.1⟩
  · have h0 : (Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ) l ≠ 0 := by
      intro h; apply hl; rw [this, h]; simp [ownVec, ho]
    obtain ⟨v, hv⟩ := cell_exists N hN hd l
    refine ⟨v, ?_, ?_, hv⟩
    · by_contra hvB
      exact h0 (hst.2 v (fun h => hvB (by simp only [Sc, Finset.mem_filter] at h; exact h.1)) l hv)
    · by_contra hlt
      push Not at hlt
      exact h0 (hst.2 v (fun h => by simp only [Sc, Finset.mem_filter] at h; exact absurd h.2 (not_lt.2 hlt.le)) l hv)

end Blk
end Lat3
end UVLean
