/- Reply 25, job C3 (part 4): decaying mixed term (abstract decay hypothesis). -/
import LongTable.S11r3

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

theorem Ec_nonfree (c : Cube.CS n' N) (ζ : Link n' → Lg.𝔤) (l : Link n') (hl : ¬ isFree N l) :
    Ec Lg R m U N lab r c ζ l = 0 := by
  have h := (Ec_stat Lg R m U N lab r c (hcoer c) ζ).1.1 l hl
  have : Ec Lg R m U N lab r c ζ l = ownVec Lg N lab c ζ l + (Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ) l := by
    simp
  rw [this, h, add_zero]
  have : ¬ Own N lab c l := fun ho => hl ho.1
  simp [ownVec, this]

/-- the cut-off `y₁` of `y = E_{c'} ζ'` : links all of whose closed cells lie in `S_c` -/
noncomputable def cutIn (c : Cube.CS n' N) (y : Link n' → Lg.𝔤) : Link n' → Lg.𝔤 :=
  fun l => if ∀ v, linkInClosedCell N v l → v ∈ Sc N lab r c then y l else 0

theorem cutIn_mem (c c' : Cube.CS n' N) (hlt : lab c < lab c') (ζ' : Link n' → Lg.𝔤) :
    XSL Lg N (Sc N lab r c) (cutIn Lg N lab r c (Ec Lg R m U N lab r c' ζ')) := by
  refine ⟨fun l hl => ?_, fun v hv l hvl => ?_⟩
  · simp [cutIn, Ec_nonfree Lg R m U N lab r hcoer c' ζ' l hl]
  · simp only [cutIn]
    rw [if_neg]
    intro h; exact hv (h v hvl)

theorem cutOut_support (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (c c' : Cube.CS n' N) (hlt : lab c < lab c')
    (ζ' : Link n' → Lg.𝔤) (l : Link n')
    (hl : (Ec Lg R m U N lab r c' ζ' - cutIn Lg N lab r c (Ec Lg R m U N lab r c' ζ')) l ≠ 0) :
    Ec Lg R m U N lab r c' ζ' l ≠ 0 ∧ N * r ≤ Cube.dst l.1 (cellRoot N c) := by
  have hy : Ec Lg R m U N lab r c' ζ' l ≠ 0 := by
    intro h; apply hl; simp [cutIn, h]
  refine ⟨hy, ?_⟩
  have hnot : ¬ ∀ v, linkInClosedCell N v l → v ∈ Sc N lab r c := by
    intro h; apply hl; simp only [Pi.sub_apply, cutIn]; rw [if_pos h]; simp
  push Not at hnot
  obtain ⟨v, hvl, hv⟩ := hnot
  have hvB : ¬ v ∈ Ball N r c := by
    intro hB
    have : lab v ≤ lab c := by
      by_contra hh; push Not at hh
      exact hv (by simp [Sc, Finset.mem_filter, hB, hh])
    exact hy (Ec_cell_zero Lg R m U N lab r hcoer c' v (lt_of_le_of_lt this hlt) ζ' l hvl)
  rw [mem_Ball] at hvB
  push Not at hvB
  have := cell_far N hN hd v c l hvl
  nlinarith

end Blk
end Lat3
end UVLean
