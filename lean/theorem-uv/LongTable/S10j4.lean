/- Reply 22, A5, part 9: the fibre integral. No `sorry`. -/
import LongTable.S10j3
import LongTable.S8m8
import LongTable.S10i3
import LongTable.S10i4
import LongTable.S10i2
import LongTable.S10i5

open MeasureTheory
open scoped ENNReal

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

open Classical in
/-- the restriction to the free links is measure preserving -/
theorem restrict_mp (N : ℕ) :
    MeasurePreserving (fun hh : Link n' → G => fun e : Xfree n' N => hh e.1)
      (Measure.pi fun _ : Link n' => haarP G) (Measure.pi fun _ : Xfree n' N => haarP G) := by
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Link n' => haarP G) (isFree N)
  have h2 := (measurePreserving_fst (μ := Measure.pi fun _ : Xfree n' N => haarP G)
    (ν := Measure.pi fun _ : {l : Link n' // ¬ isFree N l} => haarP G)).comp h1
  exact h2

end Blk
end Lat3
end UVLean
