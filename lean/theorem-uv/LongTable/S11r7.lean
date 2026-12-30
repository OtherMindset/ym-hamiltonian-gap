import LongTable.S11r6
open scoped Classical
namespace UVLean
namespace Lat3
namespace Blk
variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

theorem cdc_ball_card (c : Cube.CS n' N) (a : ℕ) :
    ((Finset.univ.filter fun c' : Cube.CS n' N => Cube.cdc c c' ≤ a).card : ℝ) ≤ (2 * a + 1) ^ 3 := by
  have := Cube.ball_card (n := fun i => n' i / N) c a
  exact_mod_cast this
end Blk
end Lat3
end UVLean
