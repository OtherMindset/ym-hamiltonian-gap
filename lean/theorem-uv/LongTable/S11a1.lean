/- Reply 24, job B1 step 2 (part 1): the additive tree potential. No `sorry`. -/
import LongTable.S8b9
import LongTable.S10g4

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}

/-- the three legs of the tree path from the base point `q` of a cell to `q + (a₀,a₁,a₂)`:
first direction 0, then 1, then 2 -/
noncomputable def tp (B : Link n' → ℝ) (q : Site n') (a : Fin 3 → ℕ) : ℝ :=
  ∑ k ∈ Finset.range (a 0), B (q + dsp n' ![(k : ℤ), 0, 0], 0) +
  ∑ k ∈ Finset.range (a 1), B (q + dsp n' ![(a 0 : ℤ), (k : ℤ), 0], 1) +
  ∑ k ∈ Finset.range (a 2), B (q + dsp n' ![(a 0 : ℤ), (a 1 : ℤ), (k : ℤ)], 2)

/-- the potential of a link field along the tree paths -/
noncomputable def tpot (N : ℕ) (B : Link n' → ℝ) (z : Site n') : ℝ :=
  tp B (embSite N n' (csS (n := n) N z)) (fun i => rm N z i)

theorem tpot_root (N : ℕ) (B : Link n' → ℝ) (z : Site n') (h0 : ∀ i, rm N z i = 0) :
    tpot (n := n) N B z = 0 := by
  unfold tpot tp
  simp [h0]

end Blk
end Lat3
end UVLean
