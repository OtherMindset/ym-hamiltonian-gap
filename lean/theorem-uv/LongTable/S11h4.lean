/- Reply 24, job B1 step 1 (part 4): the scalar free-link bound from `free_bound_one`. No `sorry`. -/
import LongTable.S11h3
import LongTable.S11g2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem hfb_scalar (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (N : ℕ) (hN : 0 < N)
    (hd : ∀ i, N ∣ n' i) [∀ i, NeZero (n' i / N)] (e : Lg.𝔤) (he : ‖e‖ = 1) (l : Link n') :
    ∀ X ∈ Efree (n' := n') N, ∀ M : ℝ, 0 ≤ M →
      (∀ u ∈ pcell (n' := n') N (csS (n := cn n' N) N l.1), |Cube.dT X u| ≤ M) →
      |X l| ≤ (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * M := by
  intro X hX M hM0 hM
  have h : ∀ i, n' i = N * (cn n' N) i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < (cn n' N) i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  have hx : ∀ l', ¬ isFree N l' → (fun l => X l • e) l' = 0 := fun l' hl' => by
    have := hX l' hl'
    simp [this]
  have := free_bound_one Lg E E3 hρ N hN h hn (fun l => X l • e) hx (csS (n := cn n' N) N l.1) M hM0
    (fun z I hzI => by
      rw [L0_one_smul Lg e X, norm_smul, he, mul_one, Real.norm_eq_abs]
      refine hM _ ?_
      unfold pcell
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzI, rfl⟩) l rfl
  rwa [norm_smul, he, mul_one, Real.norm_eq_abs] at this

end Blk
end Lat3
end UVLean
