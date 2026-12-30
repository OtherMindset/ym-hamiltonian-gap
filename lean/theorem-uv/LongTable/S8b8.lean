/- Reply 21, job B (part 8): link bounds in a cell from plaquette bounds. No `sorry`. -/
import LongTable.S8b7

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

open Cube7

theorem iter_vec (μ : Fin 3) (k : ℕ) :
    (fun i => ![(((stp μ)^[k] ((0 : ℕ), (0 : ℕ), (0 : ℕ))).1 : ℤ), (((stp μ)^[k] ((0 : ℕ), (0 : ℕ), (0 : ℕ))).2.1 : ℤ),
      (((stp μ)^[k] ((0 : ℕ), (0 : ℕ), (0 : ℕ))).2.2 : ℤ)] i) = k • eZ μ := by
  funext i
  fin_cases μ <;> fin_cases i <;> simp [stp_iter0, stp_iter1, stp_iter2, eZ_apply]

/-- every link of the cube has `dist1 ≤ 2 W s` for the comb gauge, in the form needed for walks -/
theorem hlink_cell (Lg : LieData G) (E : LieEst Lg) (W : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (L : ZC G)
    (hpl : ∀ z I, PlaqIn (W : ℤ) z I → Lg.dist1 (holZ L z I) ≤ s) :
    ∀ (u : Pos) (μ : Fin 3), okLink W u μ → Lg.dist1 (Lh (toLF L) u.1 u.2.1 u.2.2 μ) ≤ 2 * W * s := by
  intro u μ hok
  obtain ⟨a, b, c⟩ := u
  have hp : ∀ i, 0 ≤ (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) i := by
    intro i; fin_cases i <;> simp
  have hcube : InCube (W : ℤ) (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) μ := by
    obtain ⟨h1, h2, h3⟩ := hok
    refine ⟨fun i => ⟨hp i, ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases μ <;> simp [stp] at h1 h2 h3 ⊢ <;> omega
    · fin_cases μ <;> simp [stp] at h1 h2 h3 ⊢ <;> omega
  have := comb_gauge Lg E W s hs0 L hpl _ μ hcube
  rwa [comb_link L _ hp μ] at this

end Blk
end Lat3
end UVLean
