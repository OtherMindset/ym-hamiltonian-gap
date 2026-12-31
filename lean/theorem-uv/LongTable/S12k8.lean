/- Reply 29, T5/T6: the predecessor set of a cell is a set of cell indices (`pred σ c ∩ ballC`). No `sorry`. -/
import LongTable.S12k7
import LongTable.S12d1
import LongTable.Cut1

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

/-- the cell indices in the box of radius `ρ` around `k` with label below that of `k` -/
noncomputable def Kl (lab : Cube.CS n' N → ℝ) (o : Cube.CS n' N) (k : ZP) (ρ : ℕ) : Finset ZP :=
  (Fintype.piFinset (fun j : Fin 3 => Finset.Icc (k j - ρ) (k j + ρ))).filter
    fun k' => lab (cellAt N o k') < lab (cellAt N o k)

theorem pred_ball_eq (r k0 : ℕ) (hρ : ∀ j, k0 * (2 * r + 4) ≤ (n' j / N) / 2)
    (lab : Cube.CS n' N → ℝ) (o : Cube.CS n' N) (σ : Cube.CS n' N ≃ Fin (Fintype.card (Cube.CS n' N)))
    (hlabσ : ∀ c, lab c = ((σ c : ℕ) : ℝ)) (k : ZP) :
    Cluster.pred σ (cellAt N o k) ∩ ballC N r k0 (cellAt N o k) = cellSet N o (Kl N lab o k (k0 * (2 * r + 4))) := by
  have hlt : ∀ c c', σ c' < σ c ↔ lab c' < lab c := fun c c' => by
    rw [hlabσ, hlabσ]; exact Fin.val_fin_lt.symm.trans (Nat.cast_lt (α := ℝ)).symm
  ext c'
  simp only [Finset.mem_inter, Cluster.pred, ballC, Finset.mem_filter, Finset.mem_univ, true_and, cellSet,
    Finset.mem_image, Kl, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : Cube.cdc c' (cellAt N o k) ≤ k0 * (2 * r + 4) := by rw [Cube.cdc_symm]; exact h2
    obtain ⟨k', rfl, hk'⟩ := ball_idx N (k0 * (2 * r + 4)) hρ o c' k h2'
    refine ⟨k', ⟨fun j => ?_, (hlt _ _).1 h1⟩, rfl⟩
    have := hk' j; omega
  · rintro ⟨k', ⟨hb, hl⟩, rfl⟩
    refine ⟨(hlt _ _).2 hl, ?_⟩
    rw [cdc_cellAt N o k k' (fun j => by have := hb j; have := hρ j; omega)]
    refine Finset.sup_le fun j _ => ?_
    have := hb j; omega

end Blk
end Lat3
end UVLean
