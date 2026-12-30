/- Reply 24, job B2 (part 3): energy bound for the Dirichlet minimiser. No `sorry`. -/
import LongTable.S11j2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

/-- At a stationary point of `Q` on `𝓧_S`: `⟨x,H x⟩ ≤ k_V` and `Σ‖x‖² ≤ C k_V`
whenever `Q ≥ 0` and `Σ‖y‖² ≤ C ⟨y,H y⟩` on `𝓧_S`. -/
theorem DirStat_energy (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U : Conf n' G) (N : ℕ)
    (S : Finset (Cube.CS n' N)) (x : Link n' → Lg.𝔤) (hx : DirStat Lg R m g U N S x)
    (hQ : ∀ y, 0 ≤ Ext.Qf Lg R m g U y) (C : ℝ)
    (hC : ∀ y, XSL Lg N S y → ∑ l, ‖y l‖ ^ 2 ≤ C * Ext.Hb Lg R m U y y) :
    Ext.Hb Lg R m U x x ≤ Ext.kb Lg R m g U ∧ 0 ≤ C → ∑ l, ‖x l‖ ^ 2 ≤ C * Ext.kb Lg R m g U := by
  rintro ⟨h1, hC0⟩
  exact (hC x hx.1).trans (mul_le_mul_of_nonneg_left h1 hC0)

theorem DirStat_Hb_le (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U : Conf n' G) (N : ℕ)
    (S : Finset (Cube.CS n' N)) (x : Link n' → Lg.𝔤) (hx : DirStat Lg R m g U N S x)
    (hQ : ∀ y, 0 ≤ Ext.Qf Lg R m g U y) :
    Ext.Hb Lg R m U x x ≤ Ext.kb Lg R m g U := by
  have h := hx.2 x hx.1
  have := hQ x
  rw [Ext.Q_decomp] at this
  linarith

end Blk
end Lat3
end UVLean
