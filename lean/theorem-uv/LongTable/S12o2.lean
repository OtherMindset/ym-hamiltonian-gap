/- Reply 32, step 1: `ω′ = Ψ ∘ lift` on coarse cubes, gauge invariance under coarse gauges. No `sorry`. -/
import LongTable.S12o1

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) (N : ℕ) [NeZero N] (ϱ R r k0 : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
  (ω : (CubeLink R → G) → ℝ) (g s0 : ℝ) (hf : SmallFam Lg R m g N r (tor0 N ϱ) s0) (hs0 : 0 ≤ s0)

/-- **`ω′`**: the local function on coarse cubes, `Ψ` of the fine lift. -/
noncomputable def omegaP (Lc : LF G) : ℝ :=
  Psi Lg N ϱ R r k0 m jf ω g s0 hf hs0 (liftC N Lc)

/-- gauge invariance of `ω′` under coarse gauges -/
theorem omegaP_gauge (hN : 2 ≤ N) (hjf : ∀ h X, jf (Lg.Ad h X) = jf X)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (k : ℕ → ℕ → ℕ → G) (Lc : LF G) :
    omegaP Lg N ϱ R r k0 m jf ω g s0 hf hs0 (gt k Lc) = omegaP Lg N ϱ R r k0 m jf ω g s0 hf hs0 Lc := by
  unfold omegaP
  rw [liftC_gt N hN]
  exact Psi_gauge Lg N ϱ R r k0 m jf ω g s0 hf hjf hω hs0 _ _

end Blk
end Lat3
end UVLean
