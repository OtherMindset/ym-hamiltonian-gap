/- Reply 30: outer-chart matching of `V^k` (box gauge) and `V̂`.  No `sorry`. -/
import LongTable.S12m4
import LongTable.S12i5

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem csite_dsp {n : Tor} (ob : Site n) (p : ZP) (hp : ∀ j, 0 ≤ p j) :
    Cube7.csite ob (((p 0).toNat, (p 1).toNat, (p 2).toNat) : Pos) = ob + dsp n p := by
  funext i
  have key : ∀ (M : ℕ) (a : ℤ), 0 ≤ a → (((a.toNat : ℕ) : ZMod M)) = ((a : ℤ) : ZMod M) := fun M a h => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
  fin_cases i <;> simp [Cube7.csite, dsp] <;> exact key _ _ (hp _)

theorem hU_outer {n n₀ : Tor} [∀ i, NeZero (n i)] [∀ i, NeZero (n₀ i)] (V : Conf n G) (ob : Site n) (ob₀ : Site n₀)
    (W : ℕ) (hW : ∀ i, W < n i) (hW₀ : ∀ i, W < n₀ i) (p : ZP) (μ : Fin 3) (hp : InCube (W : ℤ) p μ) :
    gact (kbox V ob W) V (ob + dsp n p, μ) = Vhat (boxLF V ob) W ob₀ (ob₀ + dsp n₀ p, μ) := by
  have h0 : ∀ j, 0 ≤ p j := fun j => (hp.1 j).1
  rw [← csite_dsp ob p h0, ← csite_dsp ob₀ p h0]
  have a0 := hp.1 0; have a1 := hp.1 1; have a2 := hp.1 2
  have hu : ((p 0).toNat, (p 1).toNat, (p 2).toNat).1 ≤ W ∧ ((p 0).toNat, (p 1).toNat, (p 2).toNat).2.1 ≤ W ∧
      ((p 0).toNat, (p 1).toNat, (p 2).toNat).2.2 ≤ W := by
    refine ⟨?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
  have hok : okLink W ((p 0).toNat, (p 1).toNat, (p 2).toNat) μ := by
    have a3 := hp.2
    unfold okLink
    fin_cases μ <;> simp only [stp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at a3 ⊢ <;>
      refine ⟨?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
  exact gact_kbox_eq_Vhat V ob W hW hW₀ ob₀ _ μ hu hok

end Blk
end Lat3
end UVLean
