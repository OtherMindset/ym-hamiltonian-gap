/- Reply 31, item 1: the exponential form of `FConclP`:  `∫ = exp (-(right side))`.  No `sorry`. -/
import LongTable.S13a5

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

theorem FConclP_exp {E : LieEst Lg} {E3 : LieEst3 Lg} {hρ : 1 ≤ Lg.ρ} (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [NeZero N]
    [∀ i, NeZero (n' i / N)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s)
    (r k0 ϱ : ℕ) (g : ℝ) (p : ℝ)
    (hns0 : NumSReal Lg.ρ Ns.E.C Ns.κ Ns.W R N (4 * (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s)))
    (hWN : Ns.W + R + 1 ≤ N) (Vc : Conf (cn n' N) G)
    (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (B : ℝ)
    (h : FConclP Lg n' N R m s Ns r k0 ϱ g p hns0 hWN Vc jf ω B) : 
  ∃ ε : ℝ, |ε| ≤ B ∧
      (∫ y : Fr N n' → Lg.𝔤, (if xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y ∈
          GsetL (n' := n') Lg N Vc p g then (1 : ℝ) else 0) *
        (Real.exp (-((1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) Vc)
            (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g (Ucfg N (1 : Link n' → G) Vc)
            (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y) z)))) =
        Real.exp (-(
        (1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) Vc) (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r) +
          (Fintype.card (Cube.CS n' N) : ℝ) * cOneK Lg N ϱ R r k0 m jf ω g
            (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s) (by have := Ns.hs0; positivity)
            (SmallFamK_Ucfg Lg N ϱ R m g _ (by have := Ns.hs0; positivity) r (Ns.mk0 Lg _ hns0)
              (hnW0_of N ϱ Ns.W R hWN)) +
          ∑ c : Cube.CS n' N, psiK Lg N ϱ R r k0 m jf ω g (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s)
            (by have := Ns.hs0; positivity)
            (SmallFamK_Ucfg Lg N ϱ R m g _ (by have := Ns.hs0; positivity) r (Ns.mk0 Lg _ hns0)
              (hnW0_of N ϱ Ns.W R hWN)) Vc (cellOut N ϱ c) + ε)) := by
  obtain ⟨⟨_, hpos⟩, ε, hε, heq⟩ := h
  refine ⟨ε, hε, ?_⟩
  have := Real.exp_log hpos
  rw [← this]
  congr 1
  linarith

end Blk
end Lat3
end UVLean
