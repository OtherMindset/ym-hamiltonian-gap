/- Reply 33, `inst`, good layer (part 5): the good-set estimate `C5` for `Ucfg N 1 V_c`.  No `sorry`. -/
import LongTable.S12s9
import LongTable.S12s10
import LongTable.S11x4
import LongTable.S11x15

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
variable {E : LieEst Lg} {E3 : LieEst3 Lg} {hρ : 1 ≤ Lg.ρ}

section c5
variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
  (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s)

theorem hA6_Ucfg (hN : 0 < N) (h : ∀ i, n' i = N * cn n' N i) (hn : ∀ i, 0 < cn n' N i)
    (hnW : ∀ i, Ns.W + R + 1 ≤ n' i) (Vc : Conf (cn n' N) G) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s)
    (x : Link n' → Lg.𝔤) :
    3 / (4 * Ns.κ) * Cov.sq (Ext.L0 Lg (Ucfg N (1 : Link n' → G) Vc) x) ≤
      Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) x x := by
  have hpl := fine_plaq_small Lg N hN h hn Vc s Ns.hs0 hs
  have hP := (Ext.A6_pos Lg R m (Ucfg N (1 : Link n' → G) Vc) Ns.E Ns.κ Ns.W Ns.hm Ns.hW1 Ns.hW hnW s Ns.hs0 Ns.hs'
    hpl (Ext.L0 Lg (Ucfg N (1 : Link n' → G) Vc) x)).1
  have : Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) x x =
      Ext.qb Lg R m (Ext.T0 Lg (Ucfg N (1 : Link n' → G) Vc)) (Ext.L0 Lg (Ucfg N (1 : Link n' → G) Vc) x)
        (Ext.L0 Lg (Ucfg N (1 : Link n' → G) Vc) x) := by
    unfold Ext.Hb; ring
  rw [this]; exact hP

theorem measurable_Pgood (Vc : Conf (cn n' N) G) (p g : ℝ) (xf : Link n' → Lg.𝔤) :
    MeasurableSet {y : Fr N n' → Lg.𝔤 | xf + extZ Lg N y ∈ GsetL (n' := n') Lg N Vc p g} := by
  have hc : Continuous (fun y : Fr N n' → Lg.𝔤 => xf + extZ Lg N y) :=
    continuous_const.add (extZ (n' := n') Lg N).continuous_of_finiteDimensional
  have hm : Measurable (fun y : Fr N n' → Lg.𝔤 => (fun e : Xfree n' N => (xf + extZ Lg N y) e.1)) :=
    measurable_pi_iff.2 (fun e : Xfree n' N => (measurable_pi_apply e.1).comp hc.measurable)
  exact hm (measurableSet_Gset Lg N Vc p g)

end c5

end Blk
end Lat3
end UVLean
