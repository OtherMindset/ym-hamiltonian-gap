/- Reply 27 §3, fact 3: independence under `Eav(sForm)` of functions of the fibres of disjoint sets of cells. No `sorry`. -/
import LongTable.S11fa1
import LongTable.S11u11
import LongTable.S11u9

open scoped Classical
open MeasureTheory Module

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

/-- **Fact 3.** For disjoint sets `A`, `B` of cells, bounded measurable functions of the fibres over `A` and over `B`
are independent under `Eav(sForm)`. -/
theorem Eav_sForm_indep (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    (A B : Finset (Cube.CS n' N)) (hAB : Disjoint A B) (f h : (Fr N n' → Lg.𝔤) → ℝ)
    (hf : Measurable f) (hh : Measurable h) (Cf Ch : ℝ) (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch)
    (hfA : ∀ ζ ζ', (∀ e, ownerOf N lab hN hd e ∈ A → ζ e = ζ' e) → f ζ = f ζ')
    (hhB : ∀ ζ ζ', (∀ e, ownerOf N lab hN hd e ∈ B → ζ e = ζ' e) → h ζ = h ζ') :
    Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) (fun ζ => f ζ * h ζ) =
      Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) f *
        Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) h := by
  have e : sForm Lg R m U N lab r = Gauss.sumFib (ownerOf N lab hN hd) (aBlock Lg R m U N lab r hN hd hlab) :=
    funext (sForm_eq_sumFib Lg R m U N lab r hcoer hN hd hlab)
  have hPD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  rw [e] at hPD ⊢
  exact Gauss.Eav_mul_indep (ownerOf N lab hN hd) (volume : Measure Lg.𝔤) _ hPD
    (fun c => aBlock_PD Lg R m U N lab r hcoer hN hd hlab c hCz hP hCoer) A B hAB f h hf hh Cf Ch hfb hhb hfA hhB

end Blk
end Lat3
end UVLean
