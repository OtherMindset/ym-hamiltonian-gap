/- Theorem 8a: ζ propagation along the chain. -/
import LongTable.CellsFinal

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section M
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

theorem near_mono {x y : Datum Lg} {ζ ζ' : ℝ} (h : x.near Lg y ζ) (hle : ζ ≤ ζ') : x.near Lg y ζ' := by
  obtain ⟨hR, h1, h2⟩ := h
  exact ⟨hR, fun I J d => (h1 I J d).trans hle, fun c => (h2 c).trans hle⟩

theorem zeta_chain (ch : Choice2 Lg) (a Pc : ℝ)
    (hSc : ∀ i : ℕ, 1 ≤ i → i < Params.kk a → ∀ x y : Datum Lg,
      InLevel Lg ch.E a i x → InLevel Lg ch.E a i y → HypH Lg a (Params.NN a) x →
      HypH Lg a (Params.NN a) y → ∀ ζ : ℝ, 0 ≤ ζ → x.near Lg y ζ →
        (ch.nxt a i x).near Lg (ch.nxt a i y) (Pc * ζ))
    (x1 y1 : Datum Lg) (c1 d1 ζ1 : ℝ) (hζ1 : 0 ≤ ζ1) (h1 : x1.near Lg y1 ζ1)
    (hinX : ∀ i, i + 1 ≤ Params.kk a → InLevel Lg ch.E a (i + 1) (iterD Lg ch a x1 c1 i).1)
    (hinY : ∀ i, i + 1 ≤ Params.kk a → InLevel Lg ch.E a (i + 1) (iterD Lg ch a y1 d1 i).1)
    (hHX : ∀ i, i + 1 < Params.kk a → HypH Lg a (Params.NN a) (iterD Lg ch a x1 c1 i).1)
    (hHY : ∀ i, i + 1 < Params.kk a → HypH Lg a (Params.NN a) (iterD Lg ch a y1 d1 i).1) :
    ∀ i, i + 1 ≤ Params.kk a →
      (iterD Lg ch a x1 c1 i).1.near Lg (iterD Lg ch a y1 d1 i).1 (|Pc| ^ i * ζ1) := by
  intro i
  induction i with
  | zero => intro _; simpa [iterD] using h1
  | succ i ih =>
    intro hi
    have hlt : i + 1 < Params.kk a := by omega
    have hn := ih (by omega)
    have hz : 0 ≤ |Pc| ^ i * ζ1 := by positivity
    have := hSc (i + 1) (by omega) hlt _ _ (hinX i (by omega)) (hinY i (by omega)) (hHX i hlt) (hHY i hlt) _ hz hn
    refine near_mono Lg this ?_
    have e : |Pc| ^ (i + 1) * ζ1 = |Pc| * (|Pc| ^ i * ζ1) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hz

end M
end Stmt2
end UVLean
