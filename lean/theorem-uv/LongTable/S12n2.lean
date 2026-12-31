/- Reply 30, property (2): comb gauge of a gauge-transformed cube configuration is a constant conjugation. No `sorry`. -/
import LongTable.S12n1

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Cube7
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G]

theorem telescope (φ f : ℕ → G) (n : ℕ) :
    ((List.range n).map fun i => φ i * f i * (φ (i + 1))⁻¹).prod =
      φ 0 * ((List.range n).map f).prod * (φ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, ih]
    group

theorem hh_gt (h : ℕ → ℕ → ℕ → G) (L : LF G) (a b c : ℕ) :
    hh (gt h L) a b c = h 0 0 0 * hh L a b c * (h a b c)⁻¹ := by
  unfold hh
  have e1 : ((List.range a).map fun i => gt h L i 0 0 0).prod =
      h 0 0 0 * ((List.range a).map fun i => L i 0 0 0).prod * (h a 0 0)⁻¹ := by
    have := telescope (fun i => h i 0 0) (fun i => L i 0 0 0) a
    simpa [gt] using this
  have e2 : ((List.range b).map fun j => gt h L a j 0 1).prod =
      h a 0 0 * ((List.range b).map fun j => L a j 0 1).prod * (h a b 0)⁻¹ := by
    have := telescope (fun j => h a j 0) (fun j => L a j 0 1) b
    simpa [gt] using this
  have e3 : ((List.range c).map fun k => gt h L a b k 2).prod =
      h a b 0 * ((List.range c).map fun k => L a b k 2).prod * (h a b c)⁻¹ := by
    have := telescope (fun k => h a b k) (fun k => L a b k 2) c
    simpa [gt] using this
  rw [e1, e2, e3]; group

theorem Lh_gt (h : ℕ → ℕ → ℕ → G) (L : LF G) (a b c : ℕ) (μ : Fin 3) :
    Lh (gt h L) a b c μ = h 0 0 0 * Lh L a b c μ * (h 0 0 0)⁻¹ := by
  unfold Lh
  fin_cases μ
  · simp only [gt, hh_gt]; group
  · simp only [gt, hh_gt]; group
  · simp only [gt, hh_gt]; group

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem Vhat_gt {n₀ : Tor} (h : ℕ → ℕ → ℕ → G) (L : LF G) (W : ℕ) (ob : Site n₀) :
    Vhat (gt h L) W ob = gact (fun _ => h 0 0 0) (Vhat L W ob) := by
  funext l
  unfold Vhat gact
  by_cases hx : ∃ u : Pos, u.1 ≤ W ∧ u.2.1 ≤ W ∧ u.2.2 ≤ W ∧ csite ob u = l.1
  · simp only [dif_pos hx]
    split_ifs
    · rw [Lh_gt]
    · simp
  · simp only [dif_neg hx]; simp

end Cube7
end Lat3
end UVLean
