/- Section 7, job A3 (part 2): the flat cube.  No `sorry`. -/
import LongTable.S7a6

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

theorem dist_P23_Lh (Lg : LieData G) (L : LF G) (a b c : ℕ) :
    Lg.dist1 (P23 (Lh L) a b c) = Lg.dist1 (P23 L a b c) := by
  unfold Lh; rw [gt_P23, Lg.dist1_conj]

theorem dist_P13_Lh (Lg : LieData G) (L : LF G) (a b c : ℕ) :
    Lg.dist1 (P13 (Lh L) a b c) = Lg.dist1 (P13 L a b c) := by
  unfold Lh; rw [gt_P13, Lg.dist1_conj]

theorem dist_P12_Lh (Lg : LieData G) (L : LF G) (a b c : ℕ) :
    Lg.dist1 (P12 (Lh L) a b c) = Lg.dist1 (P12 L a b c) := by
  unfold Lh; rw [gt_P12, Lg.dist1_conj]

/-- A3 -/
theorem flat_cube (Lg : LieData G) (E : LieEst Lg) (L : LF G) (W : ℕ) (s : ℝ) (hs0 : 0 ≤ s)
    (h12 : ∀ a b c, a < W → b < W → c ≤ W → Lg.dist1 (P12 L a b c) ≤ s)
    (h13 : ∀ a b c, a < W → b ≤ W → c < W → Lg.dist1 (P13 L a b c) ≤ s)
    (h23 : ∀ a b c, a ≤ W → b < W → c < W → Lg.dist1 (P23 L a b c) ≤ s) :
    (∀ a b c, Lh L a b c 2 = 1) ∧
    (∀ c, c ≤ W → ∀ a, a ≤ W → ∀ b, b < W → Lg.dist1 (Lh L a b c 1) ≤ c * s) ∧
    (∀ c, c ≤ W → ∀ b, b ≤ W → ∀ a, a < W → Lg.dist1 (Lh L a b c 0) ≤ (b + c) * s) := by
  have two := Lh_2 L
  have c2 : ∀ c, c ≤ W → ∀ a, a ≤ W → ∀ b, b < W → Lg.dist1 (Lh L a b c 1) ≤ c * s := by
    intro c
    induction c with
    | zero => intro _ a _ b _; rw [Lh_1_zero, Lg.dist1_one]; simp
    | succ c ih =>
      intro hc a ha b hb
      have e : Lh L a b (c + 1) 1 = (P23 (Lh L) a b c)⁻¹ * Lh L a b c 1 := by
        unfold P23; rw [two a (b + 1) c, two a b c]; group
      have hp := dist_P23_Lh Lg L a b c
      have h1 := h23 a b c ha hb (by omega)
      rw [e]
      calc Lg.dist1 ((P23 (Lh L) a b c)⁻¹ * Lh L a b c 1)
          ≤ Lg.dist1 (P23 (Lh L) a b c)⁻¹ + Lg.dist1 (Lh L a b c 1) := E.dist_mul _ _
        _ ≤ s + c * s := by
            rw [Lg.dist1_inv, hp]; exact add_le_add h1 (ih (by omega) a ha b hb)
        _ = ((c + 1 : ℕ) : ℝ) * s := by push_cast; ring
  have c1 : ∀ c, c ≤ W → ∀ b, b ≤ W → ∀ a, a < W → Lg.dist1 (Lh L a b c 0) ≤ (b + c) * s := by
    intro c
    induction c with
    | zero =>
      intro _ b
      induction b with
      | zero => intro _ a _; rw [Lh_0_zero, Lg.dist1_one]; simp
      | succ b ihb =>
        intro hb a ha
        have e : Lh L a (b + 1) 0 0 = (P12 (Lh L) a b 0)⁻¹ * Lh L a b 0 0 := by
          unfold P12; rw [Lh_1_zero L (a + 1) b, Lh_1_zero L a b]; group
        have hp := dist_P12_Lh Lg L a b 0
        have h1 := h12 a b 0 ha (by omega) (by omega)
        rw [e]
        calc Lg.dist1 ((P12 (Lh L) a b 0)⁻¹ * Lh L a b 0 0)
            ≤ Lg.dist1 (P12 (Lh L) a b 0)⁻¹ + Lg.dist1 (Lh L a b 0 0) := E.dist_mul _ _
          _ ≤ s + ((b : ℝ) + ((0 : ℕ) : ℝ)) * s := by
              rw [Lg.dist1_inv, hp]; exact add_le_add h1 (ihb (by omega) a ha)
          _ = (((b + 1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) * s := by push_cast; ring
    | succ c ihc =>
      intro hc b hb a ha
      have e : Lh L a b (c + 1) 0 = (P13 (Lh L) a b c)⁻¹ * Lh L a b c 0 := by
        unfold P13; rw [two (a + 1) b c, two a b c]; group
      have hp := dist_P13_Lh Lg L a b c
      have h1 := h13 a b c ha hb (by omega)
      rw [e]
      calc Lg.dist1 ((P13 (Lh L) a b c)⁻¹ * Lh L a b c 0)
          ≤ Lg.dist1 (P13 (Lh L) a b c)⁻¹ + Lg.dist1 (Lh L a b c 0) := E.dist_mul _ _
        _ ≤ s + ((b : ℝ) + (c : ℝ)) * s := by
            rw [Lg.dist1_inv, hp]; exact add_le_add h1 (ihc (by omega) b hb a ha)
        _ = (((b : ℕ) : ℝ) + ((c + 1 : ℕ) : ℝ)) * s := by push_cast; ring
  exact ⟨two, c2, c1⟩

end Cube7

end Lat3
end UVLean
