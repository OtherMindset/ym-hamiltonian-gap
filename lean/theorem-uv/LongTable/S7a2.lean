/- Section 7, job A1: `LieEst`, for `U(1)` and `SU(2)`.  No `sorry`. -/
import LongTable.S7a1

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open SU2k

/-- the estimates that `Lemma C` and `Lemma D` need from the group -/
structure LieEst {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (Lg : LieData G) where
  C : ℝ
  C_ge : 1 ≤ C
  dist_mul : ∀ g h, Lg.dist1 (g * h) ≤ Lg.dist1 g + Lg.dist1 h
  ad_sub : ∀ g v, ‖Lg.Ad g v - v‖ ≤ C * Lg.dist1 g * ‖v‖
  log_sum6 : ∀ (g₁ g₂ g₃ g₄ g₅ g₆ : G) (s : ℝ), 0 ≤ s → s ≤ 1 / 100 →
    Lg.dist1 g₁ ≤ s → Lg.dist1 g₂ ≤ s → Lg.dist1 g₃ ≤ s → Lg.dist1 g₄ ≤ s → Lg.dist1 g₅ ≤ s →
    Lg.dist1 g₆ ≤ s → g₁ * g₂ * g₃ * g₄ * g₅ * g₆ = 1 →
    ‖Lg.Log g₁ + Lg.Log g₂ + Lg.Log g₃ + Lg.Log g₄ + Lg.Log g₅ + Lg.Log g₆‖ ≤ C * s ^ 2

/-! ### a product estimate in a normed ring -/

theorem prod_one_add {R : Type*} [NormedRing R] (s : ℝ) (hs : 0 ≤ s) :
    ∀ l : List R, (∀ a ∈ l, ‖a‖ ≤ s) →
      ‖l.sum‖ ≤ l.length * s ∧
      ‖(l.map (fun a => 1 + a)).prod - 1 - l.sum‖ ≤ (1 + s) ^ l.length - 1 - l.length * s := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    have ha : ‖a‖ ≤ s := h a (by simp)
    obtain ⟨h1, h2⟩ := ih (fun b hb => h b (by simp [hb]))
    set S := l.sum with hS
    set E := (l.map (fun a => 1 + a)).prod - 1 - S with hE
    have hX : (l.map (fun a => 1 + a)).prod = 1 + S + E := by rw [hE]; abel
    constructor
    · simp only [List.sum_cons, List.length_cons]
      calc ‖a + S‖ ≤ ‖a‖ + ‖S‖ := norm_add_le _ _
        _ ≤ s + l.length * s := add_le_add ha h1
        _ = ((l.length + 1 : ℕ) : ℝ) * s := by push_cast; ring
    · simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
      rw [hX]
      have e : (1 + a) * (1 + S + E) - 1 - (a + S) = E + a * S + a * E := by noncomm_ring
      rw [e]
      have hn := l.length
      calc ‖E + a * S + a * E‖ ≤ ‖E‖ + ‖a * S‖ + ‖a * E‖ := by
            calc ‖E + a * S + a * E‖ ≤ ‖E + a * S‖ + ‖a * E‖ := norm_add_le _ _
              _ ≤ ‖E‖ + ‖a * S‖ + ‖a * E‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ((1 + s) ^ l.length - 1 - l.length * s) + s * (l.length * s) +
              s * ((1 + s) ^ l.length - 1 - l.length * s) := by
            have hE0 : 0 ≤ (1 + s) ^ l.length - 1 - l.length * s := le_trans (norm_nonneg _) h2
            exact add_le_add (add_le_add h2 ((norm_mul_le _ _).trans (mul_le_mul ha h1 (norm_nonneg _) hs)))
              ((norm_mul_le _ _).trans (mul_le_mul ha h2 (norm_nonneg _) hs))
        _ = (1 + s) ^ (l.length + 1) - 1 - ((l.length + 1 : ℕ) : ℝ) * s := by
            push_cast; ring

end Lat3
end UVLean
