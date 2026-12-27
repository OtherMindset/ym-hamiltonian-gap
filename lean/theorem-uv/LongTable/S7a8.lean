/- Section 7, job A3 (part 3): links and walks in the flat cube.  No `sorry`. -/
import LongTable.S7a7

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

abbrev Pos := ℕ × ℕ × ℕ

/-- the endpoint of the link in direction `μ` from `u` -/
def stp (μ : Fin 3) (u : Pos) : Pos :=
  match μ with
  | 0 => (u.1 + 1, u.2.1, u.2.2)
  | 1 => (u.1, u.2.1 + 1, u.2.2)
  | 2 => (u.1, u.2.1, u.2.2 + 1)

def lk (L : LF G) (u : Pos) (μ : Fin 3) : G := L u.1 u.2.1 u.2.2 μ
def hp (L : LF G) (u : Pos) : G := hh L u.1 u.2.1 u.2.2

/-- both ends of the link lie in the cube `{0..W}³` -/
def okLink (W : ℕ) (u : Pos) (μ : Fin 3) : Prop :=
  (stp μ u).1 ≤ W ∧ (stp μ u).2.1 ≤ W ∧ (stp μ u).2.2 ≤ W

theorem Lh_def (L : LF G) (u : Pos) (μ : Fin 3) :
    Lh L u.1 u.2.1 u.2.2 μ = hp L u * lk L u μ * (hp L (stp μ u))⁻¹ := by
  fin_cases μ <;> rfl

/-- every link of the cube has `dist1 ≤ 2 W s` after the comb gauge -/
theorem link_bound (Lg : LieData G) (E : LieEst Lg) (L : LF G) (W : ℕ) (s : ℝ) (hs0 : 0 ≤ s)
    (h12 : ∀ a b c, a < W → b < W → c ≤ W → Lg.dist1 (P12 L a b c) ≤ s)
    (h13 : ∀ a b c, a < W → b ≤ W → c < W → Lg.dist1 (P13 L a b c) ≤ s)
    (h23 : ∀ a b c, a ≤ W → b < W → c < W → Lg.dist1 (P23 L a b c) ≤ s) :
    ∀ u μ, okLink W u μ → Lg.dist1 (Lh L u.1 u.2.1 u.2.2 μ) ≤ 2 * W * s := by
  obtain ⟨t2, t1, t0⟩ := flat_cube Lg E L W s hs0 h12 h13 h23
  rintro ⟨a, b, c⟩ μ hok
  have hs : (0 : ℝ) ≤ W * s := by positivity
  fin_cases μ
  · obtain ⟨ha, hb, hc⟩ := hok
    simp only [stp] at ha hb hc
    have := t0 c hc b hb a (by omega)
    refine this.trans ?_
    have : ((b : ℝ) + c) ≤ 2 * W := by
      have : (b : ℝ) ≤ W := by exact_mod_cast hb
      have : (c : ℝ) ≤ W := by exact_mod_cast hc
      linarith
    nlinarith
  · obtain ⟨ha, hb, hc⟩ := hok
    simp only [stp] at ha hb hc
    have := t1 c hc a ha b (by omega)
    refine this.trans ?_
    have : (c : ℝ) ≤ W := by exact_mod_cast hc
    nlinarith
  · show Lg.dist1 (Lh L a b c 2) ≤ _
    rw [t2, Lg.dist1_one]; positivity

/-- walks of `ℓ` links inside the cube, with their holonomy `g` -/
inductive Walk (L : LF G) (W : ℕ) : Pos → Pos → G → ℕ → Prop
  | nil (u : Pos) : Walk L W u u 1 0
  | fwd (u : Pos) (μ : Fin 3) (v : Pos) (g : G) (ℓ : ℕ) : okLink W u μ → Walk L W (stp μ u) v g ℓ →
      Walk L W u v (lk L u μ * g) (ℓ + 1)
  | bwd (u w : Pos) (μ : Fin 3) (v : Pos) (g : G) (ℓ : ℕ) : stp μ w = u → okLink W w μ → Walk L W w v g ℓ →
      Walk L W u v ((lk L w μ)⁻¹ * g) (ℓ + 1)

theorem walk_gauge (Lg : LieData G) (E : LieEst Lg) (L : LF G) (W : ℕ) (s : ℝ) (hs0 : 0 ≤ s)
    (hlink : ∀ u μ, okLink W u μ → Lg.dist1 (Lh L u.1 u.2.1 u.2.2 μ) ≤ 2 * W * s)
    {u v : Pos} {g : G} {ℓ : ℕ} (hw : Walk L W u v g ℓ) :
    Lg.dist1 (hp L u * g * (hp L v)⁻¹) ≤ ℓ * (2 * W * s) := by
  induction hw with
  | nil u => simp [Lg.dist1_one]
  | fwd u μ v g ℓ hok _ ih =>
    have e : hp L u * (lk L u μ * g) * (hp L v)⁻¹ =
        Lh L u.1 u.2.1 u.2.2 μ * (hp L (stp μ u) * g * (hp L v)⁻¹) := by
      rw [Lh_def]; group
    rw [e]
    calc _ ≤ _ := E.dist_mul _ _
      _ ≤ 2 * W * s + ℓ * (2 * W * s) := add_le_add (hlink u μ hok) ih
      _ = ((ℓ + 1 : ℕ) : ℝ) * (2 * W * s) := by push_cast; ring
  | bwd u w μ v g ℓ hu hok _ ih =>
    have e : hp L u * ((lk L w μ)⁻¹ * g) * (hp L v)⁻¹ =
        (Lh L w.1 w.2.1 w.2.2 μ)⁻¹ * (hp L w * g * (hp L v)⁻¹) := by
      rw [Lh_def, ← hu]; group
    rw [e]
    calc _ ≤ _ := E.dist_mul _ _
      _ ≤ 2 * W * s + ℓ * (2 * W * s) := by
          rw [Lg.dist1_inv]; exact add_le_add (hlink w μ hok) ih
      _ = ((ℓ + 1 : ℕ) : ℝ) * (2 * W * s) := by push_cast; ring

/-- A3, corollary: two walks in the cube with the same ends and `ℓ + ℓ'` links in total have holonomies
that differ by `dist1 ≤ 2 W ℓ s`. -/
theorem walk_walk (Lg : LieData G) (E : LieEst Lg) (L : LF G) (W : ℕ) (s : ℝ) (hs0 : 0 ≤ s)
    (hlink : ∀ u μ, okLink W u μ → Lg.dist1 (Lh L u.1 u.2.1 u.2.2 μ) ≤ 2 * W * s)
    {u v : Pos} {g g' : G} {ℓ ℓ' : ℕ} (hw : Walk L W u v g ℓ) (hw' : Walk L W u v g' ℓ') :
    Lg.dist1 (g * g'⁻¹) ≤ (ℓ + ℓ' : ℕ) * (2 * W * s) := by
  have h1 := walk_gauge Lg E L W s hs0 hlink hw
  have h2 := walk_gauge Lg E L W s hs0 hlink hw'
  have e : g * g'⁻¹ = (hp L u)⁻¹ * ((hp L u * g * (hp L v)⁻¹) * (hp L u * g' * (hp L v)⁻¹)⁻¹) * (hp L u)⁻¹⁻¹ := by
    group
  rw [e, Lg.dist1_conj]
  calc _ ≤ _ := E.dist_mul _ _
    _ ≤ ℓ * (2 * W * s) + ℓ' * (2 * W * s) := by
        rw [Lg.dist1_inv]; exact add_le_add h1 h2
    _ = _ := by push_cast; ring

end Cube7

end Lat3
end UVLean
