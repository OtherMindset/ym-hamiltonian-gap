/- Reply 21, job B (part 4): concatenation and reversal of walks in the flat cube. No `sorry`. -/
import LongTable.S7a8

namespace UVLean
namespace Lat3
namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

theorem Walk.append {L : LF G} {W : ℕ} {u v w : Pos} {g g' : G} {ℓ ℓ' : ℕ}
    (h1 : Walk L W u v g ℓ) (h2 : Walk L W v w g' ℓ') : Walk L W u w (g * g') (ℓ + ℓ') := by
  induction h1 with
  | nil u => simpa using h2
  | fwd u μ v g ℓ hok _ ih =>
    have := Walk.fwd u μ w (g * g') (ℓ + ℓ') hok (ih h2)
    rw [show lk L u μ * g * g' = lk L u μ * (g * g') by rw [mul_assoc],
      show ℓ + 1 + ℓ' = ℓ + ℓ' + 1 by omega]
    exact this
  | bwd u w' μ v g ℓ hu hok _ ih =>
    have := Walk.bwd u w' μ w (g * g') (ℓ + ℓ') hu hok (ih h2)
    rw [show (lk L w' μ)⁻¹ * g * g' = (lk L w' μ)⁻¹ * (g * g') by rw [mul_assoc],
      show ℓ + 1 + ℓ' = ℓ + ℓ' + 1 by omega]
    exact this

theorem Walk.symm {L : LF G} {W : ℕ} {u v : Pos} {g : G} {ℓ : ℕ} (h : Walk L W u v g ℓ) :
    Walk L W v u g⁻¹ ℓ := by
  induction h with
  | nil u => simpa using Walk.nil (L := L) (W := W) u
  | fwd u μ v g ℓ hok _ ih =>
    have step : Walk L W (stp μ u) u (lk L u μ)⁻¹ 1 := by
      have := Walk.bwd (L := L) (W := W) (stp μ u) u μ u (1 : G) 0 rfl hok (Walk.nil u)
      simpa using this
    have := Walk.append ih step
    rw [show (lk L u μ * g)⁻¹ = g⁻¹ * (lk L u μ)⁻¹ by group]
    exact this
  | bwd u w μ v g ℓ hu hok _ ih =>
    have step : Walk L W w u (lk L w μ * 1) (0 + 1) := by
      subst hu
      exact Walk.fwd w μ _ 1 0 hok (Walk.nil _)
    have := Walk.append ih step
    rw [show ((lk L w μ)⁻¹ * g)⁻¹ = g⁻¹ * (lk L w μ * 1) by group,
      show ℓ + 1 = ℓ + (0 + 1) by omega]
    exact this

end Cube7
end Lat3
end UVLean
