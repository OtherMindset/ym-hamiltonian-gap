/- Reply 30: `V̂` — the box configuration in the comb gauge, extended by `1`, as a configuration of a torus `n₀`.
Defined from the cube configuration `L : LF G` for every `L`.  No `sorry`. -/
import LongTable.S10e1
import LongTable.S11n1
import LongTable.S12l4

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Cube7
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- `V̂`: on the box `[0,W]³` at `ob`, the comb-gauged links of `L` (links with both ends in the box), else `1` -/
noncomputable def Vhat {n₀ : Tor} (L : LF G) (W : ℕ) (ob : Site n₀) : Conf n₀ G := fun l =>
  if h : ∃ u : Pos, u.1 ≤ W ∧ u.2.1 ≤ W ∧ u.2.2 ≤ W ∧ csite ob u = l.1 then
    (if okLink W (Classical.choose h) l.2 then Lh L (Classical.choose h).1 (Classical.choose h).2.1
      (Classical.choose h).2.2 l.2 else 1)
  else 1

theorem Vhat_csite {n₀ : Tor} [∀ i, NeZero (n₀ i)] (L : LF G) (W : ℕ) (hW : ∀ i, W < n₀ i) (ob : Site n₀) (u : Pos)
    (μ : Fin 3) (hu : u.1 ≤ W ∧ u.2.1 ≤ W ∧ u.2.2 ≤ W) (hok : okLink W u μ) :
    Vhat L W ob (csite ob u, μ) = Lh L u.1 u.2.1 u.2.2 μ := by
  have h : ∃ v : Pos, v.1 ≤ W ∧ v.2.1 ≤ W ∧ v.2.2 ≤ W ∧ csite ob v = csite ob u := ⟨u, hu.1, hu.2.1, hu.2.2, rfl⟩
  unfold Vhat
  simp only [dif_pos h]
  have hs := Classical.choose_spec h
  have e : Classical.choose h = u := csite_inj ob W hW ⟨hs.1, hs.2.1, hs.2.2.1⟩ hu hs.2.2.2
  rw [e, if_pos hok]

/-- `V^k` (box gauge) agrees with `V̂` of the box configuration on the links of the box -/
theorem gact_kbox_eq_Vhat {n n₀ : Tor} [∀ i, NeZero (n i)] [∀ i, NeZero (n₀ i)] (V : Conf n G) (o : Site n) (W : ℕ)
    (hW : ∀ i, W < n i) (hW₀ : ∀ i, W < n₀ i) (ob₀ : Site n₀) (u : Pos) (μ : Fin 3)
    (hu : u.1 ≤ W ∧ u.2.1 ≤ W ∧ u.2.2 ≤ W) (hok : okLink W u μ) :
    gact (kbox V o W) V (csite o u, μ) = Vhat (boxLF V o) W ob₀ (csite ob₀ u, μ) := by
  rw [Vhat_csite _ W hW₀ ob₀ u μ hu hok, Lh_def]
  simp only [gact]
  rw [shift_csite, kbox_csite V o W hW u hu, kbox_csite V o W hW _ hok]
  rfl

end Cube7
end Lat3
end UVLean
