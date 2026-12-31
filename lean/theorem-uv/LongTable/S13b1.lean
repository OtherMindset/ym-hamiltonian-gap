/- Reply 31, job K1 (the group algebra, reply 26 section 3): for configurations `U(h,V)`, `U(b,V)` and a function pair
`(k, p)`, the gauge transform of `U(h,V)` by `α = p k` is `U(h̃,1)` with `h̃_e = α_e h_e b_e⁻¹ α_e⁻¹ b̂_e`
(`β_e = b_e⁻¹ α_e⁻¹ b̂_e`), on every set of links on which `B = k U(b,V) k'⁻¹` and `b̂ = p B p'⁻¹` is `1` on tree and
edge links.  No `sorry`. -/
import LongTable.S8b2
import LongTable.Lattice3

open scoped Classical
open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- `h̃_e = α_e h_e β_e`, `α_e = p(w) k(w)`, `β_e = b_e⁻¹ α_e⁻¹ b̂_e`, `b̂ = p B p'⁻¹` -/
def htilde (hh b : Link n' → G) (B : Conf n' G) (k p : Site n' → G) : Link n' → G := fun l =>
  (p l.1 * k l.1) * hh l * ((b l)⁻¹ * ((p l.1 * k l.1)⁻¹ * gact p B l))

/-- `Ucfg` is `h_l b_l⁻¹ U(b,V)_l` off tree and edge links, and equal to `U(b,V)` on them -/
theorem Ucfg_swap (N : ℕ) (hh b : Link n' → G) (V : Conf n G) (l : Link n') :
    Ucfg N hh V l = if isTree N l ∨ isEdge N l then Ucfg N b V l else hh l * (b l)⁻¹ * Ucfg N b V l := by
  unfold Ucfg
  by_cases ht : isTree N l
  · simp [ht]
  · by_cases hc : isCross N l
    · by_cases he : isEdge N l
      · simp [ht, hc, he]
      · simp [ht, hc, he]
    · have he : ¬ isEdge N l := fun h => hc h.2
      simp [ht, hc, he]

/-- **K1 (group algebra).** -/
theorem K1_alg (N : ℕ) (hh b : Link n' → G) (V : Conf n G) (B : Conf n' G) (k p : Site n' → G)
    (Q : Set (Link n'))
    (hB : ∀ l ∈ Q, B l = gact k (Ucfg N b V) l)
    (hb : ∀ l ∈ Q, (isTree N l ∨ isEdge N l) → gact p B l = 1) :
    ∀ l ∈ Q, gact (fun w => p w * k w) (Ucfg N hh V) l = Ucfg N (htilde hh b B k p) (1 : Conf n G) l := by
  intro l hl
  have hBl := hB l hl
  have hgp : gact p B l = p l.1 * B l * (p (shift l.2 l.1))⁻¹ := rfl
  have hgk : B l = k l.1 * Ucfg N b V l * (k (shift l.2 l.1))⁻¹ := hBl
  by_cases hte : isTree N l ∨ isEdge N l
  · have h1 := hb l hl hte
    have hs := Ucfg_swap N hh b V l
    rw [if_pos hte] at hs
    have hone : Ucfg N (htilde hh b B k p) (1 : Conf n G) l = 1 := by
      unfold Ucfg
      rcases hte with ht | he
      · simp [ht]
      · have hc : isCross N l := he.2
        have hnt : ¬ isTree N l := fun h => by have := h.2; have : rm N l.1 l.2 + 1 = N := hc; omega
        simp [hnt, hc, he]
    rw [hone, ← h1]
    show (p l.1 * k l.1) * Ucfg N hh V l * ((p (shift l.2 l.1) * k (shift l.2 l.1)))⁻¹ = gact p B l
    rw [hs, hgp, hgk]; group
  · have hs := Ucfg_swap N hh b V l
    rw [if_neg hte] at hs
    have hfree : Ucfg N (htilde hh b B k p) (1 : Conf n G) l = htilde hh b B k p l * Ucfg N (1 : Link n' → G) (1 : Conf n G) l := by
      have := Ucfg_swap N (htilde hh b B k p) (1 : Link n' → G) (1 : Conf n G) l
      rw [if_neg hte] at this
      simpa using this
    have h1 : Ucfg N (1 : Link n' → G) (1 : Conf n G) l = 1 := by
      rw [Ucfg_one]; split_ifs <;> rfl
    rw [hfree, h1]
    show (p l.1 * k l.1) * Ucfg N hh V l * ((p (shift l.2 l.1) * k (shift l.2 l.1)))⁻¹ = htilde hh b B k p l * 1
    unfold htilde
    rw [hs, hgp, hgk]; group

end Blk
end Lat3
end UVLean
