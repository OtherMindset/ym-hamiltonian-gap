/- Reply 26, job K1 (algebraic part): the translation formula. If `θ` is a gauge in which the tree and edge links
of `U(b,V)` are trivial then `θ·U(h,V) = U(h̃,1)` with `h̃_e = α_e h_e β_e`, `α = θ_{e⁻}`,
`β_e = b_e⁻¹ α_e⁻¹ b̂_e`, `b̂ = θ·U(b,V)`. Valid on every link (take the hypothesis on the links where it is needed).
No `sorry`. -/
import LongTable.S8m4

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

open scoped Classical

variable {n n' : Tor}
variable {G : Type} [Group G]

/-- `h` made trivial off the free links -/
noncomputable def fr (N : ℕ) (h : Link n' → G) : Link n' → G := fun l => if isFree N l then h l else 1

theorem Ucfg_split (N : ℕ) (h b : Link n' → G) (V : Conf n G) (l : Link n') :
    Ucfg N h V l = fr N h l * (fr N b l)⁻¹ * Ucfg N b V l := by
  unfold fr Ucfg
  by_cases ht : isTree N l
  · have hf : ¬ isFree N l := fun hh => hh.1 ht
    simp [ht, hf]
  · by_cases hc : isCross N l
    · by_cases he : isEdge N l
      · have hf : ¬ isFree N l := fun hh => hh.2 he
        simp [ht, hc, he, hf]
      · have hf : isFree N l := ⟨ht, he⟩
        simp [ht, hc, he, hf]
    · have he : ¬ isEdge N l := fun hh => hc hh.2
      have hf : isFree N l := ⟨ht, he⟩
      simp [ht, hc, he, hf]

/-- the transformed field `h̃` of reply 26, K1: `α_e = θ(e⁻)`, `β_e = b_e⁻¹ α_e⁻¹ b̂_e`, `b̂ = θ·U(b,V)` -/
noncomputable def htil (N : ℕ) (θ : Site n' → G) (b h : Link n' → G) (V : Conf n G) : Link n' → G :=
  fun l => θ l.1 * h l * ((fr N b l)⁻¹ * (θ l.1)⁻¹ * gact θ (Ucfg N b V) l)

theorem K1_alg (N : ℕ) (θ : Site n' → G) (b h : Link n' → G) (V : Conf n G)
    (l : Link n') (hb : ¬ isFree N l → gact θ (Ucfg N b V) l = 1) :
    gact θ (Ucfg N h V) l = Ucfg N (htil N θ b h V) (1 : Link n' → G) l := by
  by_cases hf : isFree N l
  · have e := Ucfg_split N h b V l
    have e1 : gact θ (Ucfg N h V) l =
        θ l.1 * fr N h l * (fr N b l)⁻¹ * (θ l.1)⁻¹ * gact θ (Ucfg N b V) l := by
      unfold gact; rw [e]; group
    rw [e1]
    -- right-hand side
    have e2 : Ucfg N (htil N θ b h V) (1 : Link n' → G) l = htil N θ b h V l := by
      unfold Ucfg
      have ht : ¬ isTree N l := hf.1
      by_cases hc : isCross N l
      · have he : ¬ isEdge N l := hf.2
        simp [ht, hc, he]
      · simp [ht, hc]
    rw [e2]
    unfold htil
    have : fr N h l = h l := by simp [fr, hf]
    rw [this]; group
  · have h1 := hb hf
    have e2 : Ucfg N (htil N θ b h V) (1 : Link n' → G) l = 1 := by
      unfold Ucfg
      by_cases ht : isTree N l
      · simp [ht]
      · have he : isEdge N l := by
          by_contra hh; exact hf ⟨ht, hh⟩
        have hc : isCross N l := he.2
        simp [ht, hc, he]
    rw [e2]
    have e := Ucfg_split N h b V l
    have h0 : fr N h l = 1 := by simp [fr, hf]
    have h0' : fr N b l = 1 := by simp [fr, hf]
    have : gact θ (Ucfg N h V) l = gact θ (Ucfg N b V) l := by
      unfold gact; rw [e, h0, h0']; simp
    rw [this, h1]

/-- for `h = b`, `h̃ = b̂` on the free links -/
theorem htil_self (N : ℕ) (θ : Site n' → G) (b : Link n' → G) (V : Conf n G) (l : Link n') (hf : isFree N l) :
    htil N θ b b V l = gact θ (Ucfg N b V) l := by
  unfold htil
  have : fr N b l = b l := by simp [fr, hf]
  rw [this]; group

end Blk
end Lat3
end UVLean
