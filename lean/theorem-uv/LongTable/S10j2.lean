/- Reply 22, A5, part 7: the coordinates of the fibre, the set `𝒢(V)`. No `sorry`. -/
import LongTable.S10j1

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

/-- the free links -/
abbrev Xfree (n' : Tor) (N : ℕ) : Type := {l : Link n' // isFree N l}

open Classical in
/-- extension by `0` of a field on the free links -/
noncomputable def ext0 (N : ℕ) (x : Xfree n' N → Lg.𝔤) : Link n' → Lg.𝔤 :=
  fun l => if hl : isFree N l then x ⟨l, hl⟩ else 0

open Classical in
/-- extension by `1` of a configuration on the free links -/
noncomputable def ext1 (N : ℕ) (h : Xfree n' N → G) : Link n' → G :=
  fun l => if hl : isFree N l then h ⟨l, hl⟩ else 1

theorem ext0_free (N : ℕ) (x : Xfree n' N → Lg.𝔤) (e : Xfree n' N) : ext0 Lg N x e.1 = x e := by
  unfold ext0; rw [dif_pos e.2]

theorem ext0_nonfree (N : ℕ) (x : Xfree n' N → Lg.𝔤) (l : Link n') (hl : ¬ isFree N l) :
    ext0 Lg N x l = 0 := by
  unfold ext0; rw [dif_neg hl]

theorem ext1_free (N : ℕ) (h : Xfree n' N → G) (e : Xfree n' N) : ext1 N h e.1 = h e := by
  unfold ext1; rw [dif_pos e.2]

theorem ext1_nonfree (N : ℕ) (h : Xfree n' N → G) (l : Link n') (hl : ¬ isFree N l) : ext1 N h l = 1 := by
  unfold ext1; rw [dif_neg hl]

theorem measurable_ext1 (N : ℕ) : Measurable (fun h : Xfree n' N → G => ext1 N h) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold ext1
  by_cases hl : isFree N l
  · simp only [dif_pos hl]; exact measurable_pi_apply _
  · simp only [dif_neg hl]; exact measurable_const

theorem measurable_ext0 (N : ℕ) : Measurable (fun x : Xfree n' N → Lg.𝔤 => ext0 Lg N x) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold ext0
  by_cases hl : isFree N l
  · simp only [dif_pos hl]; exact measurable_pi_apply _
  · simp only [dif_neg hl]; exact measurable_const

open Classical in
theorem Ucfg_ext [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ) (g : ℝ) (V : Conf n G)
    (x : Xfree n' N → Lg.𝔤) :
    Ucfg N (ext1 N (fun e => Lg.expo (g • x e))) V =
      Ext.Uxv Lg g (Ucfg N (1 : Link n' → G) V) (ext0 Lg N x) := by
  funext l
  unfold Ext.Uxv Ucfg
  by_cases hf : isFree N l
  · have e1 : ext1 N (fun e => Lg.expo (g • x e)) l = Lg.expo (g • ext0 Lg N x l) := by
      have := ext1_free N (fun e => Lg.expo (g • x e)) ⟨l, hf⟩
      have h2 := ext0_free Lg N x ⟨l, hf⟩
      simp only at this h2
      rw [this, h2]
    by_cases hc : isCross N l
    · have he : ¬ isEdge N l := hf.2
      rw [if_neg hf.1, if_pos hc, if_neg he, if_neg hf.1, if_pos hc, if_neg he, e1]
      simp
    · rw [if_neg hf.1, if_neg hc, if_neg hf.1, if_neg hc, e1]; simp
  · have h0 : ext0 Lg N x l = 0 := ext0_nonfree Lg N x l hf
    have h1 : ext1 N (fun e => Lg.expo (g • x e)) l = 1 := ext1_nonfree N _ l hf
    rw [h0, h1, smul_zero, Lg.expo_zero, one_mul]
    have hf' : isTree N l ∨ isEdge N l := by
      by_contra hcon
      push_neg at hcon
      exact hf ⟨hcon.1, hcon.2⟩
    rcases hf' with ht | he
    · rw [if_pos ht, if_pos ht]
    · have ht : ¬ isTree N l := fun ht => tree_not_edge N l ht he
      have hc : isCross N l := he.2
      rw [if_neg ht, if_pos hc, if_pos he, if_neg ht, if_pos hc, if_pos he]

end Blk
end Lat3
end UVLean
