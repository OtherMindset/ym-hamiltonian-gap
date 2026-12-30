/- Reply 23, B2 (part 6): the edge links of the cells, `Ucfg` reads `h` on free links only. No `sorry`. -/
import LongTable.S8m5

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open Cube7

/-- the edge link of the coarse link `b` -/
def eLk (N : ℕ) (n' : Tor) {n : Tor} (b : Link n) : Link n' :=
  (embSite N n' b.1 + (N - 1) • ee n' b.2, b.2)

theorem eLk_edge (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (b : Link n) :
    isEdge N (eLk N n' b) := by
  have hd := emb_digits N hN h hn b.1 b.2 (i := N - 1) (by omega)
  refine ⟨fun j hj => ?_, ?_⟩
  · show rm N (embSite N n' b.1 + (N - 1) • ee n' b.2) j = 0
    rw [(hd j).1, if_neg (show j ≠ b.2 from hj)]
  · show rm N (embSite N n' b.1 + (N - 1) • ee n' b.2) b.2 + 1 = N
    rw [(hd b.2).1]; simp; omega

theorem cl_eLk (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (b : Link n) :
    cl N (eLk N n' b) = b := by
  have hd := emb_digits N hN h hn b.1 b.2 (i := N - 1) (by omega)
  obtain ⟨q, μ⟩ := b
  simp only [cl, eLk]
  congr 1
  funext j
  haveI : NeZero (n j) := ⟨(hn j).ne'⟩
  simp only [csS, (hd j).2, ZMod.natCast_zmod_val]

theorem eLk_cl (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (l : Link n')
    (he : isEdge N l) : eLk N n' (cl (n := n) N l) = l := by
  obtain ⟨z, μ⟩ := l
  have hs := site_decomp (n := n) N hN h hn z
  simp only [cl, eLk]
  have : dsp n' (rmv N z) = (N - 1) • ee n' μ := by
    funext j
    have hj : rm N z j = if j = μ then N - 1 else 0 := by
      by_cases hjμ : j = μ
      · subst hjμ; have := he.2; simp only at this; simp; omega
      · simp [hjμ, he.1 j hjμ]
    simp only [dsp, rmv, hj, ee, Pi.smul_apply, Pi.single_apply, nsmul_eq_mul]
    by_cases hjμ : j = μ
    · subst hjμ
      have : 1 ≤ N := hN
      simp [Nat.cast_sub this]
    · simp [hjμ]
  rw [← this]; exact Prod.ext hs.symm rfl

open Classical in
theorem Ucfg_congr_free (N : ℕ) (hh hh' : Link n' → G) (V : Conf n G)
    (hf : ∀ l, isFree N l → hh l = hh' l) : Ucfg N hh V = Ucfg N hh' V := by
  funext l
  unfold Ucfg
  by_cases ht : isTree N l
  · simp only [if_pos ht]
  · by_cases hc : isCross N l
    · by_cases he : isEdge N l
      · simp only [if_neg ht, if_pos hc, if_pos he]
      · simp only [if_neg ht, if_pos hc, if_neg he, hf l ⟨ht, he⟩]
    · have he : ¬ isEdge N l := fun he => hc (by have := he.2; exact this)
      simp only [if_neg ht, if_neg hc, hf l ⟨ht, he⟩]

open Classical in
theorem measurable_Ucfg (N : ℕ) (V : Conf n G) (hV : Measurable V) :
    Measurable (fun hh : Link n' → G => Ucfg N hh V) := by
  refine measurable_pi_iff.2 (fun l => ?_)
  unfold Ucfg
  by_cases ht : isTree N l
  · simp only [if_pos ht]; exact measurable_const
  · by_cases hc : isCross N l
    · by_cases he : isEdge N l
      · simp only [if_neg ht, if_pos hc, if_pos he]; exact measurable_const
      · simp only [if_neg ht, if_pos hc, if_neg he]
        exact (measurable_pi_apply l).mul_const _
    · simp only [if_neg ht, if_neg hc]; exact measurable_pi_apply l

end Blk
end Lat3
end UVLean
