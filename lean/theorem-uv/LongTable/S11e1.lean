/- Reply 24, job B1 step 3 (part 3): locality of the closed cells. No `sorry`. -/
import LongTable.S11c2
import LongTable.Dist
import LongTable.Decay2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor} [∀ i, NeZero (n' i)]

open Cube

theorem pcell_card (N : ℕ) (q : Site n) : (pcell (n' := n') N q).card ≤ 3 * (N + 1) ^ 3 := by
  let Box : Finset Cube7.ZP := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (0 : ℤ) N)
  have hBox : Box.card = (N + 1) ^ 3 := by
    simp [Box, Fintype.card_piFinset]
  have hsub : pcell (n' := n') N q ⊆ (Box ×ˢ (Finset.univ : Finset (Fin 3))).image
      (fun p => (embSite N n' q + dsp n' p.1, p.2)) := by
    intro u hu
    unfold pcell at hu
    obtain ⟨zz, hzz, hu1⟩ := (Finset.mem_filter.mp hu).2
    refine Finset.mem_image.mpr ⟨(zz, u.2), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      simp only [Box, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      exact hzz.1 i
    · ext <;> simp [hu1]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, hBox]
  simp [mul_comm]

theorem dst_pcell_link (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (h4 : ∀ i, 4 ≤ n i) (q : Site n) (u : Site n' × Fin 3) (hu : u ∈ pcell (n' := n') N q) (l : Link n')
    (hl : csS (n := n) N l.1 = q) : dst u.1 l.1 ≤ N := by
  unfold pcell at hu
  obtain ⟨zz, hzz, hu1⟩ := (Finset.mem_filter.mp hu).2
  have hlz := site_decomp (n := n) N hN h hn l.1
  rw [hl] at hlz
  apply dst_le
  intro i
  have hn4 : 4 * N ≤ n' i := by rw [h i]; have := h4 i; nlinarith
  have hNi : NeZero (n' i) := inferInstance
  have e : u.1 i - l.1 i = (((zz i - (rmv N l.1 i)) : ℤ) : ZMod (n' i)) := by
    rw [hu1]
    conv_lhs => rw [show l.1 i = (embSite N n' q + dsp n' (rmv N l.1)) i from by rw [← hlz]]
    simp [dsp]
  rw [e]
  have hb1 := hzz.1 i
  have hb2 : (0 : ℤ) ≤ (rmv N l.1 i) := by simp [rmv]
  have hb3 : (rmv N l.1 i) < N := by simp [rmv]; exact rm_lt N hN _ i
  rw [cd_of_int (n' i) _ (by
    have : ((zz i - rmv N l.1 i).natAbs : ℤ) ≤ N := by
      have := abs_le.mpr (⟨by omega, by omega⟩ : -(N : ℤ) ≤ zz i - rmv N l.1 i ∧ zz i - rmv N l.1 i ≤ N)
      rw [Int.natCast_natAbs]; exact this
    omega)]
  have : ((zz i - rmv N l.1 i).natAbs : ℤ) ≤ N := by
    have := abs_le.mpr (⟨by omega, by omega⟩ : -(N : ℤ) ≤ zz i - rmv N l.1 i ∧ zz i - rmv N l.1 i ≤ N)
    rw [Int.natCast_natAbs]; exact this
  omega

end Blk
end Lat3
end UVLean
