/- Reply 18, Lemma 6.5b (geometry 2): the cut-off function `ζ`. -/
import LongTable.Cut1

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- the clamp `min 1 (max 0 (d/N - 1))` -/
def clampN (N : ℕ) (d : ℕ) : ℝ := min 1 (max 0 ((d : ℝ) / N - 1))

theorem clampN_nonneg (N d : ℕ) : 0 ≤ clampN N d := le_min (by norm_num) (le_max_left _ _)
theorem clampN_le_one (N d : ℕ) : clampN N d ≤ 1 := min_le_left _ _

theorem clampN_lip {N : ℕ} (hN : 1 ≤ N) {d d' e : ℕ} (h : d' ≤ d + e) :
    clampN N d' ≤ clampN N d + (e : ℝ) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (d' : ℝ) ≤ d + e := by exact_mod_cast h
  have h2 : (d' : ℝ) / N - 1 ≤ ((d : ℝ) / N - 1) + (e : ℝ) / N := by
    have : (d' : ℝ) / N ≤ (d : ℝ) / N + (e : ℝ) / N := by
      rw [← add_div]; exact div_le_div_of_nonneg_right h1 hNr.le
    linarith
  have h3 : 0 ≤ (e : ℝ) / N := by positivity
  unfold clampN
  generalize (d' : ℝ) / N - 1 = x' at h2 ⊢
  generalize (d : ℝ) / N - 1 = x at h2 ⊢
  generalize (e : ℝ) / N = y at h2 h3 ⊢
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem clampN_far {N d : ℕ} (hN : 1 ≤ N) (h : 2 * N ≤ d) : clampN N d = 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have : (2 : ℝ) * N ≤ d := by exact_mod_cast h
  have h2 : 1 ≤ (d : ℝ) / N - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hNr]; linarith
  unfold clampN
  rw [max_eq_right (by linarith)]
  exact min_eq_left h2

theorem clampN_zero {N : ℕ} (hN : 1 ≤ N) : clampN N 0 = 0 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold clampN
  simp

/-- the cut-off: `ζ z = min over p ∈ Z × box of clampN (dst z (ι p))`, and `1` if `Z = ∅` -/
def zeta {n : Lat3.Tor} (N : ℕ) (Z : Finset (CS n N)) (z : Lat3.Site n) : ℝ :=
  if h : (Z ×ˢ Vf N).Nonempty then
    (Z ×ˢ Vf N).inf' h (fun p => clampN N (dst z (iota N p.1 p.2)))
  else 1

theorem zeta_nonneg {n : Lat3.Tor} (N : ℕ) (Z : Finset (CS n N)) (z : Lat3.Site n) : 0 ≤ zeta N Z z := by
  unfold zeta
  split_ifs with h
  · exact Finset.le_inf' _ _ (fun p _ => clampN_nonneg _ _)
  · norm_num

theorem zeta_le_one {n : Lat3.Tor} (N : ℕ) (Z : Finset (CS n N)) (z : Lat3.Site n) : zeta N Z z ≤ 1 := by
  unfold zeta
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (Finset.inf'_le _ hp).trans (clampN_le_one _ _)
  · exact le_refl _

theorem dst_self {n : Lat3.Tor} (z : Lat3.Site n) : dst z z = 0 := by
  unfold dst
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro i _
  simp [cd]

theorem zeta_lip {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (Z : Finset (CS n N)) (z z' : Lat3.Site n) :
    zeta N Z z' ≤ zeta N Z z + (dst z z' : ℝ) / N := by
  have h0 : (0 : ℝ) ≤ (dst z z' : ℝ) / N := by positivity
  unfold zeta
  split_ifs with h
  · obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_inf' h (fun p => clampN N (dst z (iota N p.1 p.2)))
    rw [hpe]
    refine (Finset.inf'_le _ hp).trans ?_
    apply clampN_lip hN
    calc dst z' (iota N p.1 p.2) ≤ dst z' z + dst z (iota N p.1 p.2) := dst_tri _ _ _
      _ = dst z (iota N p.1 p.2) + dst z z' := by rw [dst_symm z' z]; ring
  · linarith

theorem zeta_eq_one {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (Z : Finset (CS n N)) (z : Lat3.Site n)
    (h : ∀ c' ∈ Z, ∀ t ∈ Vf N, 2 * N ≤ dst z (iota N c' t)) : zeta N Z z = 1 := by
  apply le_antisymm (zeta_le_one N Z z)
  unfold zeta
  split_ifs with hne
  · apply Finset.le_inf'
    intro p hp
    have hp' := Finset.mem_product.mp hp
    rw [clampN_far hN (h p.1 hp'.1 p.2 hp'.2)]
  · exact le_refl _

theorem zeta_eq_zero {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (Z : Finset (CS n N)) {c : CS n N} (hc : c ∈ Z)
    {s : Site} (hs : s ∈ Vf N) : zeta N Z (iota N c s) = 0 := by
  apply le_antisymm _ (zeta_nonneg N Z _)
  have hne : (Z ×ˢ Vf N).Nonempty := ⟨(c, s), Finset.mem_product.mpr ⟨hc, hs⟩⟩
  unfold zeta
  rw [dif_pos hne]
  refine (Finset.inf'_le _ (Finset.mem_product.mpr ⟨hc, hs⟩ : (c, s) ∈ Z ×ˢ Vf N)).trans ?_
  simp only [dst_self, clampN_zero hN, le_refl]

end
end Cube
end UVLean
