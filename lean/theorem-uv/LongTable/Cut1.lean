/- Reply 18, Lemma 6.5b (geometry 1): cell distance, triangle inequality, far cells.  -/
import LongTable.Decay5

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem cd_add_le (M : ℕ) (a b : ZMod M) : cd M (a + b) ≤ cd M a + cd M b :=
  (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

theorem cd_sub_le (M : ℕ) (a b : ZMod M) : cd M (a - b) ≤ cd M a + cd M b := by
  rw [sub_eq_add_neg]
  have := cd_add_le M a (-b)
  rwa [cd_neg] at this

theorem dst_tri {n : Lat3.Tor} (z z' z'' : Lat3.Site n) : dst z z'' ≤ dst z z' + dst z' z'' := by
  apply dst_le
  intro i
  have h : z i - z'' i = (z i - z' i) + (z' i - z'' i) := by ring
  rw [h]
  exact (cd_add_le _ _ _).trans (add_le_add (le_dst z z' i) (le_dst z' z'' i))

/-- sup-distance of two cells -/
def cdc {n : Lat3.Tor} {N : ℕ} (c c' : CS n N) : ℕ :=
  Finset.univ.sup (fun j => cd (n j / N) (c j - c' j))

theorem cdc_symm {n : Lat3.Tor} {N : ℕ} (c c' : CS n N) : cdc c c' = cdc c' c := by
  unfold cdc; congr 1; funext i; rw [← cd_neg, neg_sub]

theorem cdc_tri {n : Lat3.Tor} {N : ℕ} (c c' c'' : CS n N) : cdc c c'' ≤ cdc c c' + cdc c' c'' := by
  unfold cdc
  apply Finset.sup_le
  intro i _
  have h : c i - c'' i = (c i - c' i) + (c' i - c'' i) := by ring
  rw [h]
  refine (cd_add_le _ _ _).trans (add_le_add ?_ ?_)
  · exact Finset.le_sup (f := fun j => cd (n j / N) (c j - c' j)) (Finset.mem_univ i)
  · exact Finset.le_sup (f := fun j => cd (n j / N) (c' j - c'' j)) (Finset.mem_univ i)

theorem cd_one (M : ℕ) (hM : 2 ≤ M) : cd M (1 : ZMod M) ≤ 1 := by
  haveI : NeZero M := ⟨by omega⟩
  have := cd_of_int M 1 (by simp; omega)
  simpa using this.le

theorem touch_cdc {n : Lat3.Tor} {N : ℕ} (hge : ∀ j, 4 ≤ n j / N) {c c' : CS n N} (h : Touch c c') :
    cdc c c' ≤ 1 := by
  apply Finset.sup_le
  intro j _
  have hM := hge j
  rcases h j with h | h | h
  · rw [h]; simp [cd]
  · rw [h]
    have : c j - (c j + 1) = -1 := by ring
    rw [this, cd_neg]; exact cd_one _ (by omega)
  · rw [h]
    have : c j - (c j - 1) = 1 := by ring
    rw [this]; exact cd_one _ (by omega)

theorem cd_ge_of_int (n : ℕ) [NeZero n] (x : ℤ) (B : ℕ) (h0 : B ≤ x.natAbs) (h1 : x.natAbs + B ≤ n) :
    B ≤ cd n (x : ZMod n) := by
  unfold cd
  set v := (x : ZMod n).valMinAbs with hv
  have hv' : (v : ZMod n) = (x : ZMod n) := ZMod.coe_valMinAbs _
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub v x n).mp hv'
  obtain ⟨k, hk⟩ := hdvd
  by_cases hk0 : k = 0
  · subst hk0
    have : x = v := by linarith
    rw [← this]; exact h0
  · have hn : n ≤ (x - v).natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
      have : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
      nlinarith
    omega

theorem far_dst {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    {c c' : CS n N} (h : 3 ≤ cdc c c') {s t : Site} (hs : s ∈ Vf N) (ht : t ∈ Vf N) :
    2 * N ≤ dst (iota N c s) (iota N c' t) := by
  have : ∃ j, 3 ≤ cd (n j / N) (c j - c' j) := by
    by_contra hcon
    push Not at hcon
    have : cdc c c' ≤ 2 := Finset.sup_le (fun j _ => by have := hcon j; omega)
    omega
  obtain ⟨j, hj⟩ := this
  refine le_trans ?_ (le_dst _ _ j)
  have hnj : n j = N * (n j / N) := (Nat.mul_div_cancel' (hd j)).symm
  have hn4 : 4 * N ≤ n j := by
    have := hge j; have h2 := Nat.div_mul_cancel (hd j); nlinarith
  have : NeZero (n j) := ⟨by omega⟩
  have : NeZero (n j / N) := ⟨by have := hge j; omega⟩
  set M := n j / N with hM
  set a' : ℤ := (c j - c' j).valMinAbs with ha'
  have ha3 : 3 ≤ a'.natAbs := hj
  have ha2 : a'.natAbs ≤ M / 2 := ZMod.natAbs_valMinAbs_le _
  have hcoe : ((a' : ℤ) : ZMod M) = c j - c' j := ZMod.coe_valMinAbs _
  have hv := mem_Vf.mp hs j
  have hv' := mem_Vf.mp ht j
  have h1 : ((((N : ℤ) * (((c j).val : ℤ) - ((c' j).val : ℤ))) : ℤ) : ZMod (n j)) =
      (((N : ℤ) * a' : ℤ) : ZMod (n j)) := by
    apply zmod_mulN hnj
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hcoe]
  have e : iota N c s j - iota N c' t j = (((N : ℤ) * a' + (s j - t j) : ℤ) : ZMod (n j)) := by
    unfold iota
    have h2 : ((((N * (c j).val : ℕ) : ℤ) + s j : ℤ) : ZMod (n j)) -
        ((((N * (c' j).val : ℕ) : ℤ) + t j : ℤ) : ZMod (n j)) =
        ((((N : ℤ) * (((c j).val : ℤ) - ((c' j).val : ℤ))) + (s j - t j) : ℤ) : ZMod (n j)) := by
      push_cast; ring
    rw [h2]
    push_cast at h1 ⊢
    rw [h1]
  show 2 * N ≤ cd (n j) (iota N c s j - iota N c' t j)
  rw [e]
  apply cd_ge_of_int
  · have : (N : ℤ) * a'.natAbs ≤ |(N : ℤ) * a' + (s j - t j)| + N := by
      have h3 : |(N : ℤ) * a'| = N * a'.natAbs := by
        rw [abs_mul, Int.abs_eq_natAbs a']; simp
      have h4 : |(N : ℤ) * a'| ≤ |(N : ℤ) * a' + (s j - t j)| + |s j - t j| := by
        have := abs_sub ((N : ℤ) * a' + (s j - t j)) (s j - t j)
        rwa [add_sub_cancel_right] at this
      have h5 : |s j - t j| ≤ N := by rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hv'.1, hv'.2]
      linarith
    have h6 := Int.abs_eq_natAbs ((N : ℤ) * a' + (s j - t j))
    have h7 : (3 : ℤ) ≤ a'.natAbs := by exact_mod_cast ha3
    nlinarith
  · have h5 : |s j - t j| ≤ N := by rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hv'.1, hv'.2]
    have h3 : |(N : ℤ) * a'| = N * a'.natAbs := by
      rw [abs_mul, Int.abs_eq_natAbs a']; simp
    have h4 : |(N : ℤ) * a' + (s j - t j)| ≤ |(N : ℤ) * a'| + |s j - t j| := abs_add_le _ _
    have h6 := Int.abs_eq_natAbs ((N : ℤ) * a' + (s j - t j))
    have h8 : 2 * a'.natAbs ≤ M := by omega
    have h9 : 6 ≤ M := by omega
    have h10 : N * (2 * a'.natAbs) ≤ N * M := Nat.mul_le_mul_left N h8
    have h11 : (N : ℤ) * (2 * a'.natAbs) ≤ N * M := by exact_mod_cast h10
    have h12 : (6 : ℤ) * N ≤ N * M := by
      have : N * 6 ≤ N * M := Nat.mul_le_mul_left N h9
      exact_mod_cast (by omega : 6 * N ≤ N * M)
    have : ((N : ℤ) * a' + (s j - t j)).natAbs + 2 * N ≤ N * M := by
      have : (((N : ℤ) * a' + (s j - t j)).natAbs : ℤ) + 2 * N ≤ N * M := by
        rw [← h6]; nlinarith
      exact_mod_cast this
    rw [← hnj] at this
    exact this

end
end Cube
end UVLean
