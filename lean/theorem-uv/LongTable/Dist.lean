/- Reply 18, Lemma 6.5a (geometry 1): the sup-distance on the torus.  No `sorry`. -/
import LongTable.Torus2

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section
attribute [local instance] Classical.propDecidable

/-- cyclic distance in `ZMod M` -/
def cd (M : ℕ) (a : ZMod M) : ℕ := a.valMinAbs.natAbs

/-- sup-distance of two sites of the torus -/
def dst {n : Lat3.Tor} (z z' : Lat3.Site n) : ℕ := Finset.univ.sup (fun i => cd (n i) (z i - z' i))

theorem cd_neg (M : ℕ) (a : ZMod M) : cd M (-a) = cd M a := ZMod.natAbs_valMinAbs_neg a

theorem cd_of_int (M : ℕ) [NeZero M] (t : ℤ) (h : t.natAbs ≤ M / 2) : cd M (t : ZMod M) = t.natAbs := by
  unfold cd
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg t
  · simp only [Int.natAbs_natCast] at h ⊢
    rw [Int.cast_natCast, ZMod.valMinAbs_natCast_of_le_half h]; simp
  · simp only [Int.natAbs_neg, Int.natAbs_natCast] at h ⊢
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natCast_of_le_half h]; simp

theorem dst_symm {n : Lat3.Tor} (z z' : Lat3.Site n) : dst z z' = dst z' z := by
  unfold dst
  congr 1; funext i
  rw [← cd_neg, neg_sub]

theorem dst_le {n : Lat3.Tor} {z z' : Lat3.Site n} {B : ℕ} (h : ∀ i, cd (n i) (z i - z' i) ≤ B) :
    dst z z' ≤ B := Finset.sup_le (fun i _ => h i)

theorem le_dst {n : Lat3.Tor} (z z' : Lat3.Site n) (i : Fin 3) : cd (n i) (z i - z' i) ≤ dst z z' :=
  Finset.le_sup (f := fun i => cd (n i) (z i - z' i)) (Finset.mem_univ i)

/-- adjacent sites -/
theorem dst_shift {n : Lat3.Tor} (hn : ∀ i, 4 ≤ n i) (μ : Fin 3) (z : Lat3.Site n) :
    dst (Lat3.shift μ z) z ≤ 1 := by
  apply dst_le
  intro i
  haveI : NeZero (n i) := ⟨by have := hn i; omega⟩
  have : Lat3.shift μ z i - z i = ((if i = μ then 1 else 0 : ℤ) : ZMod (n i)) := by
    by_cases h : i = μ
    · subst h; simp [Lat3.shift, Lat3.ee]
    · simp [Lat3.shift, Lat3.ee, Pi.single_apply, h]
  rw [this, cd_of_int (n i) _ (by split_ifs <;> simp <;> have := hn i <;> omega)]
  split_ifs <;> simp

/-- two points of cells that touch -/
theorem dst_cells {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    {c c' : Lat3.CSite N n} (ht : ∀ j, c' j = c j ∨ c' j = c j + 1 ∨ c' j = c j - 1)
    {s s' : Site} (hs : s ∈ Vf N) (hs' : s' ∈ Vf N) :
    dst (iota N c' s') (iota N c s) ≤ 2 * N := by
  apply dst_le
  intro j
  have hnj : 4 * N ≤ n j := by
    have := hge j; have h2 := Nat.div_mul_cancel (hd j); nlinarith
  haveI : NeZero (n j) := ⟨by omega⟩
  haveI : NeZero (n j / N) := ⟨by have := hge j; omega⟩
  have hn : n j = N * (n j / N) := (Nat.mul_div_cancel' (hd j)).symm
  have hv := mem_Vf.mp hs j
  have hv' := mem_Vf.mp hs' j
  obtain ⟨k, hk, hkc⟩ : ∃ k : ℤ, |k| ≤ 1 ∧ ((c' j).val : ZMod (n j / N)) = (((c j).val : ℤ) + k : ℤ) := by
    rcases ht j with h | h | h
    · exact ⟨0, by simp, by rw [ZMod.natCast_zmod_val, h]; simp⟩
    · exact ⟨1, by simp, by rw [ZMod.natCast_zmod_val, h]; push_cast; rw [ZMod.natCast_zmod_val]⟩
    · exact ⟨-1, by simp, by rw [ZMod.natCast_zmod_val, h]; push_cast; rw [ZMod.natCast_zmod_val]; ring⟩
  have h1 : ((((N : ℤ) * ((c' j).val : ℤ)) : ℤ) : ZMod (n j)) = (((N : ℤ) * (((c j).val : ℤ) + k) : ℤ) : ZMod (n j)) :=
    zmod_mulN hn _ _ (by push_cast at hkc ⊢; exact_mod_cast hkc)
  have e : iota N c' s' j - iota N c s j = ((N * k + (s' j - s j) : ℤ) : ZMod (n j)) := by
    unfold iota
    have : ((((N * (c' j).val : ℕ) : ℤ) + s' j : ℤ) : ZMod (n j)) =
        (((N : ℤ) * ((c' j).val : ℤ) + s' j : ℤ) : ZMod (n j)) := by push_cast; rfl
    rw [this]
    push_cast at h1 ⊢
    rw [h1]
    ring
  show cd (n j) (iota N c' s' j - iota N c s j) ≤ 2 * N
  rw [e]
  have hb : (N * k + (s' j - s j)).natAbs ≤ 2 * N := by
    have hk' := abs_le.mp hk
    have : |(N : ℤ) * k + (s' j - s j)| ≤ 2 * N := by
      rw [abs_le]; constructor <;> nlinarith
    have := Int.abs_eq_natAbs (N * k + (s' j - s j))
    omega
  rw [cd_of_int (n j) _ (by omega)]
  exact hb

/-- number of sites within distance `R` -/
theorem ball_card {n : Lat3.Tor} [∀ i, NeZero (n i)] (z : Lat3.Site n) (R : ℕ) :
    (Finset.univ.filter (fun z' : Lat3.Site n => dst z z' ≤ R)).card ≤ (2 * R + 1) ^ 3 := by
  let φ : Lat3.Site n → (Fin 3 → ℤ) := fun z' i => (z' i - z i).valMinAbs
  have hinj : Set.InjOn φ ↑(Finset.univ.filter (fun z' : Lat3.Site n => dst z z' ≤ R)) := by
    intro a _ b _ h
    funext i
    have := congrFun h i
    have e1 := ZMod.coe_valMinAbs (a i - z i)
    have e2 := ZMod.coe_valMinAbs (b i - z i)
    simp only [φ] at this
    rw [this] at e1
    have h5 : a i - z i = b i - z i := e1.symm.trans e2
    exact sub_left_inj.mp h5
  have hmap : ∀ a ∈ (Finset.univ.filter (fun z' : Lat3.Site n => dst z z' ≤ R)),
      φ a ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(R : ℤ)) R) := by
    intro a ha
    have ha := (Finset.mem_filter.mp ha).2
    rw [Fintype.mem_piFinset]
    intro i
    have h1 := le_dst z a i
    have h2 : cd (n i) (z i - a i) ≤ R := h1.trans ha
    have h3 : cd (n i) (a i - z i) ≤ R := by rw [← cd_neg, neg_sub]; exact h2
    unfold cd at h3
    rw [Finset.mem_Icc]
    simp only [φ]
    omega
  have := Finset.card_le_card_of_injOn φ hmap hinj
  calc _ ≤ _ := this
    _ = (2 * R + 1) ^ 3 := by
      rw [Fintype.card_piFinset]
      simp [Int.card_Icc]
      ring_nf
      omega

end
end Cube
end UVLean
