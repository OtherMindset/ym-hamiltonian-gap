/- Reply 22, A6 (second half), part 4: the coarse site of a site of the closed cell. No `sorry`. -/
import LongTable.S10f3

namespace UVLean
namespace Lat3
namespace Blk
open Cube7

variable {n n' : Tor}

theorem csS_cell [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i)
    (hn : ∀ i, 0 < n i) (q : Site n) (z : ZP) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ N) (i : Fin 3) :
    csS (n := n) N (embSite N n' q + dsp n' z) i = q i + (if z i = N then 1 else 0) := by
  have hi := h i
  haveI : NeZero (n' i) := ⟨by rw [hi]; exact (Nat.mul_pos hN (hn i)).ne'⟩
  obtain ⟨zi, hzi⟩ : ∃ k : ℕ, z i = k := ⟨(z i).toNat, (Int.toNat_of_nonneg (hz i).1).symm⟩
  have hk : zi ≤ N := by have := (hz i).2; omega
  have hq := ZMod.val_lt (q i)
  have hw : (embSite N n' q + dsp n' z) i = ((N * (q i).val + zi : ℕ) : ZMod (n' i)) := by
    simp [embSite, dsp, hzi]
  unfold csS cs
  rw [hw]
  have hle : N * (q i).val + zi ≤ n' i := by
    rw [hi]
    have : N * ((q i).val + 1) ≤ N * n i := Nat.mul_le_mul_left _ hq
    rw [Nat.mul_add] at this; omega
  by_cases hlt : N * (q i).val + zi < n' i
  · rw [ZMod.val_natCast_of_lt hlt]
    by_cases hzN : zi = N
    · have e : (N * (q i).val + zi) / N = (q i).val + 1 := by
        rw [hzN, show N * (q i).val + N = N * ((q i).val + 1) by ring]; exact Nat.mul_div_cancel_left _ hN
      rw [e]; simp [hzi, hzN]
    · have hr : zi < N := by omega
      rw [(dm N hN _ _ hr).1]
      simp [hzi, hzN]
  · have heq : N * (q i).val + zi = n' i := by omega
    rw [heq]
    have h0 : ((n' i : ℕ) : ZMod (n' i)) = 0 := ZMod.natCast_self _
    rw [h0]
    have hzN : zi = N := by
      rw [hi] at heq
      have : N * ((q i).val + 1) ≤ N * n i := Nat.mul_le_mul_left _ hq
      rw [Nat.mul_add] at this; omega
    have hv : (q i).val + 1 = n i := by
      rw [hi] at heq
      have : N * ((q i).val + 1) = N * n i := by rw [Nat.mul_add]; omega
      exact Nat.eq_of_mul_eq_mul_left hN this
    simp only [ZMod.val_zero, Nat.zero_div, Nat.cast_zero, hzi, hzN]
    simp only [ite_true]
    have : ((q i).val + 1 : ZMod (n i)) = 0 := by
      have : (((q i).val + 1 : ℕ) : ZMod (n i)) = ((n i : ℕ) : ZMod (n i)) := by rw [hv]
      rw [ZMod.natCast_self] at this
      exact_mod_cast this
    rw [ZMod.natCast_zmod_val] at this
    exact this.symm

theorem rm_cell [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i)
    (hn : ∀ i, 0 < n i) (q : Site n) (z : ZP) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ N) (i : Fin 3) (hi : z i < N) :
    (rm N (embSite N n' q + dsp n' z) i : ℤ) = z i := by
  have hi' := h i
  haveI : NeZero (n' i) := ⟨by rw [hi']; exact (Nat.mul_pos hN (hn i)).ne'⟩
  obtain ⟨zi, hzi⟩ : ∃ k : ℕ, z i = k := ⟨(z i).toNat, (Int.toNat_of_nonneg (hz i).1).symm⟩
  have hk : zi < N := by omega
  have hq := ZMod.val_lt (q i)
  have hw : (embSite N n' q + dsp n' z) i = ((N * (q i).val + zi : ℕ) : ZMod (n' i)) := by
    simp [embSite, dsp, hzi]
  have hlt : N * (q i).val + zi < n' i := by
    rw [hi']
    have : N * ((q i).val + 1) ≤ N * n i := Nat.mul_le_mul_left _ hq
    rw [Nat.mul_add] at this; omega
  unfold rm
  rw [hw, ZMod.val_natCast_of_lt hlt, (dm N hN _ _ hk).2, hzi]

end Blk
end Lat3
end UVLean
