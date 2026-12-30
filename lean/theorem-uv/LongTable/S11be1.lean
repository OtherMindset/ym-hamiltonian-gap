/- Reply 29, B3 geometry 1: moving a fine site by at most `N` moves its coarse site by at most one cell. No `sorry`. -/
import LongTable.S10g1
import LongTable.Cut1
import LongTable.S11a4

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

theorem cs1 (N m : ℕ) (hN : 0 < N) (hm : 2 ≤ m) (x : ZMod (N * m)) (e : ℤ)
    (he1 : -(N : ℤ) ≤ e) (he2 : e ≤ N) :
    cd m ((((x + (e : ZMod (N * m))).val / N : ℕ) : ZMod m) - ((x.val / N : ℕ) : ZMod m)) ≤ 1 := by
  haveI : NeZero (N * m) := ⟨by positivity⟩
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  set q' := x.val / N with hq'
  set k := x.val % N with hk
  have hx : (x.val : ℤ) = N * q' + k := by exact_mod_cast (Nat.div_add_mod x.val N).symm
  have hkN : (k : ℤ) < N := by exact_mod_cast Nat.mod_lt _ hN
  have hk0 : (0 : ℤ) ≤ k := by positivity
  set T : ℤ := (x.val : ℤ) + e with hT
  have hval : (((x + (e : ZMod (N * m))).val : ℕ) : ℤ) = T % ((N * m : ℕ) : ℤ) := by
    have : x + (e : ZMod (N * m)) = ((T : ℤ) : ZMod (N * m)) := by
      rw [hT]; push_cast; simp
    rw [this, ZMod.val_intCast]
  set j : ℤ := T / ((N * m : ℕ) : ℤ) with hj
  have hTj : T = T % ((N * m : ℕ) : ℤ) + (N : ℤ) * (m * j) := by
    have := Int.emod_add_mul_ediv T ((N * m : ℕ) : ℤ)
    push_cast at this ⊢
    rw [hj]; push_cast; linarith [this, mul_assoc (N : ℤ) (m : ℤ) (T / ((N : ℤ) * m))]
  have h1 : T / N = (T % ((N * m : ℕ) : ℤ)) / N + m * j := by
    have e1 : T / N = (T % ((N * m : ℕ) : ℤ) + (N : ℤ) * (m * j)) / N := by rw [← hTj]
    rw [e1, Int.add_mul_ediv_left _ _ hNz]
  have h2 : T / N = q' + (k + e) / N := by
    have e1 : T = (k + e) + N * q' := by rw [hT, hx]; ring
    rw [e1, Int.add_mul_ediv_left _ _ hNz]; ring
  set δ : ℤ := (k + e) / N with hδ
  have hδ1 : -1 ≤ δ := by
    rw [hδ, Int.le_ediv_iff_mul_le (by exact_mod_cast hN)]; linarith
  have hδ2 : δ ≤ 1 := by
    have : (k + e) / N < 2 := by
      rw [Int.ediv_lt_iff_lt_mul (by exact_mod_cast hN)]; linarith
    omega
  have hnat : ((((x + (e : ZMod (N * m))).val / N : ℕ) : ℤ)) = q' + δ - m * j := by
    have : ((((x + (e : ZMod (N * m))).val / N : ℕ) : ℤ)) = (((x + (e : ZMod (N * m))).val : ℕ) : ℤ) / (N : ℤ) :=
      Int.natCast_div _ _
    rw [this, hval]; linarith [h1, h2]
  have hcast : ((((x + (e : ZMod (N * m))).val / N : ℕ) : ZMod m)) = ((q' + δ - m * j : ℤ) : ZMod m) := by
    rw [← hnat]; exact (Int.cast_natCast _).symm
  rw [hcast]
  have : ((q' + δ - m * j : ℤ) : ZMod m) - ((q' : ℕ) : ZMod m) = ((δ : ℤ) : ZMod m) := by
    push_cast; simp
  rw [this]
  haveI : NeZero m := ⟨by omega⟩
  rw [cd_of_int m δ (by omega)]
  omega


theorem cs1' (N m L : ℕ) (hL : L = N * m) (hN : 0 < N) (hm : 2 ≤ m) (x : ZMod L) (e : ℤ)
    (he1 : -(N : ℤ) ≤ e) (he2 : e ≤ N) :
    cd m ((((x + (e : ZMod L)).val / N : ℕ) : ZMod m) - ((x.val / N : ℕ) : ZMod m)) ≤ 1 := by
  subst hL; exact cs1 N m hN hm x e he1 he2

theorem cdc_csS_dsp {n' : Tor} (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h2 : ∀ i, 2 ≤ n' i / N)
    (z : Site n') (e : Fin 3 → ℤ) (he : ∀ i, |e i| ≤ N) :
    Cube.cdc (csS (n := cn n' N) N (z + dsp n' e)) (csS (n := cn n' N) N z) ≤ 1 := by
  unfold Cube.cdc
  refine Finset.sup_le fun i _ => ?_
  have hL : n' i = N * (n' i / N) := by
    obtain ⟨k, hk⟩ := hd i
    rw [hk]; simp [Nat.mul_div_cancel_left _ hN]
  have hb := abs_le.1 (he i)
  have := cs1' N (n' i / N) (n' i) hL hN (h2 i) (z i) (e i) hb.1 hb.2
  have e1 : (csS (n := cn n' N) N (z + dsp n' e)) i = ((((z i + (e i : ZMod (n' i))).val / N : ℕ)) : ZMod (n' i / N)) := rfl
  have e2 : (csS (n := cn n' N) N z) i = ((((z i).val / N : ℕ)) : ZMod (n' i / N)) := rfl
  show cd (n' i / N) ((csS (n := cn n' N) N (z + dsp n' e)) i - (csS (n := cn n' N) N z) i) ≤ 1
  rw [e1, e2]
  exact this

end Blk
end Lat3
end UVLean
