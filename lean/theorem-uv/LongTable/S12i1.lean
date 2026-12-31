/- Reply 29, T1 (digit dictionary, part 1): cells `o + k`, roots, `rm` and `csS` of chart points. No `sorry`. -/
import LongTable.S11n1
import LongTable.S11a4
import LongTable.S8m4

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

/-- the cell `o + k` -/
def cellAt (o : Cube.CS n' N) (k : ZP) : Cube.CS n' N := fun j => o j + ((k j : ℤ) : ZMod (n' j / N))

theorem cellRoot_cellAt (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (o : Cube.CS n' N) (k : ZP) :
    cellRoot N (cellAt N o k) = cellRoot N o + dsp n' (fun j => (N : ℤ) * k j) := by
  funext j
  simp only [cellRoot, cellAt, Pi.add_apply, dsp]
  obtain ⟨M, hM⟩ := hd j
  have hM' : n' j / N = M := by rw [hM]; exact Nat.mul_div_cancel_left M hN
  have hMpos : 0 < M := by
    have := (inferInstance : NeZero (n' j / N)).out; rw [hM'] at this; omega
  set t : ℤ := ((o j).val : ℤ) + k j with ht
  have h1 : (o j + ((k j : ℤ) : ZMod (n' j / N))) = (t : ZMod (n' j / N)) := by
    rw [ht]; push_cast; simp
  rw [h1]
  have hv : (((t : ZMod (n' j / N)).val : ℕ) : ℤ) = t % (M : ℤ) := by
    rw [ZMod.val_intCast, hM']
  rw [show (((N * (t : ZMod (n' j / N)).val : ℕ) : ZMod (n' j))) = (((N * (t % (M : ℤ)) : ℤ)) : ZMod (n' j)) by
    rw [← hv]; push_cast; rfl]
  rw [show (((N * (o j).val : ℕ) : ZMod (n' j)) + ((((N : ℤ) * k j : ℤ)) : ZMod (n' j))) =
      (((N * t : ℤ)) : ZMod (n' j)) by rw [ht]; push_cast; ring]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨(t / M), ?_⟩
  have : t - t % (M : ℤ) = M * (t / M) := by rw [Int.emod_def]; ring
  rw [hM]; push_cast
  calc (N : ℤ) * t - N * (t % M) = N * (t - t % M) := by ring
    _ = _ := by rw [this]; ring

theorem chart_val (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (o : Cube.CS n' N) (p : ZP) (j : Fin 3) :
    ∃ s : ℤ, (((cellRoot N o + dsp n' p) j).val : ℤ) = (N : ℤ) * ((o j).val + p j / N + (n' j / N : ℕ) * s) + p j % N := by
  obtain ⟨M, hM⟩ := hd j
  have hM' : n' j / N = M := by rw [hM]; exact Nat.mul_div_cancel_left M hN
  have e : ((cellRoot N o + dsp n' p) j) = (((N : ℤ) * (o j).val + p j : ℤ) : ZMod (n' j)) := by
    simp only [cellRoot, Pi.add_apply, dsp]; push_cast; rfl
  rw [e, ZMod.val_intCast]
  refine ⟨-(((N : ℤ) * (o j).val + p j) / (n' j : ℤ)), ?_⟩
  have h1 := Int.emod_def (((N : ℤ) * (o j).val + p j)) (n' j : ℤ)
  have h2 := Int.emod_add_mul_ediv (p j) (N : ℤ)
  have hn : (n' j : ℤ) = N * M := by rw [hM]; push_cast; ring
  have hc : ((n' j / N : ℕ) : ℤ) = M := by rw [hM']
  rw [h1, hc, hn]
  linear_combination (-1 : ℤ) * h2

theorem rm_chart (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (o : Cube.CS n' N) (p : ZP) (j : Fin 3) :
    ((rm N (cellRoot N o + dsp n' p) j : ℕ) : ℤ) = p j % N := by
  obtain ⟨s, hs⟩ := chart_val N hN hd o p j
  unfold rm
  have hpos : (0 : ℤ) < N := by exact_mod_cast hN
  have : (((cellRoot N o + dsp n' p) j).val : ℤ) = (p j % N) + N * ((o j).val + p j / N + (n' j / N : ℕ) * s) := by
    rw [hs]; ring
  have hlt := Int.emod_lt_of_pos (p j) hpos
  have hge := Int.emod_nonneg (p j) hpos.ne'
  rw [Int.natCast_mod, this, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt hge hlt

theorem csS_chart (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (o : Cube.CS n' N) (p : ZP) (j : Fin 3) :
    csS (n := cn n' N) N (cellRoot N o + dsp n' p) j = o j + ((p j / N : ℤ) : ZMod (n' j / N)) := by
  obtain ⟨s, hs⟩ := chart_val N hN hd o p j
  unfold csS cs
  have hpos : (0 : ℤ) < N := by exact_mod_cast hN
  have hlt := Int.emod_lt_of_pos (p j) hpos
  have hge := Int.emod_nonneg (p j) hpos.ne'
  have hq : ((((cellRoot N o + dsp n' p) j).val / N : ℕ) : ℤ) = (o j).val + p j / N + (n' j / N : ℕ) * s := by
    rw [Int.natCast_div, hs]
    rw [show (N : ℤ) * ((o j).val + p j / N + (n' j / N : ℕ) * s) + p j % N = p j % N + ((o j).val + p j / N + (n' j / N : ℕ) * s) * N by ring,
      Int.add_mul_ediv_right _ _ hpos.ne', Int.ediv_eq_zero_of_lt hge hlt]
    ring
  have hz : (((n' j / N : ℕ) : ℤ) : ZMod (n' j / N)) = 0 := by rw [Int.cast_natCast]; exact ZMod.natCast_self _
  have e1 : (((((cellRoot N o + dsp n' p) j).val / N : ℕ) : ZMod (n' j / N))) =
      ((((((cellRoot N o + dsp n' p) j).val / N : ℕ) : ℤ)) : ZMod (n' j / N)) := (Int.cast_natCast _).symm
  show (((((cellRoot N o + dsp n' p) j).val / N : ℕ) : ZMod (n' j / N))) = _
  rw [e1, hq, Int.cast_add, Int.cast_add, Int.cast_mul, hz, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp

end Blk
end Lat3
end UVLean
