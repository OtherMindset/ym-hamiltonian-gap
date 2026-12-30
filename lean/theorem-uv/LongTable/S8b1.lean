/- Reply 21, job B (part 1): digits of fine sites. No `sorry`. -/
import LongTable.Lattice3

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}

/-- remainder digit of a fine site -/
def rm (N : ℕ) (z : Site n') (i : Fin 3) : ℕ := (z i).val % N

/-- coarse site of a fine site -/
def cs (N : ℕ) (z : Site n') (i : Fin 3) : ℕ := (z i).val / N

theorem shift_other (μ i : Fin 3) (hi : i ≠ μ) (z : Site n') : (shift μ z) i = z i := by
  simp [shift, ee, Pi.single_apply, hi]

theorem shift_self_val (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (μ : Fin 3) (z : Site n') :
    ((shift μ z) μ).val = ((z μ).val + 1) % (N * n μ) := by
  haveI : NeZero (n' μ) := ⟨by rw [h]; exact (Nat.mul_pos hN (hn μ)).ne'⟩
  have e : (shift μ z) μ = z μ + 1 := by simp [shift, ee]
  rw [e, ZMod.val_add, ZMod.val_one_eq_one_mod, ← h μ]
  simp [Nat.add_mod]

theorem dm (N : ℕ) (hN : 0 < N) (q r : ℕ) (hr : r < N) : (N * q + r) / N = q ∧ (N * q + r) % N = r := by
  constructor
  · rw [Nat.mul_add_div hN, Nat.div_eq_of_lt hr]; simp
  · rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr

/-- the three cases of a step in direction `μ`: value of the shifted coordinate -/
theorem shift_cases (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (μ : Fin 3) (z : Site n') :
    ((z μ).val / N < n μ) ∧ (z μ).val = N * ((z μ).val / N) + (z μ).val % N ∧ (z μ).val % N < N ∧
    (((z μ).val % N + 1 < N → ((shift μ z) μ).val = N * ((z μ).val / N) + ((z μ).val % N + 1)) ∧
     ((z μ).val % N + 1 = N → (z μ).val / N + 1 < n μ →
        ((shift μ z) μ).val = N * ((z μ).val / N + 1) + 0) ∧
     ((z μ).val % N + 1 = N → (z μ).val / N + 1 = n μ → ((shift μ z) μ).val = 0)) := by
  haveI : NeZero (n' μ) := ⟨by rw [h]; exact (Nat.mul_pos hN (hn μ)).ne'⟩
  have hv : (z μ).val < N * n μ := by rw [← h μ]; exact ZMod.val_lt _
  have hd : N * ((z μ).val / N) + (z μ).val % N = (z μ).val := Nat.div_add_mod _ N
  have hm : (z μ).val % N < N := Nat.mod_lt _ hN
  have hsv := shift_self_val N hN h hn μ z
  generalize (shift μ z) μ = y at hsv
  generalize (z μ).val / N = q at *
  generalize (z μ).val % N = r at *
  generalize (z μ).val = v at *
  have hq : q < n μ := by
    by_contra hcon
    have : n μ ≤ q := not_lt.1 hcon
    have : N * n μ ≤ N * q := Nat.mul_le_mul_left N this
    omega
  refine ⟨hq, hd.symm, hm, ?_, ?_, ?_⟩
  · intro hc
    have : (v + 1) % (N * n μ) = v + 1 := by
      apply Nat.mod_eq_of_lt
      have : N * (q + 1) ≤ N * n μ := Nat.mul_le_mul_left N hq
      rw [Nat.mul_add] at this
      omega
    rw [hsv, this]; omega
  · intro hc hl
    have : (v + 1) % (N * n μ) = v + 1 := by
      apply Nat.mod_eq_of_lt
      have : N * (q + 1) ≤ N * n μ := Nat.mul_le_mul_left N hl.le
      rw [Nat.mul_add] at this
      have : N * (q + 1) < N * n μ := Nat.mul_lt_mul_of_pos_left hl hN
      rw [Nat.mul_add] at this
      omega
    rw [hsv, this]; rw [Nat.mul_add]; omega
  · intro hc hl
    have : v + 1 = N * n μ := by
      rw [← hl, Nat.mul_add]; omega
    rw [hsv, this, Nat.mod_self]

/-- the digits of a shifted site -/
theorem shift_rm (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (μ : Fin 3) (z : Site n') (i : Fin 3) :
    rm N (shift μ z) i = if i = μ then (if rm N z μ + 1 < N then rm N z μ + 1 else 0) else rm N z i := by
  by_cases hi : i = μ
  · subst hi
    obtain ⟨hq, hd, hm, hA, hB, hC⟩ := shift_cases N hN h hn i z
    simp only [rm, ite_true]
    by_cases hc : (z i).val % N + 1 < N
    · simp only [hc, ite_true]; rw [hA hc]; exact (dm N hN _ _ hc).2
    · simp only [hc, ite_false]
      have hc' : (z i).val % N + 1 = N := by omega
      by_cases hl : (z i).val / N + 1 < n i
      · rw [hB hc' hl]; exact (dm N hN _ _ hN).2
      · have hl' : (z i).val / N + 1 = n i := by omega
        rw [hC hc' hl']; simp
  · simp only [if_neg hi, rm, shift_other μ i hi]

theorem shift_cs (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (μ : Fin 3) (z : Site n') (i : Fin 3) :
    ((cs N (shift μ z) i : ℕ) : ZMod (n i)) =
      if i = μ ∧ ¬ (rm N z μ + 1 < N) then ((cs N z i : ℕ) : ZMod (n i)) + 1
      else ((cs N z i : ℕ) : ZMod (n i)) := by
  by_cases hi : i = μ
  · subst hi
    obtain ⟨hq, hd, hm, hA, hB, hC⟩ := shift_cases N hN h hn i z
    simp only [true_and, cs]
    simp only [rm]
    by_cases hc : (z i).val % N + 1 < N
    · simp only [hc, not_true_eq_false, ite_false]
      rw [hA hc]
      have := (dm N hN ((z i).val / N) _ hc).1
      rw [this]
    · simp only [hc, not_false_eq_true, ite_true]
      have hc' : (z i).val % N + 1 = N := by omega
      by_cases hl : (z i).val / N + 1 < n i
      · rw [hB hc' hl]
        have := (dm N hN ((z i).val / N + 1) 0 hN).1
        rw [this]; push_cast; rfl
      · have hl' : (z i).val / N + 1 = n i := by omega
        rw [hC hc' hl']
        simp only [Nat.zero_div, Nat.cast_zero]
        rw [← Nat.cast_one, ← Nat.cast_add, hl']
        simp
  · simp only [hi, false_and, if_false, cs, shift_other μ i hi]

end Blk
end Lat3
end UVLean
