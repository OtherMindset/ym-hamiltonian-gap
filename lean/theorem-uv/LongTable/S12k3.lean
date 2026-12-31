/- Reply 29, T6: the sites of a chart cell.  No `sorry`. -/
import LongTable.S12k2
import LongTable.S12k1
import LongTable.S12c2

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

theorem site_decode (o : Cube.CS n' N) (z : Site n') :
    ∃ p : ZP, (∀ j, 0 ≤ p j ∧ p j < n' j) ∧ z = cellRoot N o + dsp n' p := by
  refine ⟨fun j => (((z j - cellRoot N o j) : ZMod (n' j)).val : ℤ), fun j => ⟨by positivity, ?_⟩, ?_⟩
  · exact Int.ofNat_lt.2 (ZMod.val_lt _)
  · funext j
    simp [dsp]

/-- the fine points of the cell with index `k` -/
def Pbox (k : ZP) : Finset ZP := Fintype.piFinset (fun j : Fin 3 => Finset.Ico ((N : ℤ) * k j) ((N : ℤ) * k j + N))

theorem mem_Pbox (k p : ZP) : p ∈ Pbox N k ↔ ∀ j, (N : ℤ) * k j ≤ p j ∧ p j < N * k j + N := by
  simp [Pbox, Fintype.mem_piFinset]

theorem csS_eq_iff (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (o : Cube.CS n' N) (p k : ZP)
    (hp : ∀ j, 0 ≤ p j ∧ p j < n' j) (hk : ∀ j, 0 ≤ k j ∧ k j < (n' j / N : ℕ)) :
    csS (n := cn n' N) N (cellRoot N o + dsp n' p) = cellAt N o k ↔ p ∈ Pbox N k := by
  have hpos : (0 : ℤ) < N := by exact_mod_cast hN
  have hM : ∀ j, (N : ℤ) * (n' j / N : ℕ) = n' j := fun j => by
    obtain ⟨M, hM⟩ := hd j
    have : n' j / N = M := by rw [hM]; exact Nat.mul_div_cancel_left M hN
    rw [this, hM]; push_cast; ring
  rw [mem_Pbox]
  constructor
  · intro h j
    have e := congrFun h j
    rw [csS_chart N hN hd o p j] at e
    simp only [cellAt, add_right_inj] at e
    have e' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
    have h1 : 0 ≤ p j / N := Int.ediv_nonneg (hp j).1 hpos.le
    have h2 : p j / N < (n' j / N : ℕ) := by
      rw [Int.ediv_lt_iff_lt_mul hpos]; nlinarith [hM j, (hp j).2]
    have h3 := hk j
    obtain ⟨t, ht⟩ := e'
    have : t = 0 := by
      by_contra htz
      have : (1 : ℤ) ≤ |t| := Int.one_le_abs htz
      have hb : |((n' j / N : ℕ) : ℤ) * t| = ((n' j / N : ℕ) : ℤ) * |t| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have : ((n' j / N : ℕ) : ℤ) ≤ |k j - p j / N| := by
        rw [ht, hb]; nlinarith [NeZero.pos (n' j / N)]
      have hlt : |k j - p j / N| < ((n' j / N : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      linarith
    have hkp : k j = p j / N := by rw [this] at ht; omega
    constructor
    · have := Int.ediv_mul_le (p j) hpos.ne'; rw [hkp]; linarith [Int.mul_comm (p j / N) N]
    · have := Int.lt_ediv_add_one_mul_self (p j) hpos; rw [hkp]; linarith [Int.mul_comm (p j / N) N]
  · intro h
    funext j
    have hj := h j
    have : p j / N = k j := by
      have h1 := hj.1; have h2 := hj.2
      have l1 : k j * N ≤ p j := by linarith
      have l2 : p j < (k j + 1) * N := by linarith
      exact le_antisymm (by
        have := (Int.ediv_lt_iff_lt_mul hpos).2 l2; omega) ((Int.le_ediv_iff_mul_le hpos).2 l1)
    rw [csS_chart N hN hd o p j]
    simp only [cellAt, this]


theorem dsp_inj (p q : ZP) (hp : ∀ j, 0 ≤ p j ∧ p j < n' j) (hq : ∀ j, 0 ≤ q j ∧ q j < n' j)
    (h : cellRoot N (n' := n') (fun _ => 0) + dsp n' p = cellRoot N (n' := n') (fun _ => 0) + dsp n' q) : p = q := by
  funext j
  have e := congrFun h j
  simp only [Pi.add_apply, add_right_inj, dsp] at e
  have e' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have := Int.eq_zero_of_abs_lt_dvd e' (abs_lt.2 ⟨by have := hp j; have := hq j; omega, by have := hp j; have := hq j; omega⟩)
  omega

theorem cell_sum (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (o : Cube.CS n' N) (k : ZP)
    (hk : ∀ j, 0 ≤ k j ∧ k j < (n' j / N : ℕ)) (F : Site n' → ℝ) :
    ∑ z ∈ Finset.univ.filter (fun z : Site n' => csS (n := cn n' N) N z = cellAt N o k), F z =
      ∑ p ∈ Pbox N k, F (cellRoot N o + dsp n' p) := by
  have hM : ∀ j, (N : ℤ) * (n' j / N : ℕ) = n' j := fun j => by
    obtain ⟨M, hM⟩ := hd j
    have : n' j / N = M := by rw [hM]; exact Nat.mul_div_cancel_left M hN
    rw [this, hM]; push_cast; ring
  have hpb : ∀ p ∈ Pbox N k, ∀ j, 0 ≤ p j ∧ p j < n' j := by
    intro p hp j
    have := (mem_Pbox N k p).1 hp j
    have h1 := hk j; have h2 := hM j
    have hpos : (0 : ℤ) < N := by exact_mod_cast hN
    constructor <;> nlinarith
  have hset : Finset.univ.filter (fun z : Site n' => csS (n := cn n' N) N z = cellAt N o k) =
      (Pbox N k).image (fun p => cellRoot N o + dsp n' p) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := site_decode N o z
      exact ⟨p, (csS_eq_iff N hN hd o p k hp hk).1 h, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact (csS_eq_iff N hN hd o p k (hpb p hp) hk).2 hp
  rw [hset, Finset.sum_image]
  intro p hp q hq h
  have h' : cellRoot N (n' := n') (fun _ => 0) + dsp n' p = cellRoot N (n' := n') (fun _ => 0) + dsp n' q := by
    have := congrArg (fun z => z - cellRoot N o + cellRoot N (n' := n') (fun _ => 0)) h
    simpa using this
  exact dsp_inj N p q (hpb p hp) (hpb q hq) h'

end Blk
end Lat3
end UVLean
