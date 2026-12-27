/- Reply 18, Lemma 6.6 (i), part 1: the interpolation `Ã` and its value on cell points.  No `sorry`. -/
import LongTable.Coarse3

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- weight of the end `e` of an edge at the fractional position `x/N` -/
def wt (N : ℕ) (x : ℤ) (e : Bool) : ℝ := if e then (x : ℝ) / N else 1 - (x : ℝ) / N

/-- the coarse edge parallel to `μ` of the cell `c`, shifted by `e1` in `j1` and `e2` in `j2` -/
def Eg {n : Lat3.Tor} {N : ℕ} (c : CS n N) (μ j1 j2 : Fin 3) (e1 e2 : Bool) : CS n N × Fin 3 :=
  (fun j => c j + (if j = j1 ∧ e1 = true then 1 else 0) + (if j = j2 ∧ e2 = true then 1 else 0), μ)

/-- bilinear interpolation in the transverse directions `j1`, `j2`, times `N⁻¹` -/
def Fg {n : Lat3.Tor} (N : ℕ) (c : CS n N) (a : CS n N × Fin 3 → ℝ) (μ j1 j2 : Fin 3) (s : Site) : ℝ :=
  (N : ℝ)⁻¹ * ∑ e1 : Bool, ∑ e2 : Bool, wt N (s j1) e1 * wt N (s j2) e2 * a (Eg c μ j1 j2 e1 e2)

theorem Fg_symm {n : Lat3.Tor} (N : ℕ) (c : CS n N) (a : CS n N × Fin 3 → ℝ) (μ j1 j2 : Fin 3) (s : Site) :
    Fg N c a μ j1 j2 s = Fg N c a μ j2 j1 s := by
  unfold Fg
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e2 _ => Finset.sum_congr rfl (fun e1 _ => ?_))
  have : Eg c μ j1 j2 e1 e2 = Eg c μ j2 j1 e2 e1 := by
    unfold Eg; congr 1; funext j; ring
  rw [this]; ring

theorem f3_pairs : ∀ μ j1 j2 : Fin 3, j1 ≠ μ → j2 ≠ μ → j1 ≠ j2 →
    (j1 = μ + 1 ∧ j2 = μ + 2) ∨ (j1 = μ + 2 ∧ j2 = μ + 1) := by decide

/-- the standard direction order -/
def Fi {n : Lat3.Tor} (N : ℕ) (c : CS n N) (a : CS n N × Fin 3 → ℝ) (μ : Fin 3) (s : Site) : ℝ :=
  Fg N c a μ (μ + 1) (μ + 2) s

theorem Fg_eq_Fi {n : Lat3.Tor} (N : ℕ) (c : CS n N) (a : CS n N × Fin 3 → ℝ) {μ j1 j2 : Fin 3}
    (h1 : j1 ≠ μ) (h2 : j2 ≠ μ) (h12 : j1 ≠ j2) (s : Site) : Fg N c a μ j1 j2 s = Fi N c a μ s := by
  rcases f3_pairs μ j1 j2 h1 h2 h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (Fg_symm N c a μ _ _ s).trans rfl

/-- the canonical cell of a torus site -/
def canon {n : Lat3.Tor} (N : ℕ) (z : Lat3.Site n) : CS n N := fun j => (((z j).val / N : ℕ) : ZMod (n j / N))

/-- the local coordinates in the canonical cell -/
def loc {n : Lat3.Tor} (N : ℕ) (z : Lat3.Site n) : Site := fun j => (((z j).val % N : ℕ) : ℤ)

/-- the interpolated field on the torus -/
def Atil {n : Lat3.Tor} (N : ℕ) (a : CS n N × Fin 3 → ℝ) : Lat3.Link n → ℝ :=
  fun l => Fi N (canon N l.1) a l.2 (loc N l.1)

theorem val_coord {n N : ℕ} (hN : 1 ≤ N) (hd : N ∣ n) (hM0 : 1 ≤ n / N) (m t : ℕ) (ht : t < N) :
    ((((N * m : ℕ) : ℤ) + (t : ℤ) : ℤ) : ZMod n).val = N * (m % (n / N)) + t := by
  obtain ⟨M, rfl⟩ := hd
  have hdiv : N * M / N = M := Nat.mul_div_cancel_left M (by omega)
  rw [hdiv]
  rw [hdiv] at hM0
  have h1 : ((((N * m : ℕ) : ℤ) + (t : ℤ) : ℤ) : ZMod (N * M)) = ((N * m + t : ℕ) : ZMod (N * M)) := by
    push_cast; ring
  rw [h1, ZMod.val_natCast]
  have h2 : N * m + t = (N * (m % M) + t) + (N * M) * (m / M) := by
    have := Nat.mod_add_div m M
    calc N * m + t = N * (m % M + M * (m / M)) + t := by rw [this]
      _ = _ := by ring
  rw [h2, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have : m % M < M := Nat.mod_lt _ (by omega)
  nlinarith

theorem coord_canon {n N : ℕ} (hN : 1 ≤ N) (hd : N ∣ n) (hM0 : 1 ≤ n / N) (m t : ℕ) (ht : t < N) :
    ((((N * m : ℕ) : ℤ) + (t : ℤ) : ℤ) : ZMod n).val / N = m % (n / N) ∧
    ((((N * m : ℕ) : ℤ) + (t : ℤ) : ℤ) : ZMod n).val % N = t := by
  rw [val_coord hN hd hM0 m t ht]
  constructor
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht]; simp
  · rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt ht

theorem iota_coord {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) {s : Site} (hs : s ∈ Vf N) (j : Fin 3) :
    (canon N (iota N c s)) j = c j + (if s j = N then 1 else 0) ∧
    (loc N (iota N c s)) j = if s j = N then 0 else s j := by
  have : NeZero (n j / N) := ⟨by have := hge j; omega⟩
  have hsj := mem_Vf.mp hs j
  by_cases h : s j = N
  · have hz : (iota N c s) j = ((((N * ((c j).val + 1) : ℕ) : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ZMod (n j)) := by
      unfold iota; rw [h]; push_cast; ring_nf
    have := coord_canon hN (hd j) (by have := hge j; omega) ((c j).val + 1) 0 (by omega)
    unfold canon loc
    simp only [hz, this.1, this.2, h, ite_true]
    refine ⟨?_, by simp⟩
    rw [ZMod.natCast_mod]; push_cast; rw [ZMod.natCast_zmod_val]
  · have hlt : s j < N := by omega
    have hz : (iota N c s) j = ((((N * ((c j).val) : ℕ) : ℤ) + ((s j).toNat : ℤ) : ℤ) : ZMod (n j)) := by
      unfold iota; rw [Int.toNat_of_nonneg hsj.1]
    have := coord_canon hN (hd j) (by have := hge j; omega) ((c j).val) (s j).toNat (by omega)
    unfold canon loc
    simp only [hz, this.1, this.2, h, ite_false]
    refine ⟨?_, by simp; omega⟩
    rw [ZMod.natCast_mod, ZMod.natCast_zmod_val]; simp

end
end Cube
end UVLean
