/- Lemma 6.8: exponential weights centred at a cell, and the shift of a coarse plaquette.  No `sorry`. -/
import LongTable.Loc4

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- the weight `exp(-dst(z,z0)/(N W))` -/
def ew {n : Lat3.Tor} (N : ℕ) (W : ℝ) (z0 : Lat3.Site n) (z : Lat3.Site n) : ℝ :=
  Real.exp (-(dst z z0 : ℝ) / (N * W))

theorem ew_pos {n : Lat3.Tor} (N : ℕ) (W : ℝ) (z0 z : Lat3.Site n) : 0 < ew N W z0 z := Real.exp_pos _

theorem ew_ok {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) {W : ℝ} (hW : 0 < W) (z0 : Lat3.Site n) :
    WeightOK N W (ew N W z0) := weightOK_exp hN hW z0

theorem ew_ratio {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) {W : ℝ} (hW : 0 < W) (z0 z z' : Lat3.Site n) (D : ℕ)
    (h : dst z z' ≤ D) : ew N W z0 z ≤ Real.exp ((D : ℝ) / (N * W)) * ew N W z0 z' := by
  have hNW : 0 < (N : ℝ) * W := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  unfold ew
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : dst z' z0 ≤ dst z' z + dst z z0 := dst_tri z' z z0
  have h2 : dst z' z = dst z z' := dst_symm z' z
  have h3 : (dst z' z0 : ℝ) ≤ D + dst z z0 := by
    have : dst z' z0 ≤ D + dst z z0 := by omega
    exact_mod_cast this
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hNW.le
  linarith

/-- `w(iota c₁ 0) ≤ e^{1/W} e^{-cdc/W}` for the weight centred at `iota c 0` -/
theorem ew_cell_up {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) {W : ℝ}
    (hW : 0 < W) (c c₁ : CS n N) :
    ew N W (iota N c 0) (iota N c₁ 0) ≤ Real.exp ((1 - (cdc c₁ c : ℝ)) / W) := by
  have hNW : 0 < (N : ℝ) * W := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have h := dst_ge_cells hN hd hge c₁ c (zero_mem_Vf N) (zero_mem_Vf N)
  unfold ew
  apply Real.exp_le_exp.mpr
  have h' : (N : ℝ) * cdc c₁ c ≤ dst (iota N c₁ 0) (iota N c 0) + N := by exact_mod_cast h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_div_iff₀ hNW hW]
  nlinarith

theorem ew_cell_low {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) {W : ℝ}
    (hW : 0 < W) (c c₁ : CS n N) :
    Real.exp (-((cdc c₁ c : ℝ) + 1) / W) ≤ ew N W (iota N c 0) (iota N c₁ 0) := by
  have hNW : 0 < (N : ℝ) * W := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have h := dst_le_cells hN hd hge c₁ c (zero_mem_Vf N) (zero_mem_Vf N)
  unfold ew
  apply Real.exp_le_exp.mpr
  have h' : (dst (iota N c₁ 0) (iota N c 0) : ℝ) ≤ N * cdc c₁ c + N := by exact_mod_cast h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_div_iff₀ hW hNW]
  nlinarith

/-- a point of a cell is within `N` of its corner, so the weights compare -/
theorem ew_point {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) {W : ℝ}
    (hW : 0 < W) (z0 : Lat3.Site n) (c₁ : CS n N) {s : Site} (hs : s ∈ Vf N) :
    ew N W z0 (iota N c₁ s) ≤ Real.exp (1 / W) * ew N W z0 (iota N c₁ 0) ∧
    ew N W z0 (iota N c₁ 0) ≤ Real.exp (1 / W) * ew N W z0 (iota N c₁ s) := by
  have hNW : (N : ℝ) * W ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have h1 := dst_le_cells hN hd hge c₁ c₁ hs (zero_mem_Vf N)
  have h2 := dst_le_cells hN hd hge c₁ c₁ (zero_mem_Vf N) hs
  have e : (N : ℝ) / (N * W) = 1 / W := by field_simp
  have c0 : cdc c₁ c₁ = 0 := by
    unfold cdc; exact Nat.le_zero.mp (Finset.sup_le (fun j _ => by simp [cd]))
  rw [c0] at h1 h2
  simp only [mul_zero, zero_add] at h1 h2
  constructor
  · have := ew_ratio hN hW z0 _ _ N h1; rwa [e] at this
  · have := ew_ratio hN hW z0 _ _ N h2; rwa [e] at this

theorem cd_one_le (M : ℕ) [NeZero M] : cd M (1 : ZMod M) ≤ 1 := by
  have := cd_le_natAbs M 1
  simpa using this

theorem cdc_cshift {n : Lat3.Tor} {N : ℕ} (hge : ∀ j, 4 ≤ n j / N) (μ : Fin 3) (c : CS n N) :
    cdc (cshift μ c) c ≤ 1 := by
  apply Finset.sup_le
  intro j _
  have : NeZero (n j / N) := ⟨by have := hge j; omega⟩
  unfold cshift
  have e : (c j + (if j = μ then 1 else 0)) - c j = if j = μ then 1 else 0 := by ring
  rw [e]
  split_ifs
  · exact cd_one_le _
  · simp [cd]

theorem gf_cdc {n : Lat3.Tor} {N : ℕ} (hge : ∀ j, 4 ≤ n j / N) (c : CS n N) (y : Fin 3 × Bool) :
    cdc (gf (c, y)).1 c ≤ 1 := by
  unfold gf
  by_cases h : y.2
  · simp only [h, ite_true]; exact cdc_cshift hge _ c
  · simp only [h]; 
    have : cdc c c = 0 := by
      unfold cdc; exact Nat.le_zero.mp (Finset.sup_le (fun j _ => by simp [cd]))
    simp [this]

theorem exp_le_three {x : ℝ} (h : x ≤ 1) : Real.exp x ≤ 3 := by
  have := Real.exp_one_lt_d9
  linarith [Real.exp_le_exp.mpr h]

end
end Cube
end UVLean
