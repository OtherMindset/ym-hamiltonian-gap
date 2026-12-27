/- Lemma 6.8: the weighted energy of a minimiser, in terms of the coarse field.  No `sorry`. -/
import LongTable.Loc5

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem ew2 {n : Lat3.Tor} (N : ℕ) {W : ℝ} (hW : W ≠ 0) (hN : 1 ≤ N) (z0 z : Lat3.Site n) :
    ew N (2 * W) z0 z ^ 2 = ew N W z0 z := by
  unfold ew
  rw [← Real.exp_nat_mul]
  congr 1
  have : (N : ℝ) ≠ 0 := by have : (0 : ℝ) < N := by exact_mod_cast hN
                           exact this.ne'
  push_cast
  field_simp

theorem ew_sq_cmp {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) {W : ℝ}
    (hW : 2 ≤ W) (z0 : Lat3.Site n) (c₁ : CS n N) {s : Site} (hs : s ∈ Vf N) :
    ew N W z0 (iota N c₁ 0) ^ 2 ≤ 3 * ew N W z0 (iota N c₁ s) ^ 2 ∧
    ew N W z0 (iota N c₁ s) ^ 2 ≤ 3 * ew N W z0 (iota N c₁ 0) ^ 2 := by
  have hW0 : 0 < W := by linarith
  obtain ⟨h1, h2⟩ := ew_point hN hd hge hW0 z0 c₁ hs
  have hE : Real.exp (1 / W) ^ 2 ≤ 3 := by
    rw [← Real.exp_nat_mul]
    apply exp_le_three
    push_cast
    rw [mul_one_div, div_le_one hW0]; linarith
  have p0 := ew_pos N W z0 (iota N c₁ 0)
  have ps := ew_pos N W z0 (iota N c₁ s)
  constructor
  · calc ew N W z0 (iota N c₁ 0) ^ 2 ≤ (Real.exp (1 / W) * ew N W z0 (iota N c₁ s)) ^ 2 :=
          pow_le_pow_left₀ p0.le h2 2
      _ = Real.exp (1 / W) ^ 2 * ew N W z0 (iota N c₁ s) ^ 2 := by ring
      _ ≤ 3 * _ := by gcongr
  · calc ew N W z0 (iota N c₁ s) ^ 2 ≤ (Real.exp (1 / W) * ew N W z0 (iota N c₁ 0)) ^ 2 :=
          pow_le_pow_left₀ ps.le h1 2
      _ = Real.exp (1 / W) ^ 2 * ew N W z0 (iota N c₁ 0) ^ 2 := by ring
      _ ≤ 3 * _ := by gcongr

/-- the pointwise bound of a cell weight by a face weight -/
theorem ew_face {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) {W : ℝ}
    (hW : 4 ≤ W) (c : CS n N) (x : CS n N × (Fin 3 × Bool)) :
    ew N (2 * W) (iota N c 0) (iota N x.1 0) ^ 2 ≤ 3 * Real.exp (-(cdc (gf x).1 c : ℝ) / W) := by
  have hW0 : 0 < W := by linarith
  rw [ew2 N hW0.ne' hN]
  have h1 := ew_cell_up hN hd hge hW0 c x.1
  have h2 : cdc (gf x).1 c ≤ cdc (gf x).1 x.1 + cdc x.1 c := cdc_tri _ _ _
  have h3 : cdc (gf x).1 x.1 ≤ 1 := gf_cdc hge x.1 x.2
  have h4 : (cdc (gf x).1 c : ℝ) ≤ 1 + cdc x.1 c := by exact_mod_cast (by omega : cdc (gf x).1 c ≤ 1 + cdc x.1 c)
  refine h1.trans ?_
  have : Real.exp ((1 - (cdc x.1 c : ℝ)) / W) ≤ Real.exp (2 / W) * Real.exp (-(cdc (gf x).1 c : ℝ) / W) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hW0.le
    linarith
  have h5 : Real.exp (2 / W) ≤ 3 := by
    apply exp_le_three
    rw [div_le_one hW0]; linarith
  refine this.trans ?_
  exact mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le

theorem Tbound : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n : Lat3.Tor) [∀ i, NeZero (n i)] (N : ℕ), 2 ≤ N →
    (∀ j, N ∣ n j) → (∀ j, 4 ≤ n j / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → ∀ κ : ℝ, 1 ≤ κ →
    ∀ (Y : Finset (CS n N)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ),
    (∀ u v, m u v = m v u) → (∀ u v, R < dst u.1 v.1 → m u v = 0) →
    (∀ F, κ⁻¹ * dotP (plaqsY N Y) F F ≤ dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F)) →
    (∀ F, dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F) ≤ κ * dotP (plaqsY N Y) F F) →
    ∀ (A' : CS n N × Fin 3 → ℝ) (Ab : Lat3.Link n → ℝ), Feas N Y (fun e => Real.sqrt N * A' e) Ab →
    (∀ A, Feas N Y (fun e => Real.sqrt N * A' e) A → qf N Y m Ab ≤ qf N Y m A) →
    ∀ (c : CS n N) (W : ℝ), C0 * κ ^ 2 * Real.log (2 * N) ≤ W →
    ∑ c₃ ∈ Y, ew N (2 * W) (iota N c 0) (iota N c₃ 0) ^ 2 * ∑ u ∈ plaqsOf N c₃, dT Ab u ^ 2 ≤
      17496 * κ ^ 4 * ∑ p ∈ CPY Y, Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2 := by
  obtain ⟨C0, hC0, H⟩ := lemma66_ii
  refine ⟨max C0 4, lt_of_lt_of_le hC0 (le_max_left _ _), ?_⟩
  intro n _ N hN2 hd hge R hR hRN κ hκ Y m hsym hrange hlow hup A' Ab hAb hmin c W hW
  have hN1 : 1 ≤ N := by omega
  have hL1 : 1 ≤ Real.log (2 * N) := log_ge_one hN2
  have hκ0 : 0 < κ := by linarith
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
  have hK : 1 ≤ κ ^ 2 * Real.log (2 * N) := by nlinarith
  have hW4 : 4 ≤ W := by
    have h1 : 4 ≤ max C0 4 := le_max_right _ _
    nlinarith
  have hW0 : 0 < W := by linarith
  have hWC : C0 * κ ^ 2 * Real.log (2 * N) ≤ 2 * W := by
    have h1 : C0 ≤ max C0 4 := le_max_left _ _
    have : C0 * κ ^ 2 * Real.log (2 * N) ≤ (max C0 4) * κ ^ 2 * Real.log (2 * N) := by
      have : 0 ≤ κ ^ 2 * Real.log (2 * N) := by linarith
      nlinarith
    linarith
  set a : CS n N × Fin 3 → ℝ := fun e => Real.sqrt N * A' e with ha
  set ν := ew N (2 * W) (iota N c 0) with hν
  have hνok : WeightOK N (2 * W) ν := ew_ok hN1 (by linarith) _
  have hII := H n N hN2 hd hge R hR hRN κ hκ Y m hsym hrange hlow hup a Ab hAb hmin (2 * W) hWC ν hνok
  -- step a
  have hA : ∀ c₃ ∈ Y, ν (iota N c₃ 0) ^ 2 * ∑ u ∈ plaqsOf N c₃, dT Ab u ^ 2 ≤
      3 * ∑ u ∈ plaqsOf N c₃, ν u.1 ^ 2 * dT Ab u ^ 2 := by
    intro c₃ _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u hu => ?_)
    obtain ⟨s, -, -, hs, -, -, hu1, -, -⟩ := plaq_sites c₃ hu
    have := (ew_sq_cmp hN1 hd hge (by linarith : (2 : ℝ) ≤ 2 * W) (iota N c 0) c₃ hs).1
    rw [hu1]
    calc ν (iota N c₃ 0) ^ 2 * dT Ab u ^ 2 ≤ (3 * ν (iota N c₃ s) ^ 2) * dT Ab u ^ 2 := by gcongr
      _ = _ := by ring
  have hB : ∑ c₃ ∈ Y, ν (iota N c₃ 0) ^ 2 * ∑ u ∈ plaqsOf N c₃, dT Ab u ^ 2 ≤
      6 * ∑ u ∈ plaqsY N Y, ν u.1 ^ 2 * dT Ab u ^ 2 := by
    calc _ ≤ ∑ c₃ ∈ Y, 3 * ∑ u ∈ plaqsOf N c₃, ν u.1 ^ 2 * dT Ab u ^ 2 := Finset.sum_le_sum hA
      _ = 3 * ∑ c₃ ∈ Y, ∑ u ∈ plaqsOf N c₃, ν u.1 ^ 2 * dT Ab u ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 3 * (2 * ∑ u ∈ plaqsY N Y, ν u.1 ^ 2 * dT Ab u ^ 2) := by
          gcongr
          exact (plaq_cover hN1 hd hge Y (fun u => ν u.1 ^ 2 * dT Ab u ^ 2)
            (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).2
      _ = _ := by ring
  -- step c
  have hC : ∑ u ∈ plaqsY N Y, ν u.1 ^ 2 * dT (Atil N a) u ^ 2 ≤
      3 * ∑ c₂ ∈ Y, ν (iota N c₂ 0) ^ 2 * ∑ u ∈ plaqsOf N c₂, dT (Atil N a) u ^ 2 := by
    refine (plaq_cover hN1 hd hge Y (fun u => ν u.1 ^ 2 * dT (Atil N a) u ^ 2)
      (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun c₂ _ => ?_)
    rw [← mul_assoc, mul_comm 3, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u hu => ?_)
    obtain ⟨s, -, -, hs, -, -, hu1, -, -⟩ := plaq_sites c₂ hu
    have := (ew_sq_cmp hN1 hd hge (by linarith : (2 : ℝ) ≤ 2 * W) (iota N c 0) c₂ hs).2
    rw [hu1]
    calc ν (iota N c₂ s) ^ 2 * dT (Atil N a) u ^ 2 ≤ (3 * ν (iota N c₂ 0) ^ 2) * dT (Atil N a) u ^ 2 := by gcongr
      _ = _ := by ring
  have hD : ∑ c₂ ∈ Y, ν (iota N c₂ 0) ^ 2 * ∑ u ∈ plaqsOf N c₂, dT (Atil N a) u ^ 2 ≤
      12 * ∑ p ∈ CPY Y, Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2 := by
    have h1 : ∀ c₂ ∈ Y, ν (iota N c₂ 0) ^ 2 * ∑ u ∈ plaqsOf N c₂, dT (Atil N a) u ^ 2 ≤
        2 * ∑ y : Fin 3 × Bool, ν (iota N c₂ 0) ^ 2 * dC A' (gf (c₂, y)) ^ 2 := by
      intro c₂ _
      have := interp_cell hN1 hd hge c₂ A'
      calc _ ≤ ν (iota N c₂ 0) ^ 2 * (2 * ∑ y : Fin 3 × Bool, dC A' (gf (c₂, y)) ^ 2) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = _ := by rw [mul_left_comm, Finset.mul_sum]
    have h2 : ∑ c₂ ∈ Y, ∑ y : Fin 3 × Bool, ν (iota N c₂ 0) ^ 2 * dC A' (gf (c₂, y)) ^ 2 ≤
        3 * ∑ x ∈ Y ×ˢ (Finset.univ : Finset (Fin 3 × Bool)),
          Real.exp (-(cdc (gf x).1 c : ℝ) / W) * dC A' (gf x) ^ 2 := by
      rw [← Finset.sum_product' (f := fun c₂ y => ν (iota N c₂ 0) ^ 2 * dC A' (gf (c₂, y)) ^ 2), Finset.mul_sum]
      refine Finset.sum_le_sum (fun x _ => ?_)
      have := ew_face hN1 hd hge hW4 c x
      calc ν (iota N x.1 0) ^ 2 * dC A' (gf (x.1, x.2)) ^ 2 ≤ (3 * Real.exp (-(cdc (gf x).1 c : ℝ) / W)) * dC A' (gf x) ^ 2 := by
            gcongr
        _ = _ := by ring
    have h3 := (sum_gf_cover Y (fun p => Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2)
      (fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).2
    calc _ ≤ ∑ c₂ ∈ Y, 2 * ∑ y : Fin 3 × Bool, ν (iota N c₂ 0) ^ 2 * dC A' (gf (c₂, y)) ^ 2 :=
          Finset.sum_le_sum h1
      _ = 2 * ∑ c₂ ∈ Y, ∑ y : Fin 3 × Bool, ν (iota N c₂ 0) ^ 2 * dC A' (gf (c₂, y)) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 2 * (3 * (2 * ∑ p ∈ CPY Y, Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2)) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = _ := by ring
  set S := ∑ p ∈ CPY Y, Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun p _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have h8 : 0 ≤ κ ^ 2 := by positivity
  calc _ ≤ 6 * ∑ u ∈ plaqsY N Y, ν u.1 ^ 2 * dT Ab u ^ 2 := hB
    _ ≤ 6 * ((1 + 8 * κ ^ 2) ^ 2 * ∑ u ∈ plaqsY N Y, ν u.1 ^ 2 * dT (Atil N a) u ^ 2) := by
        gcongr
    _ ≤ 6 * ((1 + 8 * κ ^ 2) ^ 2 * (3 * (12 * S))) := by
        gcongr
        exact hC.trans (by gcongr)
    _ ≤ 17496 * κ ^ 4 * S := by
        have : (1 + 8 * κ ^ 2) ^ 2 ≤ 81 * κ ^ 4 := by nlinarith
        nlinarith

end
end Cube
end UVLean
