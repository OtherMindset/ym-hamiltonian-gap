/- Reply 28 (B3 lift), step 8: localisation. `L⁰_U` support, and `qb` only reads its arguments near
the support, so the pointwise closeness `L⁰_U A ≈ phiC` is needed only near `Sup`. No `sorry`. -/
import LongTable.S11bb7

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem L0_supp (v : Conf n' G) (Sup : Finset (Link n')) (y : Link n' → Lg.𝔤)
    (hy : ∀ l, l ∉ Sup → y l = 0) (z : Site n') (I : Fin 3) (h : Ext.L0 Lg v y z I ≠ 0) :
    ∃ l ∈ Sup, ∃ δ : Fin 3 → ℤ, (∀ i, -1 ≤ δ i ∧ δ i ≤ 1) ∧ z = l.1 + dsp n' δ := by
  set μ := (planeDirs I).1
  set ν := (planeDirs I).2
  by_contra hcon
  push Not at hcon
  have key : ∀ l : Link n', ∀ δ : Fin 3 → ℤ, (∀ i, -1 ≤ δ i ∧ δ i ≤ 1) → z = l.1 + dsp n' δ → y l = 0 := by
    intro l δ hδ hz
    by_contra hne
    exact hcon l (by by_contra hn; exact hne (hy l hn)) δ hδ hz
  have z0 : dsp n' (0 : Fin 3 → ℤ) = 0 := by funext i; simp [dsp]
  have a1 : y (z, μ) = 0 := key (z, μ) 0 (fun i => by simp) (by rw [z0]; simp)
  have a2 : y (z, ν) = 0 := key (z, ν) 0 (fun i => by simp) (by rw [z0]; simp)
  have a3 : y (shift μ z, ν) = 0 := key (shift μ z, ν) _ (Ext.neg_single_range μ) (Ext.back_shift z μ)
  have a4 : y (shift ν z, μ) = 0 := key (shift ν z, μ) _ (Ext.neg_single_range ν) (Ext.back_shift z ν)
  apply h
  simp only [Ext.L0]
  rw [a1, a2, a3, a4]; simp

theorem qb_congr_right (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (T : Site n' → ZP → Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)
    (b Δ Δ' : Site n' → Fin 3 → Lg.𝔤)
    (h : ∀ z I, b z I ≠ 0 → ∀ d ∈ Bx R, ∀ J, Δ (z + dsp n' d) J = Δ' (z + dsp n' d) J) :
    Ext.qb Lg R m T b Δ = Ext.qb Lg R m T b Δ' := by
  unfold Ext.qb
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun d hd => ?_
  by_cases hb : b z I = 0
  · simp [hb]
  · rw [h z I hb d hd J]

theorem qb_congr_left (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (T : Site n' → ZP → Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)
    (b Δ Δ' : Site n' → Fin 3 → Lg.𝔤)
    (h : ∀ z I, ∀ d ∈ Bx R, ∀ J, b (z + dsp n' d) J ≠ 0 → Δ z I = Δ' z I) :
    Ext.qb Lg R m T Δ b = Ext.qb Lg R m T Δ' b := by
  unfold Ext.qb
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun d hd => ?_
  by_cases hb : b (z + dsp n' d) J = 0
  · simp [hb]
  · rw [h z I d hd J hb]

variable [T2Space G]

theorem D_l2z (E : LieEst Lg) (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (M : ℝ) (hm : ∀ I J d, |m I J d| ≤ M)
    (U : Conf n' G) (g : ℝ) (N : ℕ) (S : Finset (Cube.CS n' N)) (Sup : Finset (Link n'))
    (t : ℝ) (ht : 0 ≤ t)
    (hgood : ∀ l ∈ Sup, ∀ e ∈ Bx (R + 1), ∀ ν, Lg.dist1 (U (l.1 + dsp n' e, ν)) ≤ t)
    (hsup : ∀ y, XSL Lg N S y → ∀ l, l ∉ Sup → y l = 0)
    (x x1 A : Link n' → Lg.𝔤)
    (hx : DirStat Lg R m g U N S x) (hx1 : Estat Lg R m (1 : Conf n' G) N S A x1)
    (hA : ∀ l, l ∉ Sup → A l = 0)
    (Zs : Finset (Site n')) (hZs : ∀ l ∈ Sup, ∀ δ ∈ Bx (R + 1), l.1 + dsp n' δ ∈ Zs)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hΔ : ∀ z ∈ Zs, ∀ I, ‖Ext.L0 Lg U A z I - Ext.phiC Lg g U z I‖ ≤ ε)
    (Cz : ℝ) (hCz : 0 < Cz)
    (hCoer : ∀ w : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → w l = 0) →
      ∑ l, ‖w l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m (1 : Conf n' G) w w) :
    ∑ l, ‖(x - x1) l‖ ^ 2 ≤
      (Cz * (432 * M * (Bx R).card * E.C * (t + 3 * R * t) * (Ext.nx1 Lg x + Ext.nx1 Lg A) +
        108 * M * (Bx R).card * Zs.card * ε)) ^ 2 * Sup.card := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0 0 0)
  set K1 : ℝ := 432 * M * (Bx R).card * E.C * (t + 3 * R * t) with hK1
  set T3 : ℝ := 108 * M * (Bx R).card * Zs.card * ε with hT3
  set Ct : ℝ := K1 * (Ext.nx1 Lg x + Ext.nx1 Lg A) + T3 with hCt
  have hC : 0 ≤ E.C := by linarith [E.C_ge]
  have hK10 : 0 ≤ K1 := by
    rw [hK1]
    have : 0 ≤ t + 3 * R * t := by positivity
    positivity
  have hT30 : 0 ≤ T3 := by rw [hT3]; positivity
  have hnx : ∀ w : Link n' → Lg.𝔤, 0 ≤ Ext.nx1 Lg w := fun w => Ext.nx1_nonneg Lg w
  have hCt0 : 0 ≤ Ct := by
    rw [hCt]; have := hnx x; have := hnx A; positivity
  -- the key bound on `Hb 1 D y`
  have key : ∀ y, XSL Lg N S y → |Ext.Hb Lg R m (1 : Conf n' G) (x - x1) y| ≤ Ct * Ext.nx1 Lg y := by
    intro y hy
    have hgx : ∀ l, (x l ≠ 0 ∨ y l ≠ 0) → ∀ e ∈ Bx (R + 1), ∀ ν,
        Lg.dist1 (U (l.1 + dsp n' e, ν)) ≤ t := by
      intro l hl
      refine hgood l ?_
      by_contra hn
      rcases hl with h | h
      · exact h (hsup x hx.1 l hn)
      · exact h (hsup y hy l hn)
    have hgA : ∀ l, (A l ≠ 0 ∨ y l ≠ 0) → ∀ e ∈ Bx (R + 1), ∀ ν,
        Lg.dist1 (U (l.1 + dsp n' e, ν)) ≤ t := by
      intro l hl
      refine hgood l ?_
      by_contra hn
      rcases hl with h | h
      · exact h (hA l hn)
      · exact h (hsup y hy l hn)
    have c1 := Ext.Hb_close_loc Lg E R m M hm U x y t ht hgx
    have c2 := Ext.Hb_close_loc Lg E R m M hm U A y t ht hgA
    have s1 := hx1.2 y hy
    rw [Ext.Hb_add_left] at s1
    have s2 := hx.2 y hy
    -- the third term
    obtain ⟨Δ0, hΔ0⟩ : ∃ Δ0 : Site n' → Fin 3 → Lg.𝔤, Δ0 = Ext.L0 Lg U A - Ext.phiC Lg g U := ⟨_, rfl⟩
    have eΔ : Ext.L0 Lg U A = Δ0 + Ext.phiC Lg g U := by rw [hΔ0]; abel
    set Δ : Site n' → Fin 3 → Lg.𝔤 := fun z I => if z ∈ Zs then Δ0 z I else 0 with hΔd
    have hΔ' : ∀ z I, ‖Δ z I‖ ≤ if z ∈ Zs then ε else 0 := by
      intro z I
      by_cases hz : z ∈ Zs
      · simp only [hΔd, if_pos hz]; rw [hΔ0]; exact hΔ z hz I
      · simp [hΔd, hz]
    have hbsupp : ∀ z I, Ext.L0 Lg U y z I ≠ 0 → ∃ l ∈ Sup, ∃ δ : Fin 3 → ℤ, (∀ i, -1 ≤ δ i ∧ δ i ≤ 1) ∧
        z = l.1 + dsp n' δ := fun z I h => L0_supp Lg U Sup y (hsup y hy) z I h
    have e3 : Ext.Hb Lg R m U A y - Ext.lb Lg R m g U y =
        (Ext.qb Lg R m (Ext.T0 Lg U) Δ (Ext.L0 Lg U y) + Ext.qb Lg R m (Ext.T0 Lg U) (Ext.L0 Lg U y) Δ) / 2 := by
      have c1 : Ext.qb Lg R m (Ext.T0 Lg U) (Ext.L0 Lg U y) Δ0 = Ext.qb Lg R m (Ext.T0 Lg U) (Ext.L0 Lg U y) Δ := by
        refine qb_congr_right Lg R m _ _ Δ0 Δ fun z I hb d hd J => ?_
        obtain ⟨l, hl, δ, hδ, hz⟩ := hbsupp z I hb
        have hmem : z + dsp n' d ∈ Zs := by
          have : z + dsp n' d = l.1 + dsp n' (δ + d) := by rw [hz, Ext.dsp_add, add_assoc]
          rw [this]
          refine hZs l hl _ ?_
          rw [mem_Bx]; intro i
          have h1 := hδ i
          have h2 := (mem_Bx R d).1 hd i
          simp only [Pi.add_apply]; push_cast; omega
        simp [hΔd, hmem]
      have c2 : Ext.qb Lg R m (Ext.T0 Lg U) Δ0 (Ext.L0 Lg U y) = Ext.qb Lg R m (Ext.T0 Lg U) Δ (Ext.L0 Lg U y) := by
        refine qb_congr_left Lg R m _ _ Δ0 Δ fun z I d hd J hb => ?_
        obtain ⟨l, hl, δ, hδ, hz⟩ := hbsupp _ J hb
        have hmem : z ∈ Zs := by
          have : z = l.1 + dsp n' (δ - d) := by
            rw [dsp_sub', ← add_sub_assoc, ← hz]; abel
          rw [this]
          refine hZs l hl _ ?_
          rw [mem_Bx]; intro i
          have h1 := hδ i
          have h2 := (mem_Bx R d).1 hd i
          simp only [Pi.sub_apply]; push_cast; omega
        simp [hΔd, hmem]
      rw [← c1, ← c2]
      unfold Ext.Hb Ext.lb
      rw [eΔ, Ext.qb_add_left, Ext.qb_add_right]
      ring
    have sΔ : Ext.S1 Lg Δ ≤ 3 * Zs.card * ε := by
      unfold Ext.S1
      calc ∑ z : Site n', ∑ I : Fin 3, ‖Δ z I‖ ≤ ∑ z : Site n', ∑ I : Fin 3, (if z ∈ Zs then ε else 0) :=
            Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun I _ => hΔ' z I
        _ = 3 * Zs.card * ε := by
            simp [Finset.sum_const, Finset.sum_ite_mem]
            ring
    have sy : Ext.S1 Lg (Ext.L0 Lg U y) ≤ 12 * Ext.nx1 Lg y := Ext.S1_L0_le Lg U y
    have q1 := qb_abs_le Lg R m M hm (Ext.T0 Lg U) Δ (Ext.L0 Lg U y)
    have q2 := qb_abs_le Lg R m M hm (Ext.T0 Lg U) (Ext.L0 Lg U y) Δ
    have hS1y : 0 ≤ Ext.S1 Lg (Ext.L0 Lg U y) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hS1Δ : 0 ≤ Ext.S1 Lg Δ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hΔs : ∑ z : Site n', ∑ I : Fin 3, ‖Δ z I‖ = Ext.S1 Lg Δ := rfl
    have hys : ∑ z : Site n', ∑ I : Fin 3, ‖Ext.L0 Lg U y z I‖ = Ext.S1 Lg (Ext.L0 Lg U y) := rfl
    rw [hΔs] at q1
    rw [hys] at q2
    have hBx : (0 : ℝ) ≤ (Bx R).card := Nat.cast_nonneg _
    have h3B : (0 : ℝ) ≤ 3 * (Bx R).card := mul_nonneg (by norm_num) hBx
    have hZ0 : (0 : ℝ) ≤ 3 * Zs.card * ε := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hε
    have b1 : |Ext.qb Lg R m (Ext.T0 Lg U) Δ (Ext.L0 Lg U y)| ≤ M * (3 * (Bx R).card * (3 * Zs.card * ε) * (12 * Ext.nx1 Lg y)) := by
      refine q1.trans (mul_le_mul_of_nonneg_left ?_ hM)
      have := hnx y
      exact mul_le_mul (mul_le_mul_of_nonneg_left sΔ h3B) sy hS1y (mul_nonneg h3B hZ0)
    have b2 : |Ext.qb Lg R m (Ext.T0 Lg U) (Ext.L0 Lg U y) Δ| ≤ M * (3 * (Bx R).card * (12 * Ext.nx1 Lg y) * (3 * Zs.card * ε)) := by
      refine q2.trans (mul_le_mul_of_nonneg_left ?_ hM)
      have := hnx y
      exact mul_le_mul (mul_le_mul_of_nonneg_left sy h3B) sΔ hS1Δ (mul_nonneg h3B (by linarith [hnx y]))
    have b3 : |Ext.Hb Lg R m U A y - Ext.lb Lg R m g U y| ≤ T3 * Ext.nx1 Lg y := by
      rw [e3, abs_div, abs_two]
      have h := abs_add_le (Ext.qb Lg R m (Ext.T0 Lg U) Δ (Ext.L0 Lg U y)) (Ext.qb Lg R m (Ext.T0 Lg U) (Ext.L0 Lg U y) Δ)
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : T3 * Ext.nx1 Lg y * 2 = M * (3 * (Bx R).card * (3 * Zs.card * ε) * (12 * Ext.nx1 Lg y)) +
          M * (3 * (Bx R).card * (12 * Ext.nx1 Lg y) * (3 * Zs.card * ε)) := by
        rw [hT3]; ring
      linarith
    -- assemble
    have eD : Ext.Hb Lg R m (1 : Conf n' G) (x - x1) y =
        (Ext.Hb Lg R m (1 : Conf n' G) x y - Ext.Hb Lg R m U x y) +
        (Ext.Hb Lg R m (1 : Conf n' G) A y - Ext.Hb Lg R m U A y) +
        (Ext.Hb Lg R m U A y - Ext.lb Lg R m g U y) := by
      rw [Hb_sub_left]
      linarith
    rw [eD]
    have a1 : |Ext.Hb Lg R m (1 : Conf n' G) x y - Ext.Hb Lg R m U x y| ≤ K1 * Ext.nx1 Lg x * Ext.nx1 Lg y := by
      rw [abs_sub_comm]; exact c1
    have a2 : |Ext.Hb Lg R m (1 : Conf n' G) A y - Ext.Hb Lg R m U A y| ≤ K1 * Ext.nx1 Lg A * Ext.nx1 Lg y := by
      rw [abs_sub_comm]; exact c2
    have := abs_add_le (Ext.Hb Lg R m (1 : Conf n' G) x y - Ext.Hb Lg R m U x y +
        (Ext.Hb Lg R m (1 : Conf n' G) A y - Ext.Hb Lg R m U A y)) (Ext.Hb Lg R m U A y - Ext.lb Lg R m g U y)
    have := abs_add_le (Ext.Hb Lg R m (1 : Conf n' G) x y - Ext.Hb Lg R m U x y)
      (Ext.Hb Lg R m (1 : Conf n' G) A y - Ext.Hb Lg R m U A y)
    rw [hCt]
    nlinarith
  -- coercivity with `y = D`
  have hD : XSL Lg N S (x - x1) := (XSsub Lg N S).sub_mem hx.1 hx1.1
  set D := x - x1 with hDd
  have hk := key D hD
  have hcoer := hCoer D hD.1
  set Q := ∑ l, ‖D l‖ ^ 2 with hQ
  have hn1 : Ext.nx1 Lg D = ∑ l ∈ Sup, ‖D l‖ := by
    unfold Ext.nx1
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
    rw [hsup D hD l hl]; simp
  have hcs : (∑ l ∈ Sup, ‖D l‖) ^ 2 ≤ Sup.card * ∑ l ∈ Sup, ‖D l‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have hQs : ∑ l ∈ Sup, ‖D l‖ ^ 2 ≤ Q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)
  have hn0 : 0 ≤ Ext.nx1 Lg D := Ext.nx1_nonneg Lg D
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : Q ≤ Cz * Ct * Ext.nx1 Lg D := by
    calc Q ≤ Cz * Ext.Hb Lg R m (1 : Conf n' G) D D := hcoer
      _ ≤ Cz * (Ct * Ext.nx1 Lg D) := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hk) hCz.le
      _ = Cz * Ct * Ext.nx1 Lg D := by ring
  have h2 : (Ext.nx1 Lg D) ^ 2 ≤ Sup.card * Q := by
    rw [hn1]
    exact hcs.trans (mul_le_mul_of_nonneg_left hQs (Nat.cast_nonneg _))
  have hB : 0 ≤ Cz * Ct := by positivity
  rcases hQ0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have h3 : Q ^ 2 ≤ (Cz * Ct) ^ 2 * (Sup.card * Q) := by
      calc Q ^ 2 ≤ (Cz * Ct * Ext.nx1 Lg D) ^ 2 := by
            exact pow_le_pow_left₀ hQ0 h1 2
        _ = (Cz * Ct) ^ 2 * (Ext.nx1 Lg D) ^ 2 := by ring
        _ ≤ (Cz * Ct) ^ 2 * (Sup.card * Q) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have : Q * Q ≤ ((Cz * Ct) ^ 2 * Sup.card) * Q := by
      calc Q * Q = Q ^ 2 := by ring
        _ ≤ (Cz * Ct) ^ 2 * (Sup.card * Q) := h3
        _ = ((Cz * Ct) ^ 2 * Sup.card) * Q := by ring
    exact le_of_mul_le_mul_right this hpos


end Blk
end Lat3
end UVLean
