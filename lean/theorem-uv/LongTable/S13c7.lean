/- Reply 32, job K1c (part 4): the sum bound for `v = g⁻¹ Log b̂` at `V = 1`.  No `sorry`. -/
import LongTable.S13c6

open scoped Classical
open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **K1c, sum bound.**  With `B = Bc …`, `p = pathU N B`, `v = vfld Lg g (gact p B)`:
`∑_{z',I} ‖L⁰_{z',I}(v;1)‖² ≤ 72(R+1)³ (a+e)² + 864 (R+1)³ N³ e²`, where
`a = g⁻¹ κ₀ · 8R²s`, `e = g⁻¹ C_E (4 κ₀ s₁)²`, `κ₀ = πρ/2`, `s₁ = (36(R+1)³+1)·2R²s`.
The constants `72`, `864`, `8`, `36` do not depend on `N`; `N³` enters only through the number of
plaquettes that touch the cells meeting the support of `B`. -/
theorem K1c_sum [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ)
    (g : ℝ) (hg : 0 < g) (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (R : ℕ) (hR : R < N) (z : Site n') (Ub : Conf n' G) (s : ℝ) (hs0 : 0 ≤ s)
    (h12 : ∀ a b c, a < R → b < R → c ≤ R → Lg.dist1 (hol Ub (Cube7.csite z (a, b, c)) 0) ≤ s)
    (h13 : ∀ a b c, a < R → b ≤ R → c < R → Lg.dist1 (hol Ub (Cube7.csite z (a, b, c)) 1) ≤ s)
    (h23 : ∀ a b c, a ≤ R → b < R → c < R → Lg.dist1 (hol Ub (Cube7.csite z (a, b, c)) 2) ≤ s)
    (hs1 : Real.pi * Lg.ρ / 2 * ((36 * ((R : ℝ) + 1) ^ 3 + 1) * (2 * R * R * s)) ≤ 1 / 400) :
    ∑ z' : Site n', ∑ I : Fin 3,
        ‖Ext.L0 Lg (1 : Conf n' G)
          (vfld Lg g (gact (pathU (n := n) N (Bc n N R z Ub)) (Bc n N R z Ub))) z' I‖ ^ 2 ≤
      (72 * ((R : ℝ) + 1) ^ 3) *
          (g⁻¹ * (Real.pi * Lg.ρ / 2) * (8 * R * R * s) +
            g⁻¹ * (E.C * (4 * (Real.pi * Lg.ρ / 2 * ((36 * ((R : ℝ) + 1) ^ 3 + 1) * (2 * R * R * s)))) ^ 2)) ^ 2 +
        (864 * ((R : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3) *
          (g⁻¹ * (E.C * (4 * (Real.pi * Lg.ρ / 2 * ((36 * ((R : ℝ) + 1) ^ 3 + 1) * (2 * R * R * s)))) ^ 2)) ^ 2 := by
  obtain ⟨_, _, hS3, hS4, hP5, hP6, hH7⟩ := K1b Lg E N hN h R hR z Ub s hs0 h12 h13 h23
  set B := Bc n N R z Ub with hB
  set S := Qfin R z ∪ carrF (n := n) N R z with hSdef
  set κ0 := Real.pi * Lg.ρ / 2 with hκ0
  set s1 := (36 * ((R : ℝ) + 1) ^ 3 + 1) * (2 * R * R * s) with hs1def
  have hd0 : 0 ≤ 2 * (R : ℝ) * R * s := by positivity
  have hBd : ∀ l, Lg.dist1 (B l) ≤ 2 * R * R * s := by
    obtain ⟨_, h2, _⟩ := K1b Lg E N hN h R hR z Ub s hs0 h12 h13 h23
    exact h2
  have hSc : ((6 * S.card + 1 : ℕ) : ℝ) ≤ 36 * ((R : ℝ) + 1) ^ 3 + 1 := by
    have : (S.card : ℝ) ≤ 6 * ((R : ℝ) + 1) ^ 3 := by exact_mod_cast hS4
    push_cast; linarith
  have hb : ∀ l, Lg.dist1 (gact (pathU (n := n) N B) B l) ≤ s1 := by
    intro l
    have := bhat_dist Lg E N hN h hn B (2 * R * R * s) hd0 hBd S hS3 l
    refine this.trans ?_
    push_cast at this hSc ⊢
    exact mul_le_mul_of_nonneg_right (by push_cast at hSc; linarith) hd0
  have hκ1 : 0 ≤ κ0 := by rw [hκ0]; positivity
  set bh := gact (pathU (n := n) N B) B with hbh
  set a := g⁻¹ * κ0 * (8 * R * R * s) with ha
  set e := g⁻¹ * (E.C * (4 * (κ0 * s1)) ^ 2) with he
  have hC0 : 0 ≤ E.C := le_trans (by norm_num) E.C_ge
  have hg' : 0 ≤ g⁻¹ := inv_nonneg.2 hg.le
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have key : ∀ z' I, g * ‖Ext.L0 Lg (1 : Conf n' G) (vfld Lg g bh) z' I‖ ≤
      κ0 * Lg.dist1 (hol B z' I) + E.C * (4 * (κ0 * s1)) ^ 2 := by
    intro z' I
    have := L0_plaq Lg E E3 hρ g hg bh s1 hb hs1 z' I
    rw [hol_gact_dist] at this
    exact this
  have conv : ∀ z' I (c : ℝ), g * ‖Ext.L0 Lg (1 : Conf n' G) (vfld Lg g bh) z' I‖ ≤ g * c →
      ‖Ext.L0 Lg (1 : Conf n' G) (vfld Lg g bh) z' I‖ ≤ c := fun z' I c hc => le_of_mul_le_mul_left hc hg
  have hgi : ∀ x : ℝ, g⁻¹ * x * g = x := fun x => by field_simp
  have h := sum_sq_three (PsetK (n := n) N R z) (Ysup (n := n) N S)
    (fun z' I => ‖Ext.L0 Lg (1 : Conf n' G) (vfld Lg g bh) z' I‖) a e ha0 he0 (fun _ _ => norm_nonneg _)
    (by
      intro z' I _
      refine conv z' I _ ?_
      have k := key z' I
      have k2 := hH7 z' I
      have : g * (a + e) = κ0 * (8 * R * R * s) + E.C * (4 * (κ0 * s1)) ^ 2 := by
        rw [ha, he]; field_simp
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left k2 hκ1])
    (by
      intro z' I hp _
      refine conv z' I _ ?_
      have k := key z' I
      rw [hP5 z' I hp, Lg.dist1_one, mul_zero, zero_add] at k
      have : g * e = E.C * (4 * (κ0 * s1)) ^ 2 := by rw [he]; field_simp
      rw [this]; exact k)
    (by
      intro z' I hp hy
      exact L0_zero_norm Lg g bh z' I (fun l hl => bhat_four N hN h hn B S hS3 z' I hy l hl))
  refine h.trans ?_
  have c1 : ((PsetK (n := n) N R z).card : ℝ) ≤ 72 * ((R : ℝ) + 1) ^ 3 := by exact_mod_cast hP6
  have c2 : ((Ysup (n := n) N S).card : ℝ) ≤ 864 * ((R : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3 := by
    have := card_Ysup (n := n) N S
    have h3 : (S.card : ℝ) ≤ 6 * ((R : ℝ) + 1) ^ 3 := by exact_mod_cast hS4
    have h4 : ((Ysup (n := n) N S).card : ℝ) ≤ 144 * S.card * (N : ℝ) ^ 3 := by exact_mod_cast this
    have hN3 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
    calc ((Ysup (n := n) N S).card : ℝ) ≤ 144 * S.card * (N : ℝ) ^ 3 := h4
      _ ≤ 144 * (6 * ((R : ℝ) + 1) ^ 3) * (N : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) hN3
      _ = 864 * ((R : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3 := by ring
  have s1 := sq_nonneg (a + e)
  have s2 := sq_nonneg e
  exact add_le_add (mul_le_mul_of_nonneg_right c1 s1) (mul_le_mul_of_nonneg_right c2 s2)

end Blk
end Lat3
end UVLean
