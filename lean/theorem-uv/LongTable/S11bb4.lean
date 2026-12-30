/- Reply 28 (B3 lift), step 4: elementary estimates for `L⁰`: the `ℓ²` norm of `L⁰_1 D`, the
neighbourhood hypothesis of `S1_L0_diff` from a goodness hypothesis on a support, `ℓ² ≤ ℓ¹`. No `sorry`. -/
import LongTable.S11bb3

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem sum_link_ge (ν : Fin 3) (f : Link n' → ℝ) (hf : ∀ l, 0 ≤ f l) :
    ∑ z : Site n', f (z, ν) ≤ ∑ l : Link n', f l := by
  rw [show (∑ l : Link n', f l) = ∑ z : Site n', ∑ μ : Fin 3, f (z, μ) from Fintype.sum_prod_type _]
  exact Finset.sum_le_sum fun z _ =>
    Finset.single_le_sum (f := fun μ => f (z, μ)) (fun μ _ => hf _) (Finset.mem_univ ν)

theorem sq4_le (a b c d : ℝ) : (a + b - c - d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a + d), sq_nonneg (b + c), sq_nonneg (b + d),
    sq_nonneg (c - d)]

theorem L0_one_l2 (D : Link n' → Lg.𝔤) :
    ∑ z : Site n', ∑ I : Fin 3, ‖Ext.L0 Lg (1 : Conf n' G) D z I‖ ^ 2 ≤ 48 * ∑ l : Link n', ‖D l‖ ^ 2 := by
  have hnn : ∀ l : Link n', 0 ≤ ‖D l‖ ^ 2 := fun l => sq_nonneg _
  have hpt : ∀ z I, ‖Ext.L0 Lg (1 : Conf n' G) D z I‖ ^ 2 ≤
      4 * (‖D (z, (planeDirs I).1)‖ ^ 2 + ‖D (shift (planeDirs I).1 z, (planeDirs I).2)‖ ^ 2 +
        ‖D (shift (planeDirs I).2 z, (planeDirs I).1)‖ ^ 2 + ‖D (z, (planeDirs I).2)‖ ^ 2) := by
    intro z I
    rw [Ext.L0_one]
    have h1 := norm_sub_le (D (z, (planeDirs I).1) + D (shift (planeDirs I).1 z, (planeDirs I).2) -
      D (shift (planeDirs I).2 z, (planeDirs I).1)) (D (z, (planeDirs I).2))
    have h2 := norm_sub_le (D (z, (planeDirs I).1) + D (shift (planeDirs I).1 z, (planeDirs I).2))
      (D (shift (planeDirs I).2 z, (planeDirs I).1))
    have h3 := norm_add_le (D (z, (planeDirs I).1)) (D (shift (planeDirs I).1 z, (planeDirs I).2))
    have hs : ‖D (z, (planeDirs I).1) + D (shift (planeDirs I).1 z, (planeDirs I).2) -
        D (shift (planeDirs I).2 z, (planeDirs I).1) - D (z, (planeDirs I).2)‖ ≤
        ‖D (z, (planeDirs I).1)‖ + ‖D (shift (planeDirs I).1 z, (planeDirs I).2)‖ +
        ‖D (shift (planeDirs I).2 z, (planeDirs I).1)‖ + ‖D (z, (planeDirs I).2)‖ := by linarith
    have h0 := norm_nonneg (D (z, (planeDirs I).1) + D (shift (planeDirs I).1 z, (planeDirs I).2) -
        D (shift (planeDirs I).2 z, (planeDirs I).1) - D (z, (planeDirs I).2))
    calc _ ≤ (‖D (z, (planeDirs I).1)‖ + ‖D (shift (planeDirs I).1 z, (planeDirs I).2)‖ +
        ‖D (shift (planeDirs I).2 z, (planeDirs I).1)‖ + ‖D (z, (planeDirs I).2)‖) ^ 2 :=
          pow_le_pow_left₀ h0 hs 2
      _ ≤ _ := by
          have := sq4_le ‖D (z, (planeDirs I).1)‖ ‖D (shift (planeDirs I).1 z, (planeDirs I).2)‖
            (-‖D (shift (planeDirs I).2 z, (planeDirs I).1)‖) (-‖D (z, (planeDirs I).2)‖)
          nlinarith [this]
  calc ∑ z : Site n', ∑ I : Fin 3, ‖Ext.L0 Lg (1 : Conf n' G) D z I‖ ^ 2
      ≤ ∑ z : Site n', ∑ I : Fin 3, 4 * (‖D (z, (planeDirs I).1)‖ ^ 2 + ‖D (shift (planeDirs I).1 z, (planeDirs I).2)‖ ^ 2 +
        ‖D (shift (planeDirs I).2 z, (planeDirs I).1)‖ ^ 2 + ‖D (z, (planeDirs I).2)‖ ^ 2) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun I _ => hpt z I
    _ = 4 * ∑ I : Fin 3, (∑ z : Site n', ‖D (z, (planeDirs I).1)‖ ^ 2 +
          ∑ z : Site n', ‖D (shift (planeDirs I).1 z, (planeDirs I).2)‖ ^ 2 +
          ∑ z : Site n', ‖D (shift (planeDirs I).2 z, (planeDirs I).1)‖ ^ 2 +
          ∑ z : Site n', ‖D (z, (planeDirs I).2)‖ ^ 2) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 4 * ∑ I : Fin 3, (4 * ∑ l : Link n', ‖D l‖ ^ 2) := by
        gcongr with I _
        have e1 := sum_link_ge (n' := n') ((planeDirs I).1) (fun l => ‖D l‖ ^ 2) hnn
        have e2 := sum_link_ge (n' := n') ((planeDirs I).2) (fun l => ‖D l‖ ^ 2) hnn
        have s1 : ∑ z : Site n', ‖D (shift (planeDirs I).1 z, (planeDirs I).2)‖ ^ 2 =
            ∑ z : Site n', ‖D (z, (planeDirs I).2)‖ ^ 2 :=
          Ext.sum_shift (planeDirs I).1 (fun z => ‖D (z, (planeDirs I).2)‖ ^ 2)
        have s2 : ∑ z : Site n', ‖D (shift (planeDirs I).2 z, (planeDirs I).1)‖ ^ 2 =
            ∑ z : Site n', ‖D (z, (planeDirs I).1)‖ ^ 2 :=
          Ext.sum_shift (planeDirs I).2 (fun z => ‖D (z, (planeDirs I).1)‖ ^ 2)
        rw [s1, s2]
        linarith
    _ = 48 * ∑ l : Link n', ‖D l‖ ^ 2 := by
        simp [Finset.sum_const]; ring

theorem hv_of_good (Sup : Finset (Link n')) (U : Conf n' G) (R : ℕ) (t : ℝ)
    (hgood : ∀ l ∈ Sup, ∀ e ∈ Bx (R + 1), ∀ ν, Lg.dist1 (U (l.1 + dsp n' e, ν)) ≤ t)
    (x : Link n' → Lg.𝔤) (hx : ∀ l, l ∉ Sup → x l = 0) :
    ∀ z μ ν, x (shift μ z, ν) ≠ 0 → Lg.dist1 (U (z, μ)) ≤ t := by
  intro z μ ν h
  obtain ⟨l, hl, δ, hδ, hz⟩ := Ext.v_loc Lg x z μ ν h
  have hlS : l ∈ Sup := by
    by_contra hn; exact hl (hx l hn)
  have hδm : δ ∈ Bx (R + 1) := by
    rw [mem_Bx]; intro i; have := hδ i; push_cast; omega
  have := hgood l hlS δ hδm μ
  rw [hz]; exact this

theorem l2_le_l1 (Δ : Site n' → Fin 3 → Lg.𝔤) :
    ∑ z : Site n', ∑ I : Fin 3, ‖Δ z I‖ ^ 2 ≤ (Ext.S1 Lg Δ) ^ 2 := by
  have hS : ∀ z I, ‖Δ z I‖ ≤ Ext.S1 Lg Δ := fun z I => Ext.le_S1 Lg Δ z I
  have h0 : 0 ≤ Ext.S1 Lg Δ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ∑ z : Site n', ∑ I : Fin 3, ‖Δ z I‖ ^ 2
      ≤ ∑ z : Site n', ∑ I : Fin 3, ‖Δ z I‖ * Ext.S1 Lg Δ :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun I _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_left (hS z I) (norm_nonneg _)
    _ = (∑ z : Site n', ∑ I : Fin 3, ‖Δ z I‖) * Ext.S1 Lg Δ := by
        simp only [← Finset.sum_mul]
    _ = (Ext.S1 Lg Δ) ^ 2 := by rw [sq]; rfl

end Blk
end Lat3
end UVLean
