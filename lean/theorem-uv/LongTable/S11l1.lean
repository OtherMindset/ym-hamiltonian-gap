/- Reply 24, leftover of job A / B2: the upper bound `Σ‖(L⁰x)‖² ≤ 48 Σ‖x‖²`. No `sorry`. -/
import LongTable.S11k2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

variable {n : Tor} [∀ i, NeZero (n i)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

theorem sum_link_shift (x : Link n → Lg.𝔤) (μ ν : Fin 3) (k : Site n → Site n) (hk : Function.Injective k) :
    ∑ z : Site n, ‖x (k z, μ)‖ ^ 2 ≤ ∑ l : Link n, ‖x l‖ ^ 2 := by
  calc ∑ z : Site n, ‖x (k z, μ)‖ ^ 2 = ∑ l ∈ Finset.univ.image (fun z => (k z, μ)), ‖x l‖ ^ 2 := by
        rw [Finset.sum_image]
        intro a _ b _ h
        exact hk (Prod.mk.inj h).1
    _ ≤ ∑ l : Link n, ‖x l‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)

theorem shift_inj (μ : Fin 3) : Function.Injective (fun z : Site n => shift μ z) := by
  intro a b h
  simpa [shift] using h

theorem L0_sq_le (v : Conf n G) (x : Link n → Lg.𝔤) :
    Cov.sq (Ext.L0 Lg v x) ≤ 48 * ∑ l : Link n, ‖x l‖ ^ 2 := by
  unfold Cov.sq
  have h4 : ∀ a b c d : Lg.𝔤, ‖a + b - c - d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
    intro a b c d
    have := norm_add_le (a + b - c) (-d)
    have h1 : ‖a + b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
      calc ‖a + b - c - d‖ ≤ ‖a + b - c‖ + ‖d‖ := norm_sub_le _ _
        _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d, sq_nonneg (‖a‖ - ‖b‖),
      sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖),
      sq_nonneg (‖c‖ - ‖d‖), norm_nonneg (a + b - c - d)]
  have hpt : ∀ z I, ‖Ext.L0 Lg v x z I‖ ^ 2 ≤ 4 * (‖x (z, (planeDirs I).1)‖ ^ 2 +
      ‖x (shift (planeDirs I).1 z, (planeDirs I).2)‖ ^ 2 + ‖x (shift (planeDirs I).2 z, (planeDirs I).1)‖ ^ 2 +
      ‖x (z, (planeDirs I).2)‖ ^ 2) := by
    intro z I
    unfold Ext.L0
    have := h4 (x (z, (planeDirs I).1)) (Lg.Ad (v (z, (planeDirs I).1)) (x (shift (planeDirs I).1 z, (planeDirs I).2)))
      (Lg.Ad (v (z, (planeDirs I).2)) (x (shift (planeDirs I).2 z, (planeDirs I).1))) (x (z, (planeDirs I).2))
    simpa [LinearIsometryEquiv.norm_map] using this
  have hS : ∑ z : Site n, ∑ I : Fin 3, ‖Ext.L0 Lg v x z I‖ ^ 2 ≤ ∑ z : Site n, ∑ I : Fin 3, 4 * (‖x (z, (planeDirs I).1)‖ ^ 2 +
      ‖x (shift (planeDirs I).1 z, (planeDirs I).2)‖ ^ 2 + ‖x (shift (planeDirs I).2 z, (planeDirs I).1)‖ ^ 2 +
      ‖x (z, (planeDirs I).2)‖ ^ 2) :=
    Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun I _ => hpt z I
  refine hS.trans ?_
  rw [Finset.sum_comm]
  have e : ∀ I : Fin 3, ∑ z : Site n, 4 * (‖x (z, (planeDirs I).1)‖ ^ 2 +
      ‖x (shift (planeDirs I).1 z, (planeDirs I).2)‖ ^ 2 + ‖x (shift (planeDirs I).2 z, (planeDirs I).1)‖ ^ 2 +
      ‖x (z, (planeDirs I).2)‖ ^ 2) ≤ 16 * ∑ l : Link n, ‖x l‖ ^ 2 := by
    intro I
    have a1 := sum_link_shift Lg x (planeDirs I).1 (planeDirs I).1 id Function.injective_id
    have a2 := sum_link_shift Lg x (planeDirs I).2 (planeDirs I).2 id Function.injective_id
    have b1 := sum_link_shift Lg x (planeDirs I).2 (planeDirs I).1 (shift (planeDirs I).1) (shift_inj _)
    have b2 := sum_link_shift Lg x (planeDirs I).1 (planeDirs I).2 (shift (planeDirs I).2) (shift_inj _)
    simp only [id] at a1 a2
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  calc ∑ I : Fin 3, ∑ z : Site n, _ ≤ ∑ I : Fin 3, 16 * ∑ l : Link n, ‖x l‖ ^ 2 := Finset.sum_le_sum fun I _ => e I
    _ = 48 * ∑ l : Link n, ‖x l‖ ^ 2 := by simp; ring

end Blk
end Lat3
end UVLean
