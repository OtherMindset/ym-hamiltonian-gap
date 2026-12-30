/- Reply 22, A5, part 5: `Φ(U(x,V)) = ½Q + Σ r_z + Σ log j`. No `sorry`. -/
import LongTable.S10i4

open Finset MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Ext

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

open Classical in
theorem Phi_Uxv {R : ℕ} (κ : ℝ) (N : ℕ) (jf : Lg.𝔤 → ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (hm : KernelOK κ R m) (ω : (CubeLink R → G) → ℝ) (g : ℝ) (v : Conf n G) (x : Link n → Lg.𝔤) :
    Phi Lg g m ω (Uxv Lg g v x) =
      (1 / 2) * Qf Lg R m g v x + ∑ z : Site n, rz Lg N jf m ω g v x z +
        ∑ z : Site n, ∑ μ : Fin 3, (if Blk.isFree N (z, μ) then Real.log (jf (g • x (z, μ))) else 0) := by
  have hfin : ∀ (U : Conf n G) z I J, ∑ᶠ d : Fin 3 → ℤ, m I J d * inner ℝ (Fch Lg U z I)
        (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) =
      ∑ d ∈ Bx R, m I J d * inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) := by
    intro U z I J
    refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
    rw [Function.mem_support] at hd
    have : m I J d ≠ 0 := left_ne_zero_of_mul hd
    by_contra hc
    exact this (Cov.kernel_support_bx hm I J d hc)
  unfold Phi
  simp only [hfin]
  unfold Qf Cov.qT
  simp only [rz, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

end Ext
end Lat3
end UVLean
