/- Reply 25, C4 (lattice side, part 1): the form `s = Σ_c a_c` on `𝔤^{Free}` is a positive definite quadratic
form in the sense of `UVLean.Gauss.PD`. Coercivity `Σ‖x‖² ≤ Cz · Hb x x` is a visible hypothesis (it is
`Hb_coer_quant`). No `sorry`. -/
import LongTable.S11u7
import LongTable.S11t2

open scoped Classical
open MeasureTheory Module

namespace UVLean
namespace Gauss

theorem cont_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Continuous (fun x => B x x) := by
  let B1 : E →ₗ[ℝ] (E →L[ℝ] ℝ) := (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ B
  let B2 : E →L[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap B1
  have h := B2.continuous₂
  have h2 : Continuous (fun x : E => (B2 x) x) := h.comp (continuous_id.prodMk continuous_id)
  exact h2

end Gauss

namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

/-- `Hb` as a bilinear map -/
noncomputable def HbB : (Link n' → Lg.𝔤) →ₗ[ℝ] (Link n' → Lg.𝔤) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => Ext.Hb Lg R m U x y)
    (fun x x' y => Ext.Hb_add_left Lg R m U x x' y) (fun c x y => Ext.Hb_smul_left Lg R m U c x y)
    (fun x y y' => Ext.Hb_add_right Lg R m U x y y') (fun c x y => Ext.Hb_smul_right Lg R m U c x y)

theorem cont_Hb_lin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] (Link n' → Lg.𝔤)) : Continuous (fun x => Ext.Hb Lg R m U (L x) (L x)) :=
  Gauss.cont_diag ((HbB Lg R m U).compl₁₂ L L)

variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)

/-- `s(ζ) = Σ_c a_c(ζ_c)` -/
noncomputable def sForm (ζ : Fr N n' → Lg.𝔤) : ℝ :=
  ∑ c, Ext.Hb Lg R m U (Ec Lg R m U N lab r c (extZ Lg N ζ)) (Ec Lg R m U N lab r c (extZ Lg N ζ))

include hcoer

theorem sForm_cont : Continuous (sForm Lg R m U N lab r) := by
  unfold sForm
  refine continuous_finset_sum _ fun c _ => ?_
  exact cont_Hb_lin Lg R m U ((EcL Lg R m U N lab r hcoer c).comp (extZ Lg N))

theorem sForm_hom (a : ℝ) (ζ : Fr N n' → Lg.𝔤) :
    sForm Lg R m U N lab r (a • ζ) = a ^ 2 * sForm Lg R m U N lab r ζ := by
  unfold sForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : extZ Lg N (a • ζ) = a • extZ Lg N ζ := map_smul _ _ _
  rw [h1, Ec_smul Lg R m U N lab r hcoer, Ext.Hb_smul_left, Ext.Hb_smul_right]; ring

theorem sForm_nonneg (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y) (ζ : Fr N n' → Lg.𝔤) :
    0 ≤ sForm Lg R m U N lab r ζ :=
  Finset.sum_nonneg fun c _ => hP _


theorem sForm_low (hN : 0 < N) (hd : ∀ i, N ∣ n' i) {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x) (ζ : Fr N n' → Lg.𝔤) :
    ‖ζ‖ ^ 2 ≤ Cz * sForm Lg R m U N lab r ζ := by
  have hS : ∀ c, ∑ l, ‖Ec Lg R m U N lab r c (extZ Lg N ζ) l‖ ^ 2 ≤
      Cz * Ext.Hb Lg R m U (Ec Lg R m U N lab r c (extZ Lg N ζ)) (Ec Lg R m U N lab r c (extZ Lg N ζ)) :=
    fun c => hCoer _ fun l hl => Ec_nonfree Lg R m U N lab r hcoer c _ l hl
  have hpt : ∀ f : Fr N n', ‖ζ f‖ ^ 2 ≤ Cz * sForm Lg R m U N lab r ζ := by
    intro f
    set c := ownerOf N lab hN hd f with hc
    have ho := ownerOf_own N lab hN hd f
    have h1 : Ec Lg R m U N lab r c (extZ Lg N ζ) f.1 = ζ f := by
      rw [Ec_own Lg R m U N lab r c (hcoer c) _ f.1 ho]
      simp [extZ, f.2]
    have h2 : ‖ζ f‖ ^ 2 ≤ ∑ l, ‖Ec Lg R m U N lab r c (extZ Lg N ζ) l‖ ^ 2 := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun l => ‖Ec Lg R m U N lab r c (extZ Lg N ζ) l‖ ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ f.1)
    have h3 : Cz * Ext.Hb Lg R m U (Ec Lg R m U N lab r c (extZ Lg N ζ)) (Ec Lg R m U N lab r c (extZ Lg N ζ)) ≤
        Cz * sForm Lg R m U N lab r ζ := by
      refine mul_le_mul_of_nonneg_left ?_ hCz.le
      exact Finset.single_le_sum (f := fun c => Ext.Hb Lg R m U (Ec Lg R m U N lab r c (extZ Lg N ζ))
        (Ec Lg R m U N lab r c (extZ Lg N ζ))) (fun c _ => hP _) (Finset.mem_univ c)
    exact h2.trans ((hS c).trans h3)
  have hnn : 0 ≤ Cz * sForm Lg R m U N lab r ζ := mul_nonneg hCz.le (sForm_nonneg Lg R m U N lab r hcoer hP ζ)
  have : ‖ζ‖ ≤ Real.sqrt (Cz * sForm Lg R m U N lab r ζ) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun f => ?_
    exact Real.le_sqrt_of_sq_le (hpt f)
  calc ‖ζ‖ ^ 2 ≤ Real.sqrt (Cz * sForm Lg R m U N lab r ζ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := Real.sq_sqrt hnn

end Blk
end Lat3
end UVLean
