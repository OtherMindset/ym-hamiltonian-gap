/- Reply 25, C4: dependence of `log Z_c` on `V`. No `sorry`.
If `(1-δ)H₁ ≤ H₂ ≤ (1-δ)⁻¹H₁` on the vectors `ownVec c ζ + y`, `y ∈ 𝓧_{S_c}`, then
`|log Z_c(U₂) - log Z_c(U₁)| ≤ (d_c/2)|log(1-δ)|`, `d_c = dim 𝔤^{own(c)}`. -/
import LongTable.S11u10

open scoped Classical
open MeasureTheory Module

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

/-- `extF` as a linear map -/
noncomputable def extFL (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (c : Cube.CS n' N) :
    ({f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤) →ₗ[ℝ] (Fr N n' → Lg.𝔤) where
  toFun := extF Lg N lab hN hd hlab c
  map_add' a b := by funext f; by_cases h : ownerOf N lab hN hd f = c <;> simp [extF, h]
  map_smul' k a := by funext f; by_cases h : ownerOf N lab hN hd f = c <;> simp [extF, h]

variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)

include hcoer

/-- `ξ ↦ E_c ext ξ` as a linear map -/
noncomputable def aLin (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (c : Cube.CS n' N) :
    ({f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤) →ₗ[ℝ] (Link n' → Lg.𝔤) :=
  (EcL Lg R m U N lab r hcoer c).comp ((extZ Lg N).comp (extFL Lg N lab hN hd hlab c))

theorem aBlock_eq (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (c : Cube.CS n' N)
    (ξ : {f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤) :
    aBlock Lg R m U N lab r hN hd hlab c ξ =
      Ext.Hb Lg R m U (aLin Lg R m U N lab r hcoer hN hd hlab c ξ) (aLin Lg R m U N lab r hcoer hN hd hlab c ξ) := rfl

theorem aBlock_PD (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (c : Cube.CS n' N)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x) :
    Gauss.PD (aBlock Lg R m U N lab r hN hd hlab c) := by
  refine ⟨?_, ?_, ⟨1 / Cz, by positivity, fun ξ => ?_⟩⟩
  · have : aBlock Lg R m U N lab r hN hd hlab c = fun ξ =>
        Ext.Hb Lg R m U (aLin Lg R m U N lab r hcoer hN hd hlab c ξ) (aLin Lg R m U N lab r hcoer hN hd hlab c ξ) :=
      funext (aBlock_eq Lg R m U N lab r hcoer hN hd hlab c)
    rw [this]
    exact cont_Hb_lin Lg R m U _
  · intro k ξ
    simp_rw [aBlock_eq Lg R m U N lab r hcoer hN hd hlab c]
    rw [map_smul, Ext.Hb_smul_left, Ext.Hb_smul_right]; ring
  · have hx := hCoer (aLin Lg R m U N lab r hcoer hN hd hlab c ξ) (fun l hl => by
      simp [aLin, EcL, Ec_nonfree Lg R m U N lab r hcoer c _ l hl])
    have hpt : ∀ f : {f : Fr N n' // ownerOf N lab hN hd f = c}, ‖ξ f‖ ^ 2 ≤
        Cz * aBlock Lg R m U N lab r hN hd hlab c ξ := by
      intro f
      have ho : Own N lab c f.1.1 := by
        have := ownerOf_own N lab hN hd f.1; rwa [f.2] at this
      have h1 : aLin Lg R m U N lab r hcoer hN hd hlab c ξ f.1.1 = ξ f := by
        simp only [aLin, LinearMap.comp_apply, EcL, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Ec_own Lg R m U N lab r c (hcoer c) _ f.1.1 ho]
        simp [extZ, extFL, extF, f.1.2, f.2]
      have h2 : ‖ξ f‖ ^ 2 ≤ ∑ l, ‖aLin Lg R m U N lab r hcoer hN hd hlab c ξ l‖ ^ 2 := by
        rw [← h1]
        exact Finset.single_le_sum (f := fun l => ‖aLin Lg R m U N lab r hcoer hN hd hlab c ξ l‖ ^ 2)
          (fun l _ => sq_nonneg _) (Finset.mem_univ f.1.1)
      exact h2.trans hx
    have hnn : 0 ≤ Cz * aBlock Lg R m U N lab r hN hd hlab c ξ := by
      rw [aBlock_eq Lg R m U N lab r hcoer hN hd hlab c]; exact mul_nonneg hCz.le (hP _)
    have : ‖ξ‖ ≤ Real.sqrt (Cz * aBlock Lg R m U N lab r hN hd hlab c ξ) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun f => Real.le_sqrt_of_sq_le (hpt f)
    have h3 : ‖ξ‖ ^ 2 ≤ Cz * aBlock Lg R m U N lab r hN hd hlab c ξ :=
      calc ‖ξ‖ ^ 2 ≤ Real.sqrt (Cz * aBlock Lg R m U N lab r hN hd hlab c ξ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = _ := Real.sq_sqrt hnn
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hCz]; linarith

end Blk
end Lat3
end UVLean
