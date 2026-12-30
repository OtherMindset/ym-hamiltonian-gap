/- C5, instantiation (1): the linear functionals `ℓ_{u,k}`, their bound `ℓ² ≤ 2κ·sForm`, the covering of the bad event. No `sorry`. -/
import LongTable.S11x8
import LongTable.S11x5
import LongTable.S10a4

open scoped Classical
open MeasureTheory Module

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 UVLean.Lat3.Cov

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

/-- `A6` in the form needed: `(3/(4κ)) |L⁰x|² ≤ ⟨x, H x⟩`. -/
theorem Hb_lower (E : LieEst Lg) (κ : ℝ) (W : ℕ) (hm : KernelOK κ R m) (hW1 : 1 ≤ W)
    (hW : 24 * κ ^ 2 * R * cR R ≤ W) (hn : ∀ i, W + R + 1 ≤ n' i) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : 6 * R * W * E.C * s ≤ (8 * κ ^ 2 * cR R)⁻¹)
    (hpl : ∀ z I, Lg.dist1 (hol U z I) ≤ s) (x : Link n' → Lg.𝔤) :
    3 / (4 * κ) * sq (Ext.L0 Lg U x) ≤ Ext.Hb Lg R m U x x := by
  have := (Ext.A6_pos Lg R m U E κ W hm hW1 hW hn s hs0 hs hpl (Ext.L0 Lg U x)).1
  unfold Ext.Hb; linarith

variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

/-- the plaquette field `ζ ↦ (L⁰ extZ 𝔅ζ)(z,I)` as a linear map -/
noncomputable def LuB (z : Site n') (I : Fin 3) : (Fr N n' → Lg.𝔤) →ₗ[ℝ] Lg.𝔤 where
  toFun ζ := Ext.L0 Lg U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) z I
  map_add' a b := by
    simp only [map_add, Ext.L0_add, Pi.add_apply]
  map_smul' c a := by
    simp only [map_smul, Ext.L0_smul, Pi.smul_apply, RingHom.id_apply]

/-- the coordinate functional `ℓ_{(z,I,k)} ζ = ⟨b_k, (L⁰ extZ 𝔅ζ)(z,I)⟩` -/
noncomputable def ellu (b : OrthonormalBasis (Fin (finrank ℝ Lg.𝔤)) ℝ Lg.𝔤) (z : Site n') (I : Fin 3)
    (k : Fin (finrank ℝ Lg.𝔤)) : (Fr N n' → Lg.𝔤) →ₗ[ℝ] ℝ :=
  (innerSL ℝ (b k)).toLinearMap.comp (LuB Lg R m U N lab r hcoer z I)

theorem ellu_apply (b : OrthonormalBasis (Fin (finrank ℝ Lg.𝔤)) ℝ Lg.𝔤) (z : Site n') (I : Fin 3)
    (k : Fin (finrank ℝ Lg.𝔤)) (ζ : Fr N n' → Lg.𝔤) :
    ellu Lg R m U N lab r hcoer b z I k ζ =
      inner ℝ (b k) (Ext.L0 Lg U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) z I) := rfl

/-- `ℓ² ≤ 2κ·sForm` -/
theorem ellu_sq (b : OrthonormalBasis (Fin (finrank ℝ Lg.𝔤)) ℝ Lg.𝔤) (z : Site n') (I : Fin 3)
    (k : Fin (finrank ℝ Lg.𝔤)) {κ : ℝ} (hκ : 0 < κ) {δ0 : ℝ} (hδ00 : 0 ≤ δ0) (hδ0 : δ0 ≤ 1 / 2)
    (hA6 : ∀ x : Link n' → Lg.𝔤, 3 / (4 * κ) * sq (Ext.L0 Lg U x) ≤ Ext.Hb Lg R m U x x)
    (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hC3 : ∀ ζ : Fr N n' → Lg.𝔤,
      |Ext.Hb Lg R m U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) -
        sForm Lg R m U N lab r ζ| ≤ δ0 * sForm Lg R m U N lab r ζ) (ζ : Fr N n' → Lg.𝔤) :
    (ellu Lg R m U N lab r hcoer b z I k ζ) ^ 2 ≤ 2 * κ * sForm Lg R m U N lab r ζ := by
  set x := extZ Lg N (Bmap Lg R m U N lab r hcoer ζ) with hx
  set w := Ext.L0 Lg U x z I with hw
  have h1 : (ellu Lg R m U N lab r hcoer b z I k ζ) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [ellu_apply]
    have := abs_real_inner_le_norm (b k) w
    rw [b.norm_eq_one k, one_mul] at this
    exact (sq_le_sq' (by linarith [(abs_le.1 this).1]) (by linarith [(abs_le.1 this).2]))
  have h2 : ‖w‖ ^ 2 ≤ sq (Ext.L0 Lg U x) := by
    unfold Cov.sq
    have a1 : ‖w‖ ^ 2 ≤ ∑ I' : Fin 3, ‖Ext.L0 Lg U x z I'‖ ^ 2 :=
      Finset.single_le_sum (f := fun I' : Fin 3 => ‖Ext.L0 Lg U x z I'‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ I)
    have a2 : ∑ I' : Fin 3, ‖Ext.L0 Lg U x z I'‖ ^ 2 ≤
        ∑ z' : Site n', ∑ I' : Fin 3, ‖Ext.L0 Lg U x z' I'‖ ^ 2 :=
      Finset.single_le_sum (f := fun z' : Site n' => ∑ I' : Fin 3, ‖Ext.L0 Lg U x z' I'‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ z)
    exact a1.trans a2
  have h3 := hA6 x
  have hH := hP x
  have hc := hC3 ζ
  rw [← hx] at hc
  have hsF : 0 ≤ sForm Lg R m U N lab r ζ := by
    by_contra hneg
    push Not at hneg
    have := (abs_le.1 hc).2
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hδ00 hneg.le]
  have hHle : Ext.Hb Lg R m U x x ≤ (1 + δ0) * sForm Lg R m U N lab r ζ := by
    have := (abs_le.1 hc).2; linarith
  have hk : 0 < 3 / (4 * κ) := by positivity
  have h4 : Cov.sq (Ext.L0 Lg U x) ≤ (4 * κ / 3) * Ext.Hb Lg R m U x x := by
    have e : (4 * κ / 3) * (3 / (4 * κ)) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * κ / 3)]
  have h5 : (4 * κ / 3) * Ext.Hb Lg R m U x x ≤ (4 * κ / 3) * ((1 + δ0) * sForm Lg R m U N lab r ζ) :=
    mul_le_mul_of_nonneg_left hHle (by positivity)
  have h6 : (4 * κ / 3) * ((1 + δ0) * sForm Lg R m U N lab r ζ) ≤ 2 * κ * sForm Lg R m U N lab r ζ := by
    have : (1 + δ0) ≤ 3 / 2 := by linarith
    nlinarith [mul_nonneg hκ.le hsF, mul_nonneg hκ.le (mul_nonneg hsF (by linarith : (0:ℝ) ≤ 3 / 2 - (1 + δ0)))]
  linarith

omit hcoer in
/-- covering: if some `‖w_u‖ > p/4` then some coordinate is `≥ s` in absolute value -/
theorem coord_cover (b : OrthonormalBasis (Fin (finrank ℝ Lg.𝔤)) ℝ Lg.𝔤) (w : Lg.𝔤) {p s : ℝ}
    (hs : (finrank ℝ Lg.𝔤 : ℝ) * s ^ 2 ≤ (p / 4) ^ 2) (hp : 0 ≤ p) (hw : p / 4 < ‖w‖) :
    ∃ k, s ≤ |inner ℝ (b k) w| := by
  by_contra hno
  push Not at hno
  have hsum : ‖w‖ ^ 2 = ∑ k, (inner ℝ (b k) w) ^ 2 := by
    have := b.sum_sq_norm_inner_right w
    rw [← this]; simp
  have hlt : ∑ k, (inner ℝ (b k) w) ^ 2 ≤ ∑ _k : Fin (finrank ℝ Lg.𝔤), s ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    have := hno k
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) this.le 2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have : ‖w‖ ^ 2 ≤ (p / 4) ^ 2 := by rw [hsum]; exact hlt.trans hs
  have := abs_le_of_sq_le_sq' this (by positivity)
  linarith [this.2]

end Blk
end Lat3
end UVLean
