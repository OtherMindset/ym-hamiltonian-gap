/- Reply 25, C4: `|log Z_c(U₂) - log Z_c(U₁)| ≤ (d_c/2)|log(1-δ)|`. No `sorry`. -/
import LongTable.S11u11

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
  (lab : Cube.CS n' N → ℝ) (r : ℕ) (c : Cube.CS n' N)

/-- `a_c(ζ)` is the minimum of `Hb` over `ζ + 𝓧_{S_c}` -/
theorem Ec_min (hcoer : ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
    (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y) (ζ y : Link n' → Lg.𝔤) (hy : XSL Lg N (Sc N lab r c) y) :
    Ext.Hb Lg R m U (Ec Lg R m U N lab r c ζ) (Ec Lg R m U N lab r c ζ) ≤
      Ext.Hb Lg R m U (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y) := by
  have hst := Ec_stat Lg R m U N lab r c hcoer ζ
  set y0 := Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ with hy0
  have hE : Ec Lg R m U N lab r c ζ = ownVec Lg N lab c ζ + y0 := by rw [hy0]; abel
  have hw : XSL Lg N (Sc N lab r c) (y - y0) := by
    have h1 : y ∈ XSsub Lg N (Sc N lab r c) := hy
    have h2 : y0 ∈ XSsub Lg N (Sc N lab r c) := hst.1
    exact (XSsub Lg N (Sc N lab r c)).sub_mem h1 h2
  have h0 := hst.2 (y - y0) hw
  have hx : ownVec Lg N lab c ζ + y = Ec Lg R m U N lab r c ζ + (y - y0) := by rw [hE]; abel
  have h0' : Ext.Hb Lg R m U (Ec Lg R m U N lab r c ζ) (y - y0) = 0 := by rw [hE]; exact h0
  rw [hx, Ext.Hb_add_left, Ext.Hb_add_right, Ext.Hb_add_right, h0',
    Ext.Hb_symm Lg R m U (y - y0) (Ec Lg R m U N lab r c ζ), h0']
  nlinarith [hP (y - y0)]


variable (U₁ U₂ : Conf n' G)

theorem a_cmp {δ : ℝ} (hδ1 : δ < 1)
    (hc1 : ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₁ y y)
    (hc2 : ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₂ y y)
    (hP1 : ∀ y, 0 ≤ Ext.Hb Lg R m U₁ y y) (hP2 : ∀ y, 0 ≤ Ext.Hb Lg R m U₂ y y)
    (hcmp : ∀ ζ y, XSL Lg N (Sc N lab r c) y →
      (1 - δ) * Ext.Hb Lg R m U₁ (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y) ≤
        Ext.Hb Lg R m U₂ (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y) ∧
      Ext.Hb Lg R m U₂ (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y) ≤
        (1 - δ)⁻¹ * Ext.Hb Lg R m U₁ (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y))
    (ζ : Link n' → Lg.𝔤) :
    (1 - δ) * Ext.Hb Lg R m U₁ (Ec Lg R m U₁ N lab r c ζ) (Ec Lg R m U₁ N lab r c ζ) ≤
        Ext.Hb Lg R m U₂ (Ec Lg R m U₂ N lab r c ζ) (Ec Lg R m U₂ N lab r c ζ) ∧
      Ext.Hb Lg R m U₂ (Ec Lg R m U₂ N lab r c ζ) (Ec Lg R m U₂ N lab r c ζ) ≤
        (1 - δ)⁻¹ * Ext.Hb Lg R m U₁ (Ec Lg R m U₁ N lab r c ζ) (Ec Lg R m U₁ N lab r c ζ) := by
  have h0 : 0 < 1 - δ := by linarith
  have e1 := Ec_stat Lg R m U₁ N lab r c hc1 ζ
  have e2 := Ec_stat Lg R m U₂ N lab r c hc2 ζ
  have hE1 : Ec Lg R m U₁ N lab r c ζ = ownVec Lg N lab c ζ + (Ec Lg R m U₁ N lab r c ζ - ownVec Lg N lab c ζ) := by abel
  have hE2 : Ec Lg R m U₂ N lab r c ζ = ownVec Lg N lab c ζ + (Ec Lg R m U₂ N lab r c ζ - ownVec Lg N lab c ζ) := by abel
  constructor
  · -- `(1-δ) a₁ ≤ a₂`: compare `a₁ ≤ H₁(E₂ζ)` with `H₁ ≤ (1-δ)⁻¹ H₂`
    have h1 := Ec_min Lg R m U₁ N lab r c hc1 hP1 ζ _ e2.1
    have h2 := (hcmp ζ _ e2.1).1
    rw [← hE2] at h1 h2
    have : Ext.Hb Lg R m U₁ (Ec Lg R m U₂ N lab r c ζ) (Ec Lg R m U₂ N lab r c ζ) * (1 - δ) ≤
        Ext.Hb Lg R m U₂ (Ec Lg R m U₂ N lab r c ζ) (Ec Lg R m U₂ N lab r c ζ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]
  · have h1 := Ec_min Lg R m U₂ N lab r c hc2 hP2 ζ _ e1.1
    have h2 := (hcmp ζ _ e1.1).2
    rw [← hE1] at h1 h2
    exact h1.trans h2


theorem logZc_close (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab)
    (hcoer₁ : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₁ y y)
    (hcoer₂ : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₂ y y)
    {Cz : ℝ} (hCz : 0 < Cz) (hP1 : ∀ y, 0 ≤ Ext.Hb Lg R m U₁ y y) (hP2 : ∀ y, 0 ≤ Ext.Hb Lg R m U₂ y y)
    (hCoer1 : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U₁ x x)
    (hCoer2 : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U₂ x x)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hcmp : ∀ ζ y, XSL Lg N (Sc N lab r c) y →
      (1 - δ) * Ext.Hb Lg R m U₁ (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y) ≤
        Ext.Hb Lg R m U₂ (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y) ∧
      Ext.Hb Lg R m U₂ (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y) ≤
        (1 - δ)⁻¹ * Ext.Hb Lg R m U₁ (ownVec Lg N lab c ζ + y) (ownVec Lg N lab c ζ + y)) :
    |Real.log (Gauss.Zg (Measure.pi fun _ : {f : Fr N n' // ownerOf N lab hN hd f = c} => (volume : Measure Lg.𝔤))
          (aBlock Lg R m U₂ N lab r hN hd hlab c)) -
      Real.log (Gauss.Zg (Measure.pi fun _ : {f : Fr N n' // ownerOf N lab hN hd f = c} => (volume : Measure Lg.𝔤))
          (aBlock Lg R m U₁ N lab r hN hd hlab c))| ≤
      (Module.finrank ℝ ({f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤) : ℝ) / 2 * |Real.log (1 - δ)| := by
  have hp1 := aBlock_PD Lg R m U₁ N lab r hcoer₁ hN hd hlab c hCz hP1 hCoer1
  have hp2 := aBlock_PD Lg R m U₂ N lab r hcoer₂ hN hd hlab c hCz hP2 hCoer2
  refine Gauss.logZ_close _ hp1 hp2 hδ0 hδ1 (fun ξ => ?_) (fun ξ => ?_)
  · exact (a_cmp Lg R m N lab r c U₁ U₂ hδ1 (hcoer₁ c) (hcoer₂ c) hP1 hP2 hcmp
      (extZ Lg N (extF Lg N lab hN hd hlab c ξ))).1
  · exact (a_cmp Lg R m N lab r c U₁ U₂ hδ1 (hcoer₁ c) (hcoer₂ c) hP1 hP2 hcmp
      (extZ Lg N (extF Lg N lab hN hd hlab c ξ))).2

end Blk
end Lat3
end UVLean
