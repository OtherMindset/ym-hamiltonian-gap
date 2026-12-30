/- Reply 25, C4 for the lattice: `∫ e^{-Φ₀-J(y)-½Q(y)} F(y) dy = e^{-Φ₀} Z E_γ[F∘𝔅] e^ε`. No `sorry`.
Visible hypotheses: `hP` (`Hb ≥ 0`, `Hb_bounds`), `hCoer` (`Hb_coer_quant`), `hC3` (`C3_full`), `hlab`. -/
import LongTable.S11u8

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
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)

include hcoer

theorem sForm_PD (hN : 0 < N) (hd : ∀ i, N ∣ n' i) {Cz : ℝ} (hCz : 0 < Cz)
    (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x) :
    Gauss.PD (sForm Lg R m U N lab r) :=
  ⟨sForm_cont Lg R m U N lab r hcoer, fun c x => by simpa using sForm_hom Lg R m U N lab r hcoer c x,
    ⟨1 / Cz, by positivity, fun x => by
      have := sForm_low Lg R m U N lab r hcoer hN hd hCz hP hCoer x
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hCz]; linarith⟩⟩

set_option maxHeartbeats 800000 in
theorem C4_lat (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    {δ0 : ℝ} (hδ0 : 0 ≤ δ0)
    (hC3 : ∀ ζ : Fr N n' → Lg.𝔤,
      |Ext.Hb Lg R m U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) -
        sForm Lg R m U N lab r ζ| ≤ δ0 * sForm Lg R m U N lab r ζ)
    (J : (Fr N n' → Lg.𝔤) →ₗ[ℝ] ℝ) {j2 : ℝ} (hj2 : 0 ≤ j2)
    (hJ : ∀ y : Fr N n' → Lg.𝔤, (J y) ^ 2 ≤ j2 * ∑ l, ‖extZ Lg N y l‖ ^ 2)
    {F : (Fr N n' → Lg.𝔤) → ℝ} (hFm : Measurable F) {Φ0 Λ T : ℝ}
    (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hF : ∀ x, Real.exp (-Λ) ≤ F x ∧ F x ≤ Real.exp Λ)
    (hδ : Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2 ≤ 1 / 8)
    (hη : (Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * Λ + 1 - T / 8) ≤ 1 / 2) :
    ∃ ε : ℝ, |ε| ≤ (Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2) * (1 + T) +
        2 * ((Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * Λ + 1 - T / 8)) ∧
      ∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) * F y =
        Real.exp (-Φ0) * Gauss.Zg MeasureTheory.volume (sForm Lg R m U N lab r) *
          Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r)
            (fun ζ => F (Bmap Lg R m U N lab r hcoer ζ)) * Real.exp ε := by
  have hPD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  have hdet := det_Bmap Lg R m U N lab r hcoer hN hd hlab
  have hqc : Continuous (fun y : Fr N n' → Lg.𝔤 => Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y)) :=
    cont_Hb_lin Lg R m U (extZ Lg N)
  refine Gauss.C4_quad (MeasureTheory.volume) hPD hqc (Bmap Lg R m U N lab r hcoer) hdet J hFm
    (κ := j2 * Cz * (1 + δ0)) (by positivity) hΛ hδ0 hδ hT hF ?_ ?_ hη
  · intro ζ; exact hC3 ζ
  · intro ζ
    have h1 := hJ (Bmap Lg R m U N lab r hcoer ζ)
    have h2 := hCoer (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) (fun l hl => by simp [extZ, hl])
    have h3 := hC3 ζ
    have h4 : Ext.Hb Lg R m U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ))
        (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) ≤ (1 + δ0) * sForm Lg R m U N lab r ζ := by
      have := (abs_le.1 h3).2; linarith
    calc (J (Bmap Lg R m U N lab r hcoer ζ)) ^ 2 ≤ j2 * ∑ l, ‖extZ Lg N (Bmap Lg R m U N lab r hcoer ζ) l‖ ^ 2 := h1
      _ ≤ j2 * (Cz * ((1 + δ0) * sForm Lg R m U N lab r ζ)) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h4 hCz.le)) hj2
      _ = _ := by ring

end Blk
end Lat3
end UVLean
