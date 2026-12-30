/- C5, passage from the integral to `Eav` (reply 27, C5 "watch"): apply `C4_lat` twice, with `F` and with `F·(1+1_bad)`.
`∫ e^{−…}·1_bad·F ≤ θ ∫ e^{−…}·F`, `θ = e^{2ε̄} − 1 + θ₀ e^{2ε̄}`. No `sorry`. -/
import LongTable.S11x3
import LongTable.S11u9

open scoped Classical
open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem Eav_add {a : E → ℝ} (h : PD a) {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Cf Cg : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hgb : ∀ x, |g x| ≤ Cg) :
    Eav μ a (fun x => f x + g x) = Eav μ a f + Eav μ a g := by
  rw [← gam_integral μ h, ← gam_integral μ h, ← gam_integral μ h]
  haveI := gam_prob μ h
  exact integral_add (Integrable.of_bound hf.aestronglyMeasurable Cf
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hfb x))
    (Integrable.of_bound hg.aestronglyMeasurable Cg
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hgb x))

end Gauss

namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

set_option maxHeartbeats 1600000 in
theorem C5_int (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    {δ0 : ℝ} (hδ0 : 0 ≤ δ0)
    (hC3 : ∀ ζ : Fr N n' → Lg.𝔤,
      |Ext.Hb Lg R m U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) -
        sForm Lg R m U N lab r ζ| ≤ δ0 * sForm Lg R m U N lab r ζ)
    (J : (Fr N n' → Lg.𝔤) →ₗ[ℝ] ℝ) {j2 : ℝ} (hj2 : 0 ≤ j2)
    (hJ : ∀ y : Fr N n' → Lg.𝔤, (J y) ^ 2 ≤ j2 * ∑ l, ‖extZ Lg N y l‖ ^ 2)
    {F bad : (Fr N n' → Lg.𝔤) → ℝ} (hFm : Measurable F) (hbm : Measurable bad)
    (hb0 : ∀ y, 0 ≤ bad y) (hb1 : ∀ y, bad y ≤ 1) {Φ0 Λ T : ℝ}
    (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hF : ∀ x, Real.exp (-Λ) ≤ F x ∧ F x ≤ Real.exp Λ)
    (hδ : Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2 ≤ 1 / 8)
    (hη : (Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * (Λ + Real.log 2) + 1 - T / 8) ≤ 1 / 2)
    {ebar θ0 : ℝ}
    (hebar : (Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2) * (1 + T) +
        2 * ((Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * (Λ + Real.log 2) + 1 - T / 8)) ≤ ebar)
    (hθ0 : 0 ≤ θ0)
    (hbadE : Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r)
        (fun ζ => bad (Bmap Lg R m U N lab r hcoer ζ) * F (Bmap Lg R m U N lab r hcoer ζ)) ≤
      θ0 * Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) (fun ζ => F (Bmap Lg R m U N lab r hcoer ζ))) :
    MeasureTheory.Integrable (fun y => Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) * (bad y * F y)) ∧
    ∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) * (bad y * F y) ≤
      (Real.exp (2 * ebar) - 1 + θ0 * Real.exp (2 * ebar)) *
        ∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) * F y := by
  have hPD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  have hΛ' : 0 ≤ Λ + Real.log 2 := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
  have hexpΛ' : Real.exp (Λ + Real.log 2) = 2 * Real.exp Λ := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
  have hΛle : Λ ≤ Λ + Real.log 2 := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
  set F2 : (Fr N n' → Lg.𝔤) → ℝ := fun y => F y * (1 + bad y) with hF2
  have hF2m : Measurable F2 := hFm.mul (measurable_const.add hbm)
  have hFb' : ∀ x, Real.exp (-(Λ + Real.log 2)) ≤ F x ∧ F x ≤ Real.exp (Λ + Real.log 2) := fun x => by
    refine ⟨le_trans (Real.exp_le_exp.2 (by linarith)) (hF x).1, le_trans (hF x).2 (Real.exp_le_exp.2 hΛle)⟩
  have hF2b : ∀ x, Real.exp (-(Λ + Real.log 2)) ≤ F2 x ∧ F2 x ≤ Real.exp (Λ + Real.log 2) := fun x => by
    refine ⟨?_, ?_⟩
    · calc Real.exp (-(Λ + Real.log 2)) ≤ F x := (hFb' x).1
        _ ≤ F x * (1 + bad x) := by nlinarith [hb0 x, le_trans (Real.exp_pos _).le (hF x).1]
    · rw [hexpΛ']
      calc F x * (1 + bad x) ≤ Real.exp Λ * 2 :=
            mul_le_mul (hF x).2 (by linarith [hb1 x]) (by linarith [hb0 x]) (Real.exp_pos _).le
        _ = 2 * Real.exp Λ := by ring
  obtain ⟨ε1, h1b, h1⟩ := C4_lat Lg R m U N lab r hcoer hN hd hlab hCz hP hCoer hδ0 hC3 J hj2 hJ hFm
    (Φ0 := Φ0) hΛ' hT hFb' hδ hη
  obtain ⟨ε2, h2b, h2⟩ := C4_lat Lg R m U N lab r hcoer hN hd hlab hCz hP hCoer hδ0 hC3 J hj2 hJ hF2m
    (Φ0 := Φ0) hΛ' hT hF2b hδ hη
  have hε1 : |ε1| ≤ ebar := h1b.trans hebar
  have hε2 : |ε2| ≤ ebar := h2b.trans hebar
  set B := Bmap Lg R m U N lab r hcoer with hB
  have hBc : Continuous B := (B.continuous_of_finiteDimensional)
  have hFB : Measurable (fun ζ => F (B ζ)) := hFm.comp hBc.measurable
  have hbB : Measurable (fun ζ => bad (B ζ) * F (B ζ)) := (hbm.comp hBc.measurable).mul hFB
  set EV := Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) with hEV
  have hFBb : ∀ ζ, |F (B ζ)| ≤ Real.exp Λ := fun ζ => by
    rw [abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) (hF _).1)]; exact (hF _).2
  have hbBb : ∀ ζ, |bad (B ζ) * F (B ζ)| ≤ Real.exp Λ := fun ζ => by
    rw [abs_mul, abs_of_nonneg (hb0 _)]
    calc bad (B ζ) * |F (B ζ)| ≤ 1 * Real.exp Λ := mul_le_mul (hb1 _) (hFBb ζ) (abs_nonneg _) zero_le_one
      _ = Real.exp Λ := one_mul _
  set E1 := EV (fun ζ => F (B ζ)) with hE1
  set Eb := EV (fun ζ => bad (B ζ) * F (B ζ)) with hEb
  have hE2 : EV (fun ζ => F2 (B ζ)) = E1 + Eb := by
    have : (fun ζ => F2 (B ζ)) = fun ζ => F (B ζ) + bad (B ζ) * F (B ζ) := by
      funext ζ; simp only [hF2]; ring
    rw [this]
    exact Gauss.Eav_add MeasureTheory.volume hPD hFB hbB hFBb hbBb
  have hE1pos : Real.exp (-Λ) ≤ E1 := by
    have := Gauss.Eav_mono MeasureTheory.volume hPD (measurable_const (a := Real.exp (-Λ))) hFB
      (Cf := Real.exp (-Λ)) (Cg := Real.exp Λ) (fun _ => by rw [abs_of_pos (Real.exp_pos _)])
      hFBb (fun ζ => (hF _).1)
    have h1' : Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) (fun _ => Real.exp (-Λ)) = Real.exp (-Λ) := by
      have := Gauss.Eav_const_mul MeasureTheory.volume (a := sForm Lg R m U N lab r) (Real.exp (-Λ)) (fun _ => (1 : ℝ))
      simp only [mul_one] at this
      rw [this, Gauss.Eav_one' MeasureTheory.volume hPD, mul_one]
    exact h1'.symm.le.trans this
  have hEbnn : 0 ≤ Eb := Gauss.Eav_nonneg MeasureTheory.volume hPD hbB hbBb (fun ζ => mul_nonneg (hb0 _)
    (le_trans (Real.exp_pos _).le (hF _).1))
  have hZ := Gauss.Zg_pos MeasureTheory.volume hPD
  set c := Real.exp (-Φ0) * Gauss.Zg MeasureTheory.volume (sForm Lg R m U N lab r) with hc
  have hcpos : 0 < c := mul_pos (Real.exp_pos _) hZ
  have hE1p : 0 < E1 := lt_of_lt_of_le (Real.exp_pos _) hE1pos
  set w : (Fr N n' → Lg.𝔤) → ℝ := fun y =>
    Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) with hw
  have hI1 : ∫ y, w y * F y = c * E1 * Real.exp ε1 := by rw [hw]; simpa [hc, mul_assoc] using h1
  have hI2 : ∫ y, w y * F2 y = c * (E1 + Eb) * Real.exp ε2 := by
    rw [hw, ← hE2]; simpa [hc, mul_assoc] using h2
  have hI1pos : 0 < ∫ y, w y * F y := by rw [hI1]; positivity
  have hI2pos : 0 < ∫ y, w y * F2 y := by rw [hI2]; positivity
  have hint1 : Integrable (fun y => w y * F y) := by
    by_contra hn; rw [integral_undef hn] at hI1pos; exact lt_irrefl _ hI1pos
  have hint2 : Integrable (fun y => w y * F2 y) := by
    by_contra hn; rw [integral_undef hn] at hI2pos; exact lt_irrefl _ hI2pos
  have hsplit : (fun y => w y * (bad y * F y)) = fun y => w y * F2 y - w y * F y := by
    funext y; simp only [hF2]; ring
  refine ⟨by rw [hsplit]; exact hint2.sub hint1, ?_⟩
  show ∫ y, w y * (bad y * F y) ≤ _ * ∫ y, w y * F y
  rw [hsplit, integral_sub hint2 hint1, hI1, hI2]
  have ha : Real.exp (-ebar) ≤ Real.exp ε1 := Real.exp_le_exp.2 (by linarith [(abs_le.1 hε1).1])
  have hb : Real.exp ε2 ≤ Real.exp ebar := Real.exp_le_exp.2 (by linarith [(abs_le.1 hε2).2])
  have hc' : Real.exp ε1 ≤ Real.exp ebar := Real.exp_le_exp.2 (by linarith [(abs_le.1 hε1).2])
  have hd' : Real.exp (-ebar) ≤ Real.exp ε2 := Real.exp_le_exp.2 (by linarith [(abs_le.1 hε2).1])
  have hp : Real.exp ebar * Real.exp (-ebar) = 1 := by rw [← Real.exp_add]; simp
  have h2e : Real.exp (2 * ebar) = Real.exp ebar * Real.exp ebar := by rw [← Real.exp_add]; ring_nf
  have hq : 0 < Real.exp ebar := Real.exp_pos _
  have hq' : 0 < Real.exp (-ebar) := Real.exp_pos _
  -- LHS = c * (E1 (e^{ε2} - e^{ε1}) + Eb e^{ε2})
  have hL : c * (E1 + Eb) * Real.exp ε2 - c * E1 * Real.exp ε1 ≤
      c * (E1 * (Real.exp ebar - Real.exp (-ebar)) + θ0 * E1 * Real.exp ebar) := by
    have t1 : E1 * (Real.exp ε2 - Real.exp ε1) ≤ E1 * (Real.exp ebar - Real.exp (-ebar)) :=
      mul_le_mul_of_nonneg_left (by linarith : Real.exp ε2 - Real.exp ε1 ≤ Real.exp ebar - Real.exp (-ebar)) hE1p.le
    have t2 : Eb * Real.exp ε2 ≤ θ0 * E1 * Real.exp ebar :=
      mul_le_mul hbadE hb (Real.exp_pos _).le (mul_nonneg hθ0 hE1p.le)
    have : c * (E1 + Eb) * Real.exp ε2 - c * E1 * Real.exp ε1 =
        c * (E1 * (Real.exp ε2 - Real.exp ε1) + Eb * Real.exp ε2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith : E1 * (Real.exp ε2 - Real.exp ε1) + Eb * Real.exp ε2 ≤ E1 * (Real.exp ebar - Real.exp (-ebar)) + θ0 * E1 * Real.exp ebar) hcpos.le
  have hR : c * (E1 * (Real.exp ebar - Real.exp (-ebar)) + θ0 * E1 * Real.exp ebar) ≤
      (Real.exp (2 * ebar) - 1 + θ0 * Real.exp (2 * ebar)) * (c * E1 * Real.exp ε1) := by
    have hcE : 0 ≤ c * E1 := (mul_pos hcpos hE1p).le
    have e1 : c * (E1 * (Real.exp ebar - Real.exp (-ebar)) + θ0 * E1 * Real.exp ebar) =
        (Real.exp (2 * ebar) - 1 + θ0 * Real.exp (2 * ebar)) * (c * E1 * Real.exp (-ebar)) := by
      rw [h2e]
      have : Real.exp ebar * Real.exp (-ebar) = 1 := hp
      linear_combination (-(c * E1 * Real.exp ebar * (1 + θ0))) * this
    rw [e1]
    have hpos : 0 ≤ Real.exp (2 * ebar) - 1 + θ0 * Real.exp (2 * ebar) := by
      have : 1 ≤ Real.exp (2 * ebar) := by
        rw [h2e]
        have hnn : 0 ≤ ebar := (abs_nonneg _).trans hε1
        have := Real.one_le_exp hnn
        nlinarith
      nlinarith [Real.exp_pos (2 * ebar)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hcE) hpos
  linarith

end Blk
end Lat3
end UVLean
