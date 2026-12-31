/- Reply 28, F2: `I(V) = e^{-Φ₀} · Π_c Z_c · ZP(univ) · e^{ε₁}`.  `I(V)` is the integral over the free links of
`exp(-(Φ₀ + J y + ½ Hb(extZ y, extZ y)))·exp(-Σ_z r̃_z(x♭ + extZ y))`, exactly the integral that `C5_complete` bounds.
Here `ZP` is for the law `gam(sForm)` and the factors `tC`.  No `sorry`. -/
import LongTable.S12c2
import LongTable.S11u12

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
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

/-- the Gaussian law on the fibre of the cell `c`: its normalising constant `Z_c` -/
noncomputable abbrev Zcell (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (c : Cube.CS n' N) : ℝ :=
  Gauss.Zg (Measure.pi fun _ : {f : Fr N n' // ownerOf N lab hN hd f = c} => (volume : Measure Lg.𝔤))
    (aBlock Lg R m U N lab r hN hd hlab c)

set_option maxHeartbeats 1600000 in
theorem F2 (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab)
    (E2 : LieEst2 Lg) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf) (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) (g : ℝ)
    (xf : Link n' → Lg.𝔤)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    {δ0 : ℝ} (hδ0 : 0 ≤ δ0)
    (hC3 : ∀ ζ : Fr N n' → Lg.𝔤,
      |Ext.Hb Lg R m U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) -
        sForm Lg R m U N lab r ζ| ≤ δ0 * sForm Lg R m U N lab r ζ)
    (J : (Fr N n' → Lg.𝔤) →ₗ[ℝ] ℝ) {j2 : ℝ} (hj2 : 0 ≤ j2)
    (hJ : ∀ y : Fr N n' → Lg.𝔤, (J y) ^ 2 ≤ j2 * ∑ l, ‖extZ Lg N y l‖ ^ 2)
    {Φ0 Λ T : ℝ} (hT : 0 ≤ T) {b1 : ℝ}
    (hrtb : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'), |Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z| ≤ b1)
    (hΛ : (Fintype.card (Site n') : ℝ) * b1 ≤ Λ)
    (hδ : Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2 ≤ 1 / 8)
    (hη : (Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * Λ + 1 - T / 8) ≤ 1 / 2) :
    ∃ ε : ℝ, |ε| ≤ (Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2) * (1 + T) +
        2 * ((Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * Λ + 1 - T / 8)) ∧
      ∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z)) =
        Real.exp (-Φ0) * (∏ c, Zcell Lg R m U N lab r hN hd hlab c) *
          Cluster.ZP (Gauss.gam MeasureTheory.volume (sForm Lg R m U N lab r))
            (tC Lg R m U N lab r hcoer jf ω g xf) Finset.univ * Real.exp ε := by
  have hPD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  haveI := Gauss.gam_prob MeasureTheory.volume hPD
  have hextc : Continuous (extZ Lg N) := (extZ (n' := n') Lg N).continuous_of_finiteDimensional
  set F : (Fr N n' → Lg.𝔤) → ℝ := fun y =>
    Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z)) with hFdef
  have hrtm : ∀ z, Measurable fun y : Fr N n' → Lg.𝔤 => Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z :=
    fun z => (Ext.measurable_rtz Lg E2 N jf hjf m ω hω g U z).comp (continuous_const.add hextc).measurable
  have hFm : Measurable F :=
    Real.measurable_exp.comp (Measurable.neg (Finset.measurable_sum _ fun z _ => hrtm z))
  have hsumb : ∀ y, |∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z| ≤ Λ := fun y =>
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun z _ => hrtb y z).trans (by simpa using hΛ))
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hsumb 0)
  have hF : ∀ y, Real.exp (-Λ) ≤ F y ∧ F y ≤ Real.exp Λ := fun y => by
    have := abs_le.1 (hsumb y)
    exact ⟨Real.exp_le_exp.2 (by linarith [this.2]), Real.exp_le_exp.2 (by linarith [this.1])⟩
  obtain ⟨ε, hε, hI⟩ := C4_lat Lg R m U N lab r hcoer hN hd hlab hCz hP hCoer hδ0 hC3 J hj2 hJ hFm (Φ0 := Φ0) hΛ0 hT hF hδ hη
  refine ⟨ε, hε, ?_⟩
  have hEav : Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r)
        (fun ζ => F (Bmap Lg R m U N lab r hcoer ζ)) =
      Cluster.ZP (Gauss.gam MeasureTheory.volume (sForm Lg R m U N lab r))
        (tC Lg R m U N lab r hcoer jf ω g xf) Finset.univ := by
    rw [← Gauss.gam_integral MeasureTheory.volume hPD]
    unfold Cluster.ZP
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    exact (prod_tC Lg R m U N lab r hcoer jf ω g xf ζ).symm
  rw [hI, hEav, Zg_sForm Lg R m U N lab r hcoer hN hd hlab]

end Blk
end Lat3
end UVLean
