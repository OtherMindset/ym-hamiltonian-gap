/- Reply 33, job K0 (algebraic part): `r̃_z(ω) = r̃_z(0) + 1[cut]·ω_z`, the split of `ρ_c`, the bound for the `ω = 0`
part, and the assembly of `A_c(U₁) − A_c(U₂)` from two uses of `A_first_order`.  No `sorry`. -/
import LongTable.S12n5

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

/-- the cut indicator of `rtz` -/
def CutOK {n : Tor} [∀ i, NeZero (n i)] (R N : ℕ) (x : Link n → Lg.𝔤) (z : Site n) : Prop :=
  ∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (z + dsp n e, ν) → ‖x (z + dsp n e, ν)‖ ≤ (N : ℝ) ^ 4

theorem rtz_split {n : Tor} [∀ i, NeZero (n i)] {R : ℕ} (N : ℕ) (jf : Lg.𝔤 → ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (ω : (CubeLink R → G) → ℝ) (g : ℝ) (v : Conf n G) (x : Link n → Lg.𝔤) (z : Site n) :
    Ext.rtz Lg N jf m ω g v x z =
      Ext.rtz Lg N jf m (fun _ : CubeLink R → G => (0 : ℝ)) g v x z +
        (if CutOK Lg R N x z then omegaAt ω (Ext.Uxv Lg g v x) z else 0) := by
  unfold Ext.rtz CutOK Ext.rz
  have h0 : omegaAt (fun _ : CubeLink R → G => (0 : ℝ)) (Ext.Uxv Lg g v x) z = 0 := by
    unfold omegaAt; rfl
  split_ifs with hc
  · rw [h0]; ring
  · ring


section rho
variable {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)

/-- the `ω`-part of `ρ_c`: `Σ_{z ∈ c} 1[cut_z] ω_z(U(x,V))` -/
noncomputable def rhoW (ω : (CubeLink R → G) → ℝ) (g : ℝ) (xf : Link n' → Lg.𝔤)
    (c : Cube.CS n' N) (ζ : Fr N n' → Lg.𝔤) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : Site n' => csS (n := cn n' N) N z = c),
    (if CutOK Lg R N (xf + extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) z then
      omegaAt ω (Ext.Uxv Lg g U (xf + extZ Lg N (Bmap Lg R m U N lab r hcoer ζ))) z else 0)

theorem rhoC_split (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ) (xf : Link n' → Lg.𝔤)
    (c : Cube.CS n' N) (ζ : Fr N n' → Lg.𝔤) :
    rhoC Lg R m U N lab r hcoer jf ω g xf c ζ =
      rhoC Lg R m U N lab r hcoer jf (fun _ : CubeLink R → G => (0 : ℝ)) g xf c ζ +
        rhoW Lg R m U N lab r hcoer ω g xf c ζ := by
  unfold rhoC rhoW
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact rtz_split Lg N jf m ω g U _ z

/-- **K0, per configuration.**  `∫ρ_c = J + W` with `|J| ≤ N³ b₀` (the `ω = 0` part, `b₀ = N²⁴ g` by `rt_bound`)
and `W = ∫ ρ_c^ω`. -/
theorem rho_int_split (E2 : LieEst2 Lg) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf)
    (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) (g : ℝ) (xf : Link n' → Lg.𝔤)
    {b1 b0 : ℝ} (hb1 : 0 ≤ b1) (hb0 : 0 ≤ b0)
    (hrtb : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'), |Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z| ≤ b1)
    (hrtb0 : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'),
      |Ext.rtz Lg N jf m (fun _ : CubeLink R → G => (0 : ℝ)) g U (xf + extZ Lg N y) z| ≤ b0)
    (c : Cube.CS n' N) (μ : MeasureTheory.Measure (Fr N n' → Lg.𝔤)) [MeasureTheory.IsProbabilityMeasure μ] :
    ∫ ζ, rhoC Lg R m U N lab r hcoer jf ω g xf c ζ ∂μ =
      (∫ ζ, rhoC Lg R m U N lab r hcoer jf (fun _ : CubeLink R → G => (0 : ℝ)) g xf c ζ ∂μ) +
        ∫ ζ, rhoW Lg R m U N lab r hcoer ω g xf c ζ ∂μ ∧
    |∫ ζ, rhoC Lg R m U N lab r hcoer jf (fun _ : CubeLink R → G => (0 : ℝ)) g xf c ζ ∂μ| ≤ (N : ℝ) ^ 3 * b0 := by
  have hm1 := rhoC_meas Lg R m U N lab r hcoer E2 jf hjf ω hω g xf c
  have hm0 := rhoC_meas Lg R m U N lab r hcoer E2 jf hjf (fun _ : CubeLink R → G => (0 : ℝ)) measurable_const g xf c
  have hb1' := rhoC_bd Lg R m U N lab r hcoer hN hd jf ω g xf hb1 hrtb c
  have hb0' := rhoC_bd Lg R m U N lab r hcoer hN hd jf (fun _ : CubeLink R → G => (0 : ℝ)) g xf hb0 hrtb0 c
  have i1 : MeasureTheory.Integrable (rhoC Lg R m U N lab r hcoer jf ω g xf c) μ :=
    MeasureTheory.Integrable.of_bound hm1.aestronglyMeasurable ((N : ℝ) ^ 3 * b1)
      (Filter.Eventually.of_forall fun ζ => by simpa [Real.norm_eq_abs] using hb1' ζ)
  have i0 : MeasureTheory.Integrable (rhoC Lg R m U N lab r hcoer jf (fun _ : CubeLink R → G => (0 : ℝ)) g xf c) μ :=
    MeasureTheory.Integrable.of_bound hm0.aestronglyMeasurable ((N : ℝ) ^ 3 * b0)
      (Filter.Eventually.of_forall fun ζ => by simpa [Real.norm_eq_abs] using hb0' ζ)
  have hW : rhoW Lg R m U N lab r hcoer ω g xf c =
      fun ζ => rhoC Lg R m U N lab r hcoer jf ω g xf c ζ -
        rhoC Lg R m U N lab r hcoer jf (fun _ : CubeLink R → G => (0 : ℝ)) g xf c ζ := by
    funext ζ; rw [rhoC_split Lg R m U N lab r hcoer jf ω g xf c ζ]; ring
  refine ⟨?_, ?_⟩
  · rw [hW, MeasureTheory.integral_sub i1 i0]; ring
  · have := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ)
      (f := rhoC Lg R m U N lab r hcoer jf (fun _ : CubeLink R → G => (0 : ℝ)) g xf c) (C := (N : ℝ) ^ 3 * b0)
      (Filter.Eventually.of_forall fun ζ => by simpa [Real.norm_eq_abs] using hb0' ζ)
    simpa [Real.norm_eq_abs] using this

end rho

/-- **K0, assembly** (real arithmetic): from two uses of `A_first_order` and `logZc_conc`. -/
theorem K0_assemble {A₁ A₂ Z₁ Z₂ I₁ I₂ J₁ J₂ W₁ W₂ e b0 : ℝ}
    (hA₁ : |A₁ - (-Z₁ + I₁)| ≤ e) (hA₂ : |A₂ - (-Z₂ + I₂)| ≤ e)
    (hI₁ : I₁ = J₁ + W₁) (hI₂ : I₂ = J₂ + W₂) (hJ₁ : |J₁| ≤ b0) (hJ₂ : |J₂| ≤ b0) :
    |A₁ - A₂| ≤ |Z₁ - Z₂| + 2 * b0 + |W₁ - W₂| + 2 * e := by
  rw [abs_le] at *
  obtain ⟨a1, a2⟩ := hA₁; obtain ⟨b1, b2⟩ := hA₂
  obtain ⟨j1, j2⟩ := hJ₁; obtain ⟨k1, k2⟩ := hJ₂
  have z1 := le_abs_self (Z₁ - Z₂); have z2 := neg_abs_le (Z₁ - Z₂)
  have w1 := le_abs_self (W₁ - W₂); have w2 := neg_abs_le (W₁ - W₂)
  subst hI₁ hI₂
  constructor <;> linarith


section K0full
variable {n' : Tor} [∀ i, NeZero (n' i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

/-- the hypotheses of `A_first_order` and `rho_int_split` that depend on the configuration `U` -/
structure AFOHyp (U : Conf n' G)
    (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
    (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ) (xf : Link n' → Lg.𝔤) (Cz b1 b0 : ℝ) : Prop where
  hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y
  hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) → ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x
  hrtb : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'), |Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z| ≤ b1
  hrtb0 : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'),
    |Ext.rtz Lg N jf m (fun _ : CubeLink R → G => (0 : ℝ)) g U (xf + extZ Lg N y) z| ≤ b0

set_option maxHeartbeats 3200000 in
/-- **K0.**  For two configurations `U₁, U₂` and the same label order, cell and datum:
`|A_c(U₁) − A_c(U₂)| ≤ |log Z_c(U₁) − log Z_c(U₂)| + 2N³b₀ + |W₁ − W₂| + 2(162Δδ² + 2δ²)`, `δ = N³b₁`,
`W_i = E_{γ_{U_i}} Σ_{z∈c} 1[cut_z] ω_z(U(x,U_i))`.  The `ω = 0` part is bounded by `N³b₀`, `b₀ = N²⁴ g` (`rt_bound`);
the term `|log Z₁ − log Z₂|` is supplied by `logZc_conc`. -/
theorem K0 (U₁ U₂ : Conf n' G) (hcoer₁ : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₁ y y)
    (hcoer₂ : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₂ y y)
    (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (h2 : ∀ i, 2 ≤ n' i / N)
    (hlab : Function.Injective lab) (hRN4 : 4 * R + 4 ≤ N) (E2 : LieEst2 Lg) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf)
    (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) (g : ℝ)
    (xf : Link n' → Lg.𝔤) (hxf : ∀ l, ¬ isFree N l → xf l = 0) {Cz : ℝ} (hCz : 0 < Cz)
    {b1 b0 : ℝ} (hb1 : 0 ≤ b1) (hb0 : 0 ≤ b0)
    (H₁ : AFOHyp Lg R m N lab r U₁ hcoer₁ jf ω g xf Cz b1 b0) (H₂ : AFOHyp Lg R m N lab r U₂ hcoer₂ jf ω g xf Cz b1 b0)
    (hδ : (N : ℝ) ^ 3 * b1 ≤ 1 / 10) (hx : ((4 * r + 9 : ℕ) ^ 3 : ℝ) * ((N : ℝ) ^ 3 * b1) ≤ 1)
    (σ : Cube.CS n' N ≃ Fin (Fintype.card (Cube.CS n' N))) (k0 : ℕ) (c : Cube.CS n' N) :
    |Acell Lg N R m U₁ lab r hcoer₁ hN hd hlab jf ω g xf σ k0 c -
        Acell Lg N R m U₂ lab r hcoer₂ hN hd hlab jf ω g xf σ k0 c| ≤
      |Real.log (Zcell Lg R m U₁ N lab r hN hd hlab c) - Real.log (Zcell Lg R m U₂ N lab r hN hd hlab c)| +
        2 * ((N : ℝ) ^ 3 * b0) +
        |(∫ ζ, rhoW Lg R m U₁ N lab r hcoer₁ ω g xf c ζ ∂(Gauss.gam MeasureTheory.volume (sForm Lg R m U₁ N lab r))) -
          ∫ ζ, rhoW Lg R m U₂ N lab r hcoer₂ ω g xf c ζ ∂(Gauss.gam MeasureTheory.volume (sForm Lg R m U₂ N lab r))| +
        2 * (162 * ((4 * r + 9 : ℕ) ^ 3 : ℝ) * ((N : ℝ) ^ 3 * b1) ^ 2 + 2 * ((N : ℝ) ^ 3 * b1) ^ 2) := by
  have f1 := A_first_order Lg R m U₁ N lab r hcoer₁ hN hd h4 h2 hlab hRN4 E2 jf hjf ω hω g xf hxf hCz H₁.hP H₁.hCoer hb1
    H₁.hrtb hδ hx σ k0 c
  have f2 := A_first_order Lg R m U₂ N lab r hcoer₂ hN hd h4 h2 hlab hRN4 E2 jf hjf ω hω g xf hxf hCz H₂.hP H₂.hCoer hb1
    H₂.hrtb hδ hx σ k0 c
  have hPD₁ := sForm_PD Lg R m U₁ N lab r hcoer₁ hN hd hCz H₁.hP H₁.hCoer
  have hPD₂ := sForm_PD Lg R m U₂ N lab r hcoer₂ hN hd hCz H₂.hP H₂.hCoer
  haveI := Gauss.gam_prob MeasureTheory.volume hPD₁
  haveI := Gauss.gam_prob MeasureTheory.volume hPD₂
  obtain ⟨s1, j1⟩ := rho_int_split Lg R m U₁ N lab r hcoer₁ E2 hN hd jf hjf ω hω g xf hb1 hb0 H₁.hrtb H₁.hrtb0 c
    (Gauss.gam MeasureTheory.volume (sForm Lg R m U₁ N lab r))
  obtain ⟨s2, j2⟩ := rho_int_split Lg R m U₂ N lab r hcoer₂ E2 hN hd jf hjf ω hω g xf hb1 hb0 H₂.hrtb H₂.hrtb0 c
    (Gauss.gam MeasureTheory.volume (sForm Lg R m U₂ N lab r))
  exact K0_assemble f1 f2 s1 s2 j1 j2
end K0full

end Blk
end Lat3
end UVLean
