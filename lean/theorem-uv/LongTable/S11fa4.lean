/- C5, step 4 (decoupling): monotonicity of `Eav` and the bound `E[1_𝓔 F] ≤ e^{2δ} P(𝓔) E F` when `F` is, up to `e^{±δ}`,
a function of fibres disjoint from those on which `𝓔` depends. No `sorry`. -/
import LongTable.S11fa2
import LongTable.S11v2

open scoped Classical
open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem Eav_mono {a : E → ℝ} (h : PD a) {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Cf Cg : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hgb : ∀ x, |g x| ≤ Cg) (hfg : ∀ x, f x ≤ g x) :
    Eav μ a f ≤ Eav μ a g := by
  rw [← gam_integral μ h, ← gam_integral μ h]
  haveI := gam_prob μ h
  refine integral_mono (Integrable.of_bound hf.aestronglyMeasurable Cf ?_)
    (Integrable.of_bound hg.aestronglyMeasurable Cg ?_) hfg
  · exact Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hfb x
  · exact Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hgb x

theorem Eav_const_mul {a : E → ℝ} (c : ℝ) (f : E → ℝ) :
    Eav μ a (fun x => c * f x) = c * Eav μ a f := by
  unfold Eav
  simp_rw [mul_assoc]
  exact integral_const_mul c _

theorem Eav_nonneg {a : E → ℝ} (h : PD a) {f : E → ℝ} (hf : Measurable f) {Cf : ℝ} (hfb : ∀ x, |f x| ≤ Cf)
    (h0 : ∀ x, 0 ≤ f x) : 0 ≤ Eav μ a f := by
  have := Eav_mono μ h (f := fun _ => (0 : ℝ)) (g := f) measurable_const hf (Cf := 0) (Cg := Cf)
    (by simp) hfb h0
  have h0' : Eav μ a (fun _ => (0 : ℝ)) = 0 := by unfold Eav; simp
  linarith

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

theorem Eav_decouple (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    (A B : Finset (Cube.CS n' N)) (hAB : Disjoint A B) (ind F Ff : (Fr N n' → Lg.𝔤) → ℝ)
    (hind : Measurable ind) (hFm : Measurable F) (hFfm : Measurable Ff)
    (hind0 : ∀ ζ, 0 ≤ ind ζ) (hind1 : ∀ ζ, ind ζ ≤ 1)
    {CF CFf : ℝ} (hFb : ∀ ζ, |F ζ| ≤ CF) (hFfb : ∀ ζ, |Ff ζ| ≤ CFf) (hF0 : ∀ ζ, 0 ≤ F ζ) (hFf0 : ∀ ζ, 0 ≤ Ff ζ)
    (hindA : ∀ ζ ζ', (∀ e, ownerOf N lab hN hd e ∈ A → ζ e = ζ' e) → ind ζ = ind ζ')
    (hFfB : ∀ ζ ζ', (∀ e, ownerOf N lab hN hd e ∈ B → ζ e = ζ' e) → Ff ζ = Ff ζ')
    {δ : ℝ} (hδ : 0 ≤ δ) (h1 : ∀ ζ, F ζ ≤ Real.exp δ * Ff ζ) (h2 : ∀ ζ, Ff ζ ≤ Real.exp δ * F ζ) :
    Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) (fun ζ => ind ζ * F ζ) ≤
      Real.exp (2 * δ) * Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) ind *
        Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) F := by
  have hPD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  set EV := Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) with hEV
  have hconst : ∀ (c : ℝ) (f : (Fr N n' → Lg.𝔤) → ℝ), EV (fun ζ => c * f ζ) = c * EV f :=
    fun c f => Gauss.Eav_const_mul MeasureTheory.volume c f
  have hexp : 0 < Real.exp δ := Real.exp_pos δ
  have hindb : ∀ ζ, |ind ζ| ≤ 1 := fun ζ => by rw [abs_of_nonneg (hind0 ζ)]; exact hind1 ζ
  -- ind * F ≤ e^δ * (ind * Ff)
  have s1 : EV (fun ζ => ind ζ * F ζ) ≤ EV (fun ζ => Real.exp δ * (ind ζ * Ff ζ)) := by
    refine Gauss.Eav_mono MeasureTheory.volume hPD (hind.mul hFm) (measurable_const.mul (hind.mul hFfm))
      (Cf := CF) (Cg := Real.exp δ * CFf) (fun ζ => ?_) (fun ζ => ?_) (fun ζ => ?_)
    · rw [abs_mul]; calc |ind ζ| * |F ζ| ≤ 1 * CF := mul_le_mul (hindb ζ) (hFb ζ) (abs_nonneg _) zero_le_one
        _ = CF := one_mul _
    · have hh : |ind ζ| * |Ff ζ| ≤ CFf := by
        calc |ind ζ| * |Ff ζ| ≤ 1 * CFf := mul_le_mul (hindb ζ) (hFfb ζ) (abs_nonneg _) zero_le_one
          _ = CFf := one_mul _
      rw [abs_mul, abs_of_pos hexp, abs_mul]
      exact mul_le_mul_of_nonneg_left hh hexp.le
    · calc ind ζ * F ζ ≤ ind ζ * (Real.exp δ * Ff ζ) := mul_le_mul_of_nonneg_left (h1 ζ) (hind0 ζ)
        _ = Real.exp δ * (ind ζ * Ff ζ) := by ring
  rw [hconst] at s1
  have s2 : EV (fun ζ => ind ζ * Ff ζ) = EV ind * EV Ff :=
    Eav_sForm_indep Lg R m U N lab r hcoer hN hd hlab hCz hP hCoer A B hAB ind Ff hind hFfm 1 CFf hindb hFfb hindA hFfB
  have s3 : EV Ff ≤ Real.exp δ * EV F := by
    have := Gauss.Eav_mono MeasureTheory.volume hPD hFfm (g := fun ζ => Real.exp δ * F ζ) (measurable_const.mul hFm) (Cf := CFf)
      (Cg := Real.exp δ * CF) hFfb (fun ζ => by
        rw [abs_mul, abs_of_pos hexp]; exact mul_le_mul_of_nonneg_left (hFb ζ) hexp.le) h2
    exact this.trans_eq (hconst _ _)
  have s4 : 0 ≤ EV ind := Gauss.Eav_nonneg MeasureTheory.volume hPD hind hindb hind0
  calc EV (fun ζ => ind ζ * F ζ) ≤ Real.exp δ * EV (fun ζ => ind ζ * Ff ζ) := s1
    _ = Real.exp δ * (EV ind * EV Ff) := by rw [s2]
    _ ≤ Real.exp δ * (EV ind * (Real.exp δ * EV F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s3 s4) hexp.le
    _ = Real.exp (2 * δ) * EV ind * EV F := by
        have : Real.exp (2 * δ) = Real.exp δ * Real.exp δ := by rw [← Real.exp_add]; ring_nf
        rw [this]; ring

end Blk
end Lat3
end UVLean
