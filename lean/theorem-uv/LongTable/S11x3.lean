/- C5, steps 4 and 5 (probabilistic part): union bound plus decoupling.
`E[1_bad F] ≤ |U| · e^{2δ} · τ · E F` when `1_bad ≤ Σ_u 1_u`, `E 1_u ≤ τ`, and each `1_u` is independent of a function
`F_far,u` with `F ≈ F_far,u` within `e^{±δ}`. No `sorry`. -/
import LongTable.S11fa4

open scoped Classical
open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem Eav_finset_sum {a : E → ℝ} (h : PD a) {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i, Measurable (f i)) {C : ι → ℝ} (hb : ∀ i x, |f i x| ≤ C i) :
    Eav μ a (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, Eav μ a (f i) := by
  rw [← gam_integral μ h]
  haveI := gam_prob μ h
  simp_rw [← gam_integral μ h]
  exact integral_finsetSum s fun i _ => Integrable.of_bound (hf i).aestronglyMeasurable (C i)
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb i x)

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

theorem C5_prob (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    {ι : Type} (Iu : Finset ι) (A B : ι → Finset (Cube.CS n' N)) (hAB : ∀ u, Disjoint (A u) (B u))
    (bad F : (Fr N n' → Lg.𝔤) → ℝ) (ind Ff : ι → (Fr N n' → Lg.𝔤) → ℝ)
    (hbad : Measurable bad) (hFm : Measurable F) (hind : ∀ u, Measurable (ind u)) (hFfm : ∀ u, Measurable (Ff u))
    (hind0 : ∀ u ζ, 0 ≤ ind u ζ) (hind1 : ∀ u ζ, ind u ζ ≤ 1)
    {CF : ℝ} (hFb : ∀ ζ, |F ζ| ≤ CF) {CFf : ℝ} (hFfb : ∀ u ζ, |Ff u ζ| ≤ CFf)
    (hF0 : ∀ ζ, 0 ≤ F ζ) (hFf0 : ∀ u ζ, 0 ≤ Ff u ζ)
    (hbad0 : ∀ ζ, 0 ≤ bad ζ) (hbadle : ∀ ζ, bad ζ ≤ ∑ u ∈ Iu, ind u ζ)
    (hindA : ∀ u ζ ζ', (∀ e, ownerOf N lab hN hd e ∈ A u → ζ e = ζ' e) → ind u ζ = ind u ζ')
    (hFfB : ∀ u ζ ζ', (∀ e, ownerOf N lab hN hd e ∈ B u → ζ e = ζ' e) → Ff u ζ = Ff u ζ')
    {δ : ℝ} (hδ : 0 ≤ δ) (h1 : ∀ u ζ, F ζ ≤ Real.exp δ * Ff u ζ) (h2 : ∀ u ζ, Ff u ζ ≤ Real.exp δ * F ζ)
    {τ : ℝ} (hτ : ∀ u ∈ Iu, Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) (ind u) ≤ τ) :
    Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) (fun ζ => bad ζ * F ζ) ≤
      (Iu.card : ℝ) * Real.exp (2 * δ) * τ *
        Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) F := by
  have hPD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  set EV := Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) with hEV
  have hindb : ∀ u ζ, |ind u ζ| ≤ 1 := fun u ζ => by rw [abs_of_nonneg (hind0 u ζ)]; exact hind1 u ζ
  have hEF0 : 0 ≤ EV F := Gauss.Eav_nonneg MeasureTheory.volume hPD hFm hFb hF0
  have hterm : ∀ u, EV (fun ζ => ind u ζ * F ζ) ≤ Real.exp (2 * δ) * EV (ind u) * EV F := fun u =>
    Eav_decouple Lg R m U N lab r hcoer hN hd hlab hCz hP hCoer (A u) (B u) (hAB u) (ind u) F (Ff u)
      (hind u) hFm (hFfm u) (hind0 u) (hind1 u) hFb (hFfb u) hF0 (hFf0 u) (hindA u) (hFfB u) hδ (h1 u) (h2 u)
  have hbb : ∀ ζ, |bad ζ * F ζ| ≤ (Iu.card : ℝ) * CF := fun ζ => by
    rw [abs_mul, abs_of_nonneg (hbad0 ζ)]
    have hs : ∑ u ∈ Iu, ind u ζ ≤ Iu.card := by
      calc ∑ u ∈ Iu, ind u ζ ≤ ∑ u ∈ Iu, (1 : ℝ) := Finset.sum_le_sum fun u _ => hind1 u ζ
        _ = Iu.card := by simp
    have hCF : 0 ≤ CF := (abs_nonneg _).trans (hFb ζ)
    exact mul_le_mul ((hbadle ζ).trans hs) (hFb ζ) (abs_nonneg _) (Nat.cast_nonneg _)
  have hsm : Measurable (fun ζ => ∑ u ∈ Iu, ind u ζ * F ζ) :=
    Finset.measurable_sum _ fun u _ => (hind u).mul hFm
  have s1 : EV (fun ζ => bad ζ * F ζ) ≤ EV (fun ζ => ∑ u ∈ Iu, ind u ζ * F ζ) := by
    refine Gauss.Eav_mono MeasureTheory.volume hPD (hbad.mul hFm) hsm hbb
      (Cg := (Iu.card : ℝ) * CF) (fun ζ => ?_) (fun ζ => ?_)
    · rw [abs_of_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (hind0 u ζ) (hF0 ζ))]
      calc ∑ u ∈ Iu, ind u ζ * F ζ ≤ ∑ u ∈ Iu, 1 * CF :=
            Finset.sum_le_sum fun u _ => mul_le_mul (hind1 u ζ) (le_trans (le_abs_self _) (hFb ζ)) (hF0 ζ) zero_le_one
        _ = Iu.card * CF := by simp
    · calc bad ζ * F ζ ≤ (∑ u ∈ Iu, ind u ζ) * F ζ := mul_le_mul_of_nonneg_right (hbadle ζ) (hF0 ζ)
        _ = ∑ u ∈ Iu, ind u ζ * F ζ := Finset.sum_mul _ _ _
  have s2 : EV (fun ζ => ∑ u ∈ Iu, ind u ζ * F ζ) = ∑ u ∈ Iu, EV (fun ζ => ind u ζ * F ζ) :=
    Gauss.Eav_finset_sum MeasureTheory.volume hPD Iu (fun u ζ => ind u ζ * F ζ) (fun u => (hind u).mul hFm)
      (C := fun _ => CF) (fun u ζ => by
        rw [abs_mul, abs_of_nonneg (hind0 u ζ)]
        calc ind u ζ * |F ζ| ≤ 1 * CF := mul_le_mul (hind1 u ζ) (hFb ζ) (abs_nonneg _) zero_le_one
          _ = CF := one_mul _)
  have s3 : (∑ u ∈ Iu, EV (fun ζ => ind u ζ * F ζ)) ≤ ∑ u ∈ Iu, Real.exp (2 * δ) * τ * EV F := by
    refine Finset.sum_le_sum fun u hu => ?_
    calc EV (fun ζ => ind u ζ * F ζ) ≤ Real.exp (2 * δ) * EV (ind u) * EV F := hterm u
      _ ≤ Real.exp (2 * δ) * τ * EV F := by
        apply mul_le_mul_of_nonneg_right _ hEF0
        exact mul_le_mul_of_nonneg_left (hτ u hu) (Real.exp_pos _).le
  have s4 : (∑ _u ∈ Iu, Real.exp (2 * δ) * τ * EV F) = (Iu.card : ℝ) * Real.exp (2 * δ) * τ * EV F := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have s5 : EV (fun ζ => bad ζ * F ζ) ≤ ∑ u ∈ Iu, EV (fun ζ => ind u ζ * F ζ) := by
    rw [← s2]
    exact s1
  exact le_trans (le_trans s5 s3) (le_of_eq s4)

end Blk
end Lat3
end UVLean
