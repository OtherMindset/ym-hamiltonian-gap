/- C5, assembly of the probabilistic and the integral parts. The factors `e^{−r̃_z}` are abstracted as `ρ_z` with a bounded
support set of cells `D z`; the bad event is covered by indicators `ind u` depending on the cells `A u`. No `sorry`. -/
import LongTable.S11x4

open scoped Classical
open MeasureTheory Module Real

namespace UVLean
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
theorem C5_core (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab)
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
    {ebar : ℝ}
    (hebar : (Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2) * (1 + T) +
        2 * ((Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * (Λ + Real.log 2) + 1 - T / 8)) ≤ ebar)
    -- the factors `e^{−r̃_z}`
    {ιz : Type} (Z : Finset ιz) (ρ : ιz → (Fr N n' → Lg.𝔤) → ℝ) (D : ιz → Finset (Cube.CS n' N))
    (hρm : ∀ z, Measurable (ρ z)) (b : ℝ) (hb : ∀ z ζ, |ρ z ζ| ≤ b)
    (hρD : ∀ z ζ ζ', (∀ e, ownerOf N lab hN hd e ∈ D z → ζ e = ζ' e) → ρ z ζ = ρ z ζ')
    (hFfac : ∀ ζ, F (Bmap Lg R m U N lab r hcoer ζ) = Real.exp (-(∑ z ∈ Z, ρ z ζ)))
    -- the covering of the bad event
    {ι : Type} (Iu : Finset ι) (A : ι → Finset (Cube.CS n' N)) (ind : ι → (Fr N n' → Lg.𝔤) → ℝ)
    (hind : ∀ u, Measurable (ind u)) (hind0 : ∀ u ζ, 0 ≤ ind u ζ) (hind1 : ∀ u ζ, ind u ζ ≤ 1)
    (hindA : ∀ u ζ ζ', (∀ e, ownerOf N lab hN hd e ∈ A u → ζ e = ζ' e) → ind u ζ = ind u ζ')
    (hbadle : ∀ ζ, bad (Bmap Lg R m U N lab r hcoer ζ) ≤ ∑ u ∈ Iu, ind u ζ)
    {τ : ℝ} (hτ : ∀ u ∈ Iu, Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) (ind u) ≤ τ)
    (hτ0 : 0 ≤ τ)
    {M : ℕ} (hM : ∀ u, (Z.filter fun z => ¬ Disjoint (D z) (A u)).card ≤ M) (hb0' : 0 ≤ b) :
    MeasureTheory.Integrable (fun y => Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) * (bad y * F y)) ∧
    ∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) * (bad y * F y) ≤
      (Real.exp (2 * ebar) - 1 + ((Iu.card : ℝ) * Real.exp (2 * (M * b)) * τ) * Real.exp (2 * ebar)) *
        ∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) * F y := by
  have hPD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  set B := Bmap Lg R m U N lab r hcoer with hB
  have hBc : Continuous B := B.continuous_of_finiteDimensional
  have hFB : Measurable (fun ζ => F (B ζ)) := hFm.comp hBc.measurable
  have hbB : Measurable (fun ζ => bad (B ζ)) := hbm.comp hBc.measurable
  set δ : ℝ := M * b with hδd
  have hδ0' : 0 ≤ δ := by positivity
  -- the far factors
  set Ff : ι → (Fr N n' → Lg.𝔤) → ℝ := fun u ζ =>
    Real.exp (-(∑ z ∈ Z.filter (fun z => Disjoint (D z) (A u)), ρ z ζ)) with hFf
  set Bu : ι → Finset (Cube.CS n' N) := fun u =>
    (Z.filter (fun z => Disjoint (D z) (A u))).biUnion D with hBu
  have hAB : ∀ u, Disjoint (A u) (Bu u) := by
    intro u
    rw [Finset.disjoint_left]
    intro c hcA hcB
    obtain ⟨z, hz, hcz⟩ := Finset.mem_biUnion.1 hcB
    exact (Finset.disjoint_left.1 (Finset.mem_filter.1 hz).2) hcz hcA
  have hFfm : ∀ u, Measurable (Ff u) := fun u =>
    Real.measurable_exp.comp (Finset.measurable_sum _ fun z _ => hρm z).neg
  have hFfB : ∀ u ζ ζ', (∀ e, ownerOf N lab hN hd e ∈ Bu u → ζ e = ζ' e) → Ff u ζ = Ff u ζ' := by
    intro u ζ ζ' h
    simp only [hFf]
    congr 2
    refine Finset.sum_congr rfl fun z hz => hρD z ζ ζ' fun e he => h e (Finset.mem_biUnion.2 ⟨z, hz, he⟩)
  have hnear : ∀ u ζ, |∑ z ∈ Z.filter (fun z => ¬ Disjoint (D z) (A u)), ρ z ζ| ≤ δ := by
    intro u ζ
    calc |∑ z ∈ Z.filter (fun z => ¬ Disjoint (D z) (A u)), ρ z ζ|
        ≤ ∑ z ∈ Z.filter (fun z => ¬ Disjoint (D z) (A u)), |ρ z ζ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ Z.filter (fun z => ¬ Disjoint (D z) (A u)), b := Finset.sum_le_sum fun z _ => hb z ζ
      _ = (Z.filter (fun z => ¬ Disjoint (D z) (A u))).card * b := by simp
      _ ≤ M * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hM u) hb0'
  have hsplit : ∀ u ζ, ∑ z ∈ Z, ρ z ζ = ∑ z ∈ Z.filter (fun z => Disjoint (D z) (A u)), ρ z ζ +
      ∑ z ∈ Z.filter (fun z => ¬ Disjoint (D z) (A u)), ρ z ζ := fun u ζ =>
    (Finset.sum_filter_add_sum_filter_not Z (fun z => Disjoint (D z) (A u)) (fun z => ρ z ζ)).symm
  have h1 : ∀ u ζ, F (B ζ) ≤ Real.exp δ * Ff u ζ := by
    intro u ζ
    rw [hFfac, hsplit u ζ]
    simp only [hFf]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := (abs_le.1 (hnear u ζ)).1
    linarith
  have h2 : ∀ u ζ, Ff u ζ ≤ Real.exp δ * F (B ζ) := by
    intro u ζ
    rw [hFfac, hsplit u ζ]
    simp only [hFf]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := (abs_le.1 (hnear u ζ)).2
    linarith
  have hFB0 : ∀ ζ, 0 ≤ F (B ζ) := fun ζ => (Real.exp_pos _).le.trans (hF _).1
  have hFBb : ∀ ζ, |F (B ζ)| ≤ Real.exp Λ := fun ζ => by
    rw [abs_of_nonneg (hFB0 ζ)]; exact (hF _).2
  have hFf0 : ∀ u ζ, 0 ≤ Ff u ζ := fun u ζ => (Real.exp_pos _).le
  have hFfb : ∀ u ζ, |Ff u ζ| ≤ Real.exp δ * Real.exp Λ := fun u ζ => by
    rw [abs_of_nonneg (hFf0 u ζ)]
    exact (h2 u ζ).trans (mul_le_mul_of_nonneg_left (hFBb ζ |> fun h => (le_abs_self _).trans h) (Real.exp_pos _).le)
  have hprob := C5_prob Lg R m U N lab r hcoer hN hd hlab hCz hP hCoer Iu A Bu hAB (fun ζ => bad (B ζ))
    (fun ζ => F (B ζ)) ind Ff hbB hFB hind hFfm hind0 hind1 hFBb hFfb hFB0 hFf0 (fun ζ => hb0 _) hbadle hindA hFfB
    hδ0' h1 h2 (fun u hu => hτ u hu)
  refine C5_int Lg R m U N lab r hcoer hN hd hlab hCz hP hCoer hδ0 hC3 J hj2 hJ hFm hbm hb0 hb1 hΛ hT hF hδ hη hebar
    (θ0 := (Iu.card : ℝ) * Real.exp (2 * δ) * τ) (by positivity) ?_
  simpa [mul_assoc] using hprob

end Blk
end Lat3
end UVLean
