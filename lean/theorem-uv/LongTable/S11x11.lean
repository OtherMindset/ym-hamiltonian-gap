/- C5, instantiation (3): `C5_final`. The probabilistic estimate for the complement of the good set, with the
step-1/step-2 input `hGood` as a visible hypothesis. No `sorry`. -/
import LongTable.S11x10
import LongTable.S11x6
import LongTable.S11w6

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

set_option maxHeartbeats 1600000 in
theorem C5_final (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (h2 : ∀ i, 2 ≤ n' i / N)
    (hlab : Function.Injective lab) (hRN4 : 4 * R + 4 ≤ N)
    (E2 : LieEst2 Lg) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf) (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) (g : ℝ)
    (xf : Link n' → Lg.𝔤) (hxf : ∀ l, ¬ isFree N l → xf l = 0)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    {δ0 : ℝ} (hδ00 : 0 ≤ δ0) (hδ0h : δ0 ≤ 1 / 2)
    (hC3 : ∀ ζ : Fr N n' → Lg.𝔤,
      |Ext.Hb Lg R m U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) -
        sForm Lg R m U N lab r ζ| ≤ δ0 * sForm Lg R m U N lab r ζ)
    (J : (Fr N n' → Lg.𝔤) →ₗ[ℝ] ℝ) {j2 : ℝ} (hj2 : 0 ≤ j2)
    (hJ : ∀ y : Fr N n' → Lg.𝔤, (J y) ^ 2 ≤ j2 * ∑ l, ‖extZ Lg N y l‖ ^ 2)
    {Φ0 Λ T : ℝ} (hT : 0 ≤ T) {b1 : ℝ} (hb1 : 0 ≤ b1)
    (hrtb : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'), |Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z| ≤ b1)
    (hΛ : (Fintype.card (Site n') : ℝ) * b1 ≤ Λ)
    (hδ : Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2 ≤ 1 / 8)
    (hη : (Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * (Λ + Real.log 2) + 1 - T / 8) ≤ 1 / 2)
    {ebar : ℝ}
    (hebar : (Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2) * (1 + T) +
        2 * ((Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * (Λ + Real.log 2) + 1 - T / 8)) ≤ ebar)
    {κ : ℝ} (hκ : 0 < κ)
    (hA6 : ∀ x : Link n' → Lg.𝔤, 3 / (4 * κ) * Cov.sq (Ext.L0 Lg U x) ≤ Ext.Hb Lg R m U x x)
    {p s : ℝ} (hp : 0 ≤ p) (hs0 : 0 ≤ s) (hs : (finrank ℝ Lg.𝔤 : ℝ) * s ^ 2 ≤ (p / 4) ^ 2)
    (Gset : Set (Link n' → Lg.𝔤))
    (hGood : ∀ y : Fr N n' → Lg.𝔤, (∀ (z : Site n') (I : Fin 3), ‖Ext.L0 Lg U (extZ Lg N y) z I‖ ≤ p / 4) →
      xf + extZ Lg N y ∈ Gset) :
    ∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) *
        ((if xf + extZ Lg N y ∈ Gset then (0 : ℝ) else 1) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z))) ≤
      (Real.exp (2 * ebar) - 1 +
        ((Fintype.card (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) : ℝ) *
          Real.exp (2 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) * ((N : ℝ) ^ 3 * b1))) *
          (2 * Real.exp (-(s ^ 2) / (4 * κ)))) * Real.exp (2 * ebar)) *
      ∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) *
        Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z)) := by
  have hPD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  set B := Bmap Lg R m U N lab r hcoer with hB
  have hBc : Continuous B := B.continuous_of_finiteDimensional
  have hextc : Continuous (extZ Lg N) := (extZ (n' := n') Lg N).continuous_of_finiteDimensional
  -- the functions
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
  -- bad event
  set bad : (Fr N n' → Lg.𝔤) → ℝ := fun y =>
    if ∃ q : Site n' × Fin 3, p / 4 < ‖Ext.L0 Lg U (extZ Lg N y) q.1 q.2‖ then 1 else 0 with hbad
  have hbm : Measurable bad := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have : {y : Fr N n' → Lg.𝔤 | ∃ q : Site n' × Fin 3, p / 4 < ‖Ext.L0 Lg U (extZ Lg N y) q.1 q.2‖} =
        ⋃ q : Site n' × Fin 3, {y | p / 4 < ‖Ext.L0 Lg U (extZ Lg N y) q.1 q.2‖} := by
      ext y; simp
    rw [this]
    exact MeasurableSet.iUnion fun q =>
      measurableSet_lt measurable_const (measurable_norm.comp (measurable_LuE Lg U N q.1 q.2))
  have hb0 : ∀ y, 0 ≤ bad y := fun y => by simp only [hbad]; split_ifs <;> norm_num
  have hb1' : ∀ y, bad y ≤ 1 := fun y => by simp only [hbad]; split_ifs <;> norm_num
  -- cells and the factors
  set b : OrthonormalBasis (Fin (finrank ℝ Lg.𝔤)) ℝ Lg.𝔤 := stdOrthonormalBasis ℝ Lg.𝔤 with hbasis
  set ρ : Cube.CS n' N → (Fr N n' → Lg.𝔤) → ℝ := fun c ζ =>
    ∑ z ∈ Finset.univ.filter (fun z : Site n' => csS (n := cn n' N) N z = c),
      Ext.rtz Lg N jf m ω g U (xf + extZ Lg N (B ζ)) z with hρ
  have hρm : ∀ c, Measurable (ρ c) := fun c =>
    Finset.measurable_sum _ fun z _ => (hrtm z).comp hBc.measurable
  have hbb : 0 ≤ (N : ℝ) ^ 3 * b1 := by positivity
  have hρb : ∀ c ζ, |ρ c ζ| ≤ (N : ℝ) ^ 3 * b1 := fun c ζ => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ => hrtb (B ζ) z).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast block_card (n' := n') N hN hd c) hb1
  have hρD : ∀ c ζ ζ', (∀ e, ownerOf N lab hN hd e ∈ Ball N (r + 2) c → ζ e = ζ' e) → ρ c ζ = ρ c ζ' := by
    intro c ζ ζ' hζ
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzc : csS (n := cn n' N) N z = c := (Finset.mem_filter.1 hz).2
    exact rtz_local Lg R m U N lab r hcoer hN hd h4 h2 hlab hRN4 jf ω g xf hxf z ζ ζ' (by rw [hzc]; exact hζ)
  have hFfac : ∀ ζ, F (B ζ) = Real.exp (-(∑ c ∈ (Finset.univ : Finset (Cube.CS n' N)), ρ c ζ)) := by
    intro ζ
    simp only [hFdef, hρ]
    rw [Finset.sum_fiberwise (Finset.univ : Finset (Site n')) (fun z => csS (n := cn n' N) N z)
      (fun z => Ext.rtz Lg N jf m ω g U (xf + extZ Lg N (B ζ)) z)]
  -- the covering
  set ind : (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) → (Fr N n' → Lg.𝔤) → ℝ := fun u ζ =>
    if s ≤ |ellu Lg R m U N lab r hcoer b u.1 u.2.1 u.2.2 ζ| then 1 else 0 with hind
  have hindm : ∀ u, Measurable (ind u) := fun u => by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le measurable_const
      (continuous_abs.comp (LinearMap.continuous_of_finiteDimensional _)).measurable
  have hind0 : ∀ u ζ, 0 ≤ ind u ζ := fun u ζ => by simp only [hind]; split_ifs <;> norm_num
  have hind1 : ∀ u ζ, ind u ζ ≤ 1 := fun u ζ => by simp only [hind]; split_ifs <;> norm_num
  have hindA : ∀ u ζ ζ', (∀ e, ownerOf N lab hN hd e ∈
      Ball N (r + 2) (csS (n := cn n' N) N u.1) → ζ e = ζ' e) → ind u ζ = ind u ζ' := by
    intro u ζ ζ' hζ
    have e : ellu Lg R m U N lab r hcoer b u.1 u.2.1 u.2.2 ζ = ellu Lg R m U N lab r hcoer b u.1 u.2.1 u.2.2 ζ' := by
      rw [ellu_apply, ellu_apply, L0B_local Lg R m U N lab r hcoer hN hd h4 h2 hlab u.1 u.2.1 ζ ζ' hζ]
    simp only [hind, e]
  have hbadle : ∀ ζ, bad (B ζ) ≤ ∑ u ∈ (Finset.univ : Finset (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤))), ind u ζ := by
    intro ζ
    by_cases h : ∃ q : Site n' × Fin 3, p / 4 < ‖Ext.L0 Lg U (extZ Lg N (B ζ)) q.1 q.2‖
    · have hb1 : bad (B ζ) = 1 := by simp only [hbad]; rw [if_pos h]
      rw [hb1]
      obtain ⟨⟨z, I⟩, hq⟩ := h
      obtain ⟨k, hk⟩ := coord_cover Lg b (Ext.L0 Lg U (extZ Lg N (B ζ)) z I) hs hp hq
      have h1 : ind (z, I, k) ζ = 1 := by
        show (if s ≤ |ellu Lg R m U N lab r hcoer b z I k ζ| then (1 : ℝ) else 0) = 1
        exact if_pos (by rw [ellu_apply]; exact hk)
      calc (1 : ℝ) = ind (z, I, k) ζ := h1.symm
        _ ≤ _ := Finset.single_le_sum (f := fun u => ind u ζ) (fun u _ => hind0 u ζ) (Finset.mem_univ _)
    · have : bad (B ζ) = 0 := by simp only [hbad]; rw [if_neg h]
      rw [this]; exact Finset.sum_nonneg fun u _ => hind0 u ζ
  have hτ : ∀ u ∈ (Finset.univ : Finset (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤))),
      Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) (ind u) ≤ 2 * Real.exp (-(s ^ 2) / (4 * κ)) := by
    intro u _
    exact sForm_tail Lg R m U N lab r hcoer hN hd hCz hP hCoer
      (ellu Lg R m U N lab r hcoer b u.1 u.2.1 u.2.2) hκ
      (fun ζ => ellu_sq Lg R m U N lab r hcoer b u.1 u.2.1 u.2.2 hκ hδ00 hδ0h hA6 hP hC3 ζ) hs0
  have hM : ∀ u : Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤),
      ((Finset.univ : Finset (Cube.CS n' N)).filter fun c => ¬ Disjoint (Ball N (r + 2) c)
        (Ball N (r + 2) (csS (n := cn n' N) N u.1))).card ≤ (4 * r + 9) ^ 3 :=
    fun u => M_count (n' := n') N r _
  have hFeq : ∀ y, F y = Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z)) := fun y => by
    simp only [hFdef]
  clear_value ρ ind bad F
  have key := C5_core (ιz := Cube.CS n' N) (ι := Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) (M := (4 * r + 9) ^ 3)
    (F := F) (bad := bad) (Cz := Cz) (δ0 := δ0) (j2 := j2) (Φ0 := Φ0) (Λ := Λ) (T := T) (ebar := ebar)
    (τ := 2 * Real.exp (-(s ^ 2) / (4 * κ)))
    Lg R m U N lab r hcoer hN hd hlab hCz hP hCoer hδ00 hC3 J hj2 hJ hFm hbm hb0 hb1' hΛ0 hT hF hδ hη hebar
    (Finset.univ : Finset (Cube.CS n' N)) ρ (fun c => Ball N (r + 2) c) hρm
    ((N : ℝ) ^ 3 * b1) hρb hρD hFfac (Finset.univ : Finset (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)))
    (fun u => Ball N (r + 2) (csS (n := cn n' N) N u.1)) ind hindm
    hind0 hind1 hindA hbadle hτ (by positivity) hM hbb
  obtain ⟨hint, hle⟩ := key
  simp only [hFeq] at hint hle
  refine le_trans ?_ (hle.trans (le_of_eq ?_))
  · refine integral_mono_of_nonneg ?_ hint ?_
    · exact Filter.Eventually.of_forall fun y => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by split_ifs <;> norm_num) (Real.exp_pos _).le)
    · refine Filter.Eventually.of_forall fun y => ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      split_ifs with hy
      · exact hb0 y
      · have : ∃ q : Site n' × Fin 3, p / 4 < ‖Ext.L0 Lg U (extZ Lg N y) q.1 q.2‖ := by
          by_contra hno
          push Not at hno
          exact hy (hGood y fun z I => hno (z, I))
        simp only [hbad]; rw [if_pos this]
  · simp only [Finset.card_univ]
