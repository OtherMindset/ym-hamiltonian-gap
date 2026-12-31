/- Reply 28, F1 (lattice part): the cell factors `t_c = exp(-Σ_{z in cell c} r̃_z(x♭ + extZ(𝔅ζ)))`, their bounds
`e^{-δ} ≤ t_c ≤ e^{δ}` with `δ = N³ b₁`, the product formula `Π_c t_c = exp(-Σ_z r̃_z)`, the adjacency
`cdc c c' ≤ 2r+4`, the degree bound `Δ = (4r+9)³` and `IndepAdj` for the Gaussian law `gam(sForm)`.  No `sorry`. -/
import LongTable.S12c1
import LongTable.S11x11
import LongTable.S11x7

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

/-- `ρ_c(ζ) = Σ_{z in cell c} r̃_z(x♭ + extZ(𝔅 ζ))` -/
noncomputable def rhoC (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ) (xf : Link n' → Lg.𝔤)
    (c : Cube.CS n' N) (ζ : Fr N n' → Lg.𝔤) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : Site n' => csS (n := cn n' N) N z = c),
    Ext.rtz Lg N jf m ω g U (xf + extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) z

/-- `t_c = e^{-ρ_c}` -/
noncomputable def tC (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ) (xf : Link n' → Lg.𝔤)
    (c : Cube.CS n' N) (ζ : Fr N n' → Lg.𝔤) : ℝ :=
  Real.exp (-(rhoC Lg R m U N lab r hcoer jf ω g xf c ζ))

/-- adjacency of cells: `c ≠ c'`, `cdc ≤ 2r+4` -/
def adjC (N : ℕ) [∀ i, NeZero (n' i / N)] (r : ℕ) (c c' : Cube.CS n' N) : Prop :=
  c ≠ c' ∧ Cube.cdc c c' ≤ 2 * r + 4

include hcoer

theorem rhoC_meas (E2 : LieEst2 Lg) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf) (ω : (CubeLink R → G) → ℝ)
    (hω : Measurable ω) (g : ℝ) (xf : Link n' → Lg.𝔤) (c : Cube.CS n' N) :
    Measurable (rhoC Lg R m U N lab r hcoer jf ω g xf c) := by
  have hBc : Continuous (Bmap Lg R m U N lab r hcoer) := (Bmap Lg R m U N lab r hcoer).continuous_of_finiteDimensional
  have hextc : Continuous (extZ Lg N) := (extZ (n' := n') Lg N).continuous_of_finiteDimensional
  refine Finset.measurable_sum _ fun z _ => ?_
  exact ((Ext.measurable_rtz Lg E2 N jf hjf m ω hω g U z).comp (continuous_const.add hextc).measurable).comp hBc.measurable

theorem tC_meas (E2 : LieEst2 Lg) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf) (ω : (CubeLink R → G) → ℝ)
    (hω : Measurable ω) (g : ℝ) (xf : Link n' → Lg.𝔤) (c : Cube.CS n' N) :
    Measurable (tC Lg R m U N lab r hcoer jf ω g xf c) :=
  Real.measurable_exp.comp (rhoC_meas Lg R m U N lab r hcoer E2 jf hjf ω hω g xf c).neg

theorem rhoC_bd (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ)
    (xf : Link n' → Lg.𝔤) {b1 : ℝ} (hb1 : 0 ≤ b1)
    (hrtb : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'), |Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z| ≤ b1)
    (c : Cube.CS n' N) (ζ : Fr N n' → Lg.𝔤) :
    |rhoC Lg R m U N lab r hcoer jf ω g xf c ζ| ≤ (N : ℝ) ^ 3 * b1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun z _ => hrtb (Bmap Lg R m U N lab r hcoer ζ) z).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast block_card (n' := n') N hN hd c) hb1

theorem tC_bd (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ)
    (xf : Link n' → Lg.𝔤) {b1 : ℝ} (hb1 : 0 ≤ b1)
    (hrtb : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'), |Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z| ≤ b1)
    (c : Cube.CS n' N) (ζ : Fr N n' → Lg.𝔤) :
    Real.exp (-((N : ℝ) ^ 3 * b1)) ≤ tC Lg R m U N lab r hcoer jf ω g xf c ζ ∧
      tC Lg R m U N lab r hcoer jf ω g xf c ζ ≤ Real.exp ((N : ℝ) ^ 3 * b1) := by
  have := abs_le.1 (rhoC_bd Lg R m U N lab r hcoer hN hd jf ω g xf hb1 hrtb c ζ)
  exact ⟨Real.exp_le_exp.2 (by linarith [this.2]), Real.exp_le_exp.2 (by linarith [this.1])⟩

theorem rhoC_loc (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (h2 : ∀ i, 2 ≤ n' i / N)
    (hlab : Function.Injective lab) (hRN4 : 4 * R + 4 ≤ N) (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ)
    (xf : Link n' → Lg.𝔤) (hxf : ∀ l, ¬ isFree N l → xf l = 0) (c : Cube.CS n' N) :
    Gauss.DepOn (ownerOf N lab hN hd) (Ball N (r + 2) c) (rhoC Lg R m U N lab r hcoer jf ω g xf c) := by
  intro ζ ζ' hζ
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzc : csS (n := cn n' N) N z = c := (Finset.mem_filter.1 hz).2
  exact rtz_local Lg R m U N lab r hcoer hN hd h4 h2 hlab hRN4 jf ω g xf hxf z ζ ζ' (by rw [hzc]; exact hζ)

theorem tC_loc (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (h2 : ∀ i, 2 ≤ n' i / N)
    (hlab : Function.Injective lab) (hRN4 : 4 * R + 4 ≤ N) (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ)
    (xf : Link n' → Lg.𝔤) (hxf : ∀ l, ¬ isFree N l → xf l = 0) (c : Cube.CS n' N) :
    Gauss.DepOn (ownerOf N lab hN hd) (Ball N (r + 2) c) (tC Lg R m U N lab r hcoer jf ω g xf c) := by
  intro ζ ζ' hζ
  unfold tC
  rw [rhoC_loc Lg R m U N lab r hcoer hN hd h4 h2 hlab hRN4 jf ω g xf hxf c ζ ζ' hζ]

/-- `Π_c t_c = e^{-Σ_z r̃_z}` -/
theorem prod_tC (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ) (xf : Link n' → Lg.𝔤) (ζ : Fr N n' → Lg.𝔤) :
    ∏ c, tC Lg R m U N lab r hcoer jf ω g xf c ζ =
      Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) z)) := by
  unfold tC rhoC
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  congr 2
  exact Finset.sum_fiberwise (Finset.univ : Finset (Site n')) (fun z => csS (n := cn n' N) N z)
    (fun z => Ext.rtz Lg N jf m ω g U (xf + extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) z)

omit hcoer in
theorem adjC_symm (a b : Cube.CS n' N) (h : adjC (n' := n') N r a b) : adjC (n' := n') N r b a :=
  ⟨h.1.symm, by rw [Cube.cdc_symm]; exact h.2⟩

omit hcoer in
theorem adjC_irrefl (a b : Cube.CS n' N) (h : adjC (n' := n') N r a b) : a ≠ b := h.1

omit hcoer in
theorem adjC_deg (c : Cube.CS n' N) :
    (Cluster.Nb (adjC (n' := n') N r) c).card ≤ (4 * r + 9) ^ 3 := by
  have h1 : (Cluster.Nb (adjC (n' := n') N r) c) ⊆
      Finset.univ.filter fun c' : Cube.CS n' N => Cube.cdc c c' ≤ 2 * r + 4 := by
    intro x hx
    simp only [Cluster.Nb, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  have h2 := cdc_ball_card (n' := n') N c (2 * r + 4)
  have h3 : ((Finset.univ.filter fun c' : Cube.CS n' N => Cube.cdc c c' ≤ 2 * r + 4).card : ℝ) ≤ ((4 * r + 9 : ℕ) : ℝ) ^ 3 := by
    refine h2.trans (le_of_eq ?_)
    push_cast; ring
  have h4 : (Finset.univ.filter fun c' : Cube.CS n' N => Cube.cdc c c' ≤ 2 * r + 4).card ≤ (4 * r + 9) ^ 3 := by
    exact_mod_cast h3
  exact (Finset.card_le_card h1).trans h4

theorem indepAdj_tC (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (h2 : ∀ i, 2 ≤ n' i / N)
    (hlab : Function.Injective lab) (hRN4 : 4 * R + 4 ≤ N) (E2 : LieEst2 Lg) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf)
    (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) (g : ℝ)
    (xf : Link n' → Lg.𝔤) (hxf : ∀ l, ¬ isFree N l → xf l = 0)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x) :
    Cluster.IndepAdj (adjC (n' := n') N r)
      (Gauss.gam MeasureTheory.volume (sForm Lg R m U N lab r)) (tC Lg R m U N lab r hcoer jf ω g xf) := by
  have hPD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  refine Gauss.indepAdj_gam MeasureTheory.volume (ownerOf N lab hN hd) hPD ?_
    (tC Lg R m U N lab r hcoer jf ω g xf) (tC_meas Lg R m U N lab r hcoer E2 jf hjf ω hω g xf) (Ball N (r + 2))
    (tC_loc Lg R m U N lab r hcoer hN hd h4 h2 hlab hRN4 jf ω g xf hxf) (adjC (n' := n') N r) ?_
  · intro A B hAB f h hf hh Cf Ch hfb hhb hfA hhB
    exact Eav_sForm_indep Lg R m U N lab r hcoer hN hd hlab hCz hP hCoer A B hAB f h hf hh Cf Ch hfb hhb hfA hhB
  · intro a b hab hna
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rw [mem_Ball] at hxa hxb
    apply hna
    refine ⟨hab, ?_⟩
    have := Cube.cdc_tri a x b
    rw [Cube.cdc_symm a x] at this
    omega

end Blk
end Lat3
end UVLean
