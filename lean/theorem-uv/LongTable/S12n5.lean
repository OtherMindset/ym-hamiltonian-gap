/- Reply 31, property 1 of `Ψ`: `|A_c^σ(V) − [−log Z_c(V) + E_γ Σ_{z∈c} r̃_z]| ≤ 162Δδ² + 2δ²`, `δ = N³ b₁`, `Δ = (4r+9)³`.
No `sorry`. -/
import LongTable.S12n4
import LongTable.S12k9

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]

set_option maxHeartbeats 1600000 in
theorem A_first_order (lab : Cube.CS n' N → ℝ) (r : ℕ)
    (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
    (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (h2 : ∀ i, 2 ≤ n' i / N)
    (hlab : Function.Injective lab) (hRN4 : 4 * R + 4 ≤ N) (E2 : LieEst2 Lg) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf)
    (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) (g : ℝ)
    (xf : Link n' → Lg.𝔤) (hxf : ∀ l, ¬ isFree N l → xf l = 0)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    {b1 : ℝ} (hb1 : 0 ≤ b1)
    (hrtb : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'), |Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z| ≤ b1)
    (hδ : (N : ℝ) ^ 3 * b1 ≤ 1 / 10)
    (hx : ((4 * r + 9 : ℕ) ^ 3 : ℝ) * ((N : ℝ) ^ 3 * b1) ≤ 1)
    (σ : Cube.CS n' N ≃ Fin (Fintype.card (Cube.CS n' N))) (k0 : ℕ) (c : Cube.CS n' N) :
    |Acell Lg N R m U lab r hcoer hN hd hlab jf ω g xf σ k0 c -
        (-Real.log (Zcell Lg R m U N lab r hN hd hlab c) +
          ∫ ζ, rhoC Lg R m U N lab r hcoer jf ω g xf c ζ
            ∂(Gauss.gam MeasureTheory.volume (sForm Lg R m U N lab r)))| ≤
      162 * ((4 * r + 9 : ℕ) ^ 3 : ℝ) * ((N : ℝ) ^ 3 * b1) ^ 2 + 2 * ((N : ℝ) ^ 3 * b1) ^ 2 := by
  have hPD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  have := Gauss.gam_prob MeasureTheory.volume hPD
  set δ := (N : ℝ) ^ 3 * b1 with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  set μ := Gauss.gam MeasureTheory.volume (sForm Lg R m U N lab r) with hμ
  have hbd := tC_bd Lg R m U N lab r hcoer hN hd jf ω g xf hb1 hrtb
  have hI := indepAdj_tC Lg R m U N lab r hcoer hN hd h4 h2 hlab hRN4 E2 jf hjf ω hω g xf hxf hCz hP hCoer
  have hS : c ∉ Cluster.pred σ c ∩ ballC N r k0 c := by
    intro h
    have := (Finset.mem_inter.1 h).1
    simp [Cluster.pred] at this
  have hΔ1 : 1 ≤ (4 * r + 9) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have key := Cluster.first_order_adj (μ := μ) (t := tC Lg R m U N lab r hcoer jf ω g xf) (δ := δ) hδ0
    (fun c => tC_meas Lg R m U N lab r hcoer E2 jf hjf ω hω g xf c) hbd hI ((4 * r + 9) ^ 3)
    hΔ1 (fun s => adjC_deg (n' := n') N r s) (by exact_mod_cast hx) hS
  have hρb : ∀ ζ, |rhoC Lg R m U N lab r hcoer jf ω g xf c ζ| ≤ δ :=
    fun ζ => rhoC_bd Lg R m U N lab r hcoer hN hd jf ω g xf hb1 hrtb c ζ
  have hlog := Cluster.log_exp_neg_avg μ _ (rhoC_meas Lg R m U N lab r hcoer E2 jf hjf ω hω g xf c) hδ0 hδ hρb
  unfold Acell
  have e : ∫ ζ, tC Lg R m U N lab r hcoer jf ω g xf c ζ ∂μ =
      ∫ ζ, Real.exp (-(rhoC Lg R m U N lab r hcoer jf ω g xf c ζ)) ∂μ := rfl
  rw [e] at key
  set L := Cluster.lam μ (tC Lg R m U N lab r hcoer jf ω g xf) c (Cluster.pred σ c ∩ ballC N r k0 c)
  set I := ∫ ζ, rhoC Lg R m U N lab r hcoer jf ω g xf c ζ ∂μ
  set Lg' := Real.log (∫ ζ, Real.exp (-(rhoC Lg R m U N lab r hcoer jf ω g xf c ζ)) ∂μ)
  have : -Real.log (Zcell Lg R m U N lab r hN hd hlab c) - L -
      (-Real.log (Zcell Lg R m U N lab r hN hd hlab c) + I) = -(L + I) := by ring
  rw [this, abs_neg]
  have h3 : |L + I| ≤ |L - Lg'| + |Lg' + I| := by
    have : L + I = (L - Lg') + (Lg' + I) := by ring
    rw [this]; exact abs_add_le _ _
  push_cast at key ⊢
  linarith

end Blk
end Lat3
end UVLean
