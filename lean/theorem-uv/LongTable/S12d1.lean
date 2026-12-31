/- Reply 28, F3 to F5 on the lattice, for one ordering `σ` of the cells (label `lab c = σ c`):
`-log I(V) = Φ₀ + Σ_c A_c^σ + ε₂`, `A_c^σ = -log Z_c - λ_c(P_c ∩ Ball(ϱ₁,c))`, `ϱ₁ = k₀(2r+4)`,
`|ε₂| ≤ |ε₁| + |cells| β^{k₀+1}`, `β = 8(Δ+1)·3δΔ²` (= `24(Δ+1)Δ²δ`), `Δ = (4r+9)³`, `δ = N³ b₁`.  No `sorry`. -/
import LongTable.S12b1
import LongTable.S12c3
import LongTable.S11u11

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

/-- graph distance `≤ k` in `adjC` implies `cdc ≤ k (2r+4)` -/
theorem reach_cdc (k : ℕ) (c d : Cube.CS n' N) (h : Cluster.Reach (adjC (n' := n') N r) k c d) :
    Cube.cdc c d ≤ k * (2 * r + 4) := by
  induction k generalizing d with
  | zero =>
    simp only [Cluster.Reach] at h; rw [h]
    have := cdc_self (n' := n') N c
    simp [this]
  | succ k ih =>
    rcases h with h | ⟨y, hy, hyx⟩
    · have := ih d h; nlinarith
    · have h1 := ih y hy
      have h2 := hyx.2
      have := Cube.cdc_tri c y d
      nlinarith

/-- the ball of cells used in F4 -/
noncomputable def ballC (k0 : ℕ) (c : Cube.CS n' N) : Finset (Cube.CS n' N) :=
  Finset.univ.filter fun c' => Cube.cdc c c' ≤ k0 * (2 * r + 4)

variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

set_option maxHeartbeats 1600000 in
/-- **F5 for one ordering.** -/
theorem F5 (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (h2 : ∀ i, 2 ≤ n' i / N)
    (hlab : Function.Injective lab) (hRN4 : 4 * R + 4 ≤ N)
    (σ : Cube.CS n' N ≃ Fin (Fintype.card (Cube.CS n' N))) (hlabσ : ∀ c, lab c = ((σ c : ℕ) : ℝ))
    (E2 : LieEst2 Lg) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf) (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) (g : ℝ)
    (xf : Link n' → Lg.𝔤) (hxf : ∀ l, ¬ isFree N l → xf l = 0)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    {δ0 : ℝ} (hδ0 : 0 ≤ δ0)
    (hC3 : ∀ ζ : Fr N n' → Lg.𝔤,
      |Ext.Hb Lg R m U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) -
        sForm Lg R m U N lab r ζ| ≤ δ0 * sForm Lg R m U N lab r ζ)
    (J : (Fr N n' → Lg.𝔤) →ₗ[ℝ] ℝ) {j2 : ℝ} (hj2 : 0 ≤ j2)
    (hJ : ∀ y : Fr N n' → Lg.𝔤, (J y) ^ 2 ≤ j2 * ∑ l, ‖extZ Lg N y l‖ ^ 2)
    {Φ0 Λ T : ℝ} (hT : 0 ≤ T) {b1 : ℝ} (hb1 : 0 ≤ b1)
    (hrtb : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'), |Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z| ≤ b1)
    (hΛ : (Fintype.card (Site n') : ℝ) * b1 ≤ Λ)
    (hδ : Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2 ≤ 1 / 8)
    (hη : (Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * Λ + 1 - T / 8) ≤ 1 / 2)
    -- the cluster smallness: `δ = N³ b₁ ≤ 1/10`, `3 δ Δ² ≤ 1/4`
    (hδ1 : (N : ℝ) ^ 3 * b1 ≤ 1 / 10) (hb : 3 * ((N : ℝ) ^ 3 * b1) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2 ≤ 1 / 4)
    (k0 : ℕ) :
    ∃ ε2 : ℝ, |ε2| ≤ ((Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2) * (1 + T) +
          2 * ((Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * Λ + 1 - T / 8))) +
        (Fintype.card (Cube.CS n' N) : ℝ) *
          (8 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) + 1) * (3 * ((N : ℝ) ^ 3 * b1) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2)) ^ (k0 + 1) ∧
      -Real.log (∫ y, Real.exp (-(Φ0 + J y + (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z))) =
        Φ0 + ∑ c, (-Real.log (Zcell Lg R m U N lab r hN hd hlab c) -
          Cluster.lam (Gauss.gam MeasureTheory.volume (sForm Lg R m U N lab r))
            (tC Lg R m U N lab r hcoer jf ω g xf) c (Cluster.pred σ c ∩ ballC N r k0 c)) + ε2 := by
  have hPD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  haveI := Gauss.gam_prob MeasureTheory.volume hPD
  set μ := Gauss.gam MeasureTheory.volume (sForm Lg R m U N lab r) with hμ
  set t := tC Lg R m U N lab r hcoer jf ω g xf with ht
  have hδ0' : 0 ≤ (N : ℝ) ^ 3 * b1 := by positivity
  have hm := tC_meas Lg R m U N lab r hcoer E2 jf hjf ω hω g xf
  have hbd : ∀ c ζ, Real.exp (-((N : ℝ) ^ 3 * b1)) ≤ t c ζ ∧ t c ζ ≤ Real.exp ((N : ℝ) ^ 3 * b1) :=
    fun c ζ => tC_bd Lg R m U N lab r hcoer hN hd jf ω g xf hb1 hrtb c ζ
  have hI := indepAdj_tC Lg R m U N lab r hcoer hN hd h4 h2 hlab hRN4 E2 jf hjf ω hω g xf hxf hCz hP hCoer
  have hΔ1 : 1 ≤ 4 * r + 9 := by omega
  have hΔ1' : 1 ≤ (4 * r + 9) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hballs := Cluster.logZP_ball hδ0' hδ1 hm hbd hI (adjC_symm N r) (adjC_irrefl N r) ((4 * r + 9) ^ 3) hΔ1'
    (adjC_deg N r) hb k0 σ (ballC N r k0) (fun c d hd' => by
      have := reach_cdc N r k0 c d hd'
      simp [ballC, this])
  obtain ⟨ε1, hε1, hFI⟩ := F2 Lg R m U N lab r hcoer hN hd hlab E2 jf hjf ω hω g xf hCz hP hCoer hδ0 hC3 J hj2 hJ hT hrtb hΛ hδ hη
  have hZc : ∀ c, 0 < Zcell Lg R m U N lab r hN hd hlab c := fun c =>
    Gauss.Zg_pos MeasureTheory.volume (aBlock_PD Lg R m U N lab r hcoer hN hd hlab c hCz hP hCoer)
  have hZP : 0 < Cluster.ZP μ t Finset.univ := Cluster.ZP_pos' hδ0' hδ1 hm hbd hI _
  have hprod : 0 < ∏ c, Zcell Lg R m U N lab r hN hd hlab c := Finset.prod_pos fun c _ => hZc c
  rw [hFI]
  have hlog : Real.log (Real.exp (-Φ0) * (∏ c, Zcell Lg R m U N lab r hN hd hlab c) * Cluster.ZP μ t Finset.univ * Real.exp ε1) =
      -Φ0 + ∑ c, Real.log (Zcell Lg R m U N lab r hN hd hlab c) + Real.log (Cluster.ZP μ t Finset.univ) + ε1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) hZP.ne',
      Real.log_mul (Real.exp_pos _).ne' hprod.ne', Real.log_exp, Real.log_exp,
      Real.log_prod (fun c _ => (hZc c).ne')]
  rw [hlog]
  refine ⟨-(Real.log (Cluster.ZP μ t Finset.univ) - ∑ c, Cluster.lam μ t c (Cluster.pred σ c ∩ ballC N r k0 c)) - ε1, ?_, ?_⟩
  · calc |-(Real.log (Cluster.ZP μ t Finset.univ) - ∑ c, Cluster.lam μ t c (Cluster.pred σ c ∩ ballC N r k0 c)) - ε1|
        ≤ |-(Real.log (Cluster.ZP μ t Finset.univ) - ∑ c, Cluster.lam μ t c (Cluster.pred σ c ∩ ballC N r k0 c))| + |ε1| :=
          abs_sub _ _
      _ ≤ _ := by
        rw [abs_neg]
        have hb' : |Real.log (Cluster.ZP μ t Finset.univ) - ∑ c, Cluster.lam μ t c (Cluster.pred σ c ∩ ballC N r k0 c)| ≤
            (Fintype.card (Cube.CS n' N) : ℝ) *
              (8 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) + 1) * (3 * ((N : ℝ) ^ 3 * b1) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2)) ^ (k0 + 1) := by convert hballs
        linarith [hb', hε1]
  · rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring

end Blk
end Lat3
end UVLean
