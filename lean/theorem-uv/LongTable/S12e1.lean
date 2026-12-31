/- Reply 28, F2 (identification of `Φ₀` and `J`): for a fixed field `x♭` the linear form
`J y = Hb(x♭, extZ y) + lb(extZ y)` satisfies `½ Q(x♭ + extZ y) = ½ Q(x♭) + J y + ½ Hb(extZ y, extZ y)`.
So `Φ₀ = ½ Q(x♭;V)` and `J = Jlin` give the integrand of `F2`.  No `sorry`. -/
import LongTable.S12d1
import LongTable.S11i3
import LongTable.S10a4

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)] (g : ℝ)

/-- the linear form `J` -/
noncomputable def Jlin (xf : Link n' → Lg.𝔤) : (Fr N n' → Lg.𝔤) →ₗ[ℝ] ℝ where
  toFun y := Ext.Hb Lg R m U xf (extZ Lg N y) + Ext.lb Lg R m g U (extZ Lg N y)
  map_add' y y' := by
    simp only [map_add]
    rw [Ext.Hb_add_right Lg R m U, Ext.lb_add]; ring
  map_smul' c y := by
    simp only [map_smul, RingHom.id_apply, smul_eq_mul]
    rw [Ext.Hb_smul_right Lg R m U, Ext.lb_smul]; ring

theorem half_Qf_split (xf : Link n' → Lg.𝔤) (y : Fr N n' → Lg.𝔤) :
    (1 / 2) * Ext.Qf Lg R m g U (xf + extZ Lg N y) =
      (1 / 2) * Ext.Qf Lg R m g U xf + Jlin Lg R m U N g xf y +
        (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y) := by
  rw [Ext.Q_decomp, Ext.Q_decomp]
  simp only [Jlin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Ext.Hb_add_left, Ext.Hb_add_right, Ext.Hb_add_right, Ext.lb_add, Ext.Hb_symm Lg R m U (extZ Lg N y) xf]
  ring


variable (lab : Cube.CS n' N → ℝ) (r : ℕ)
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

open UVLean.Lat3.Cov in
set_option maxHeartbeats 1600000 in
/-- **F5, in the form of Theorem F (one ordering).**  `I(V) = ∫ exp(-½Q(x♭ + extZ y) - Σ_z r̃_z) dy`;
`-log I(V) = ½ Q(x♭;V) + Σ_c A_c^σ + ε₂`. -/
theorem F5_Q (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (h2 : ∀ i, 2 ≤ n' i / N)
    (hlab : Function.Injective lab) (hRN4 : 4 * R + 4 ≤ N)
    (σ : Cube.CS n' N ≃ Fin (Fintype.card (Cube.CS n' N))) (hlabσ : ∀ c, lab c = ((σ c : ℕ) : ℝ))
    (E2 : LieEst2 Lg) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf) (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω)
    (xf : Link n' → Lg.𝔤) (hxf : ∀ l, ¬ isFree N l → xf l = 0)
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    {δ0 : ℝ} (hδ0 : 0 ≤ δ0)
    (hC3 : ∀ ζ : Fr N n' → Lg.𝔤,
      |Ext.Hb Lg R m U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) -
        sForm Lg R m U N lab r ζ| ≤ δ0 * sForm Lg R m U N lab r ζ)
    {j2 : ℝ} (hj2 : 0 ≤ j2)
    (hJ : ∀ y : Fr N n' → Lg.𝔤, (Jlin Lg R m U N g xf y) ^ 2 ≤ j2 * ∑ l, ‖extZ Lg N y l‖ ^ 2)
    {Λ T : ℝ} (hT : 0 ≤ T) {b1 : ℝ} (hb1 : 0 ≤ b1)
    (hrtb : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'), |Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z| ≤ b1)
    (hΛ : (Fintype.card (Site n') : ℝ) * b1 ≤ Λ)
    (hδ : Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2 ≤ 1 / 8)
    (hη : (Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * Λ + 1 - T / 8) ≤ 1 / 2)
    (hδ1 : (N : ℝ) ^ 3 * b1 ≤ 1 / 10) (hb : 3 * ((N : ℝ) ^ 3 * b1) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2 ≤ 1 / 4)
    (k0 : ℕ) :
    ∃ ε2 : ℝ, |ε2| ≤ ((Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2) * (1 + T) +
          2 * ((Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) * Real.exp (2 * Λ + 1 - T / 8))) +
        (Fintype.card (Cube.CS n' N) : ℝ) *
          (8 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) + 1) * (3 * ((N : ℝ) ^ 3 * b1) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2)) ^ (k0 + 1) ∧
      -Real.log (∫ y, Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xf + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xf + extZ Lg N y) z))) =
        (1 / 2) * Ext.Qf Lg R m g U xf + ∑ c, (-Real.log (Zcell Lg R m U N lab r hN hd hlab c) -
          Cluster.lam (Gauss.gam MeasureTheory.volume (sForm Lg R m U N lab r))
            (tC Lg R m U N lab r hcoer jf ω g xf) c (Cluster.pred σ c ∩ ballC N r k0 c)) + ε2 := by
  obtain ⟨ε2, h1, h2'⟩ := F5 Lg R m U N lab r hcoer hN hd h4 h2 hlab hRN4 σ hlabσ E2 jf hjf ω hω g xf hxf hCz hP hCoer hδ0 hC3
    (Jlin Lg R m U N g xf) hj2 hJ (Φ0 := (1 / 2) * Ext.Qf Lg R m g U xf) hT hb1 hrtb hΛ hδ hη hδ1 hb k0
  refine ⟨ε2, h1, ?_⟩
  have e : ∀ y : Fr N n' → Lg.𝔤, Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xf + extZ Lg N y))) =
      Real.exp (-((1 / 2) * Ext.Qf Lg R m g U xf + Jlin Lg R m U N g xf y +
        (1 / 2) * Ext.Hb Lg R m U (extZ Lg N y) (extZ Lg N y))) := fun y => by
    rw [half_Qf_split]
  simp_rw [e]
  exact h2'

end Blk
end Lat3
end UVLean
