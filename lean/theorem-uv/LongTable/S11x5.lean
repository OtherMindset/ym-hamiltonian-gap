/- C5, step 3 for `sForm`: `sForm` is the diagonal of a symmetric bilinear form `sBil`, and a linear functional `ℓ` with
`ℓ² ≤ 2κ·sForm` has Gaussian tail `P(|ℓ| ≥ s) ≤ 2e^{−s²/(4κ)}` under `Eav(sForm)`. No `sorry`. -/
import LongTable.S11x2
import LongTable.S11u9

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

/-- the bilinear form of `sForm` -/
noncomputable def sBil : (Fr N n' → Lg.𝔤) →ₗ[ℝ] (Fr N n' → Lg.𝔤) →ₗ[ℝ] ℝ :=
  ∑ c : Cube.CS n' N, (HbB Lg R m U).compl₁₂ ((EcL Lg R m U N lab r hcoer c).comp (extZ Lg N))
    ((EcL Lg R m U N lab r hcoer c).comp (extZ Lg N))

theorem sBil_apply (x y : Fr N n' → Lg.𝔤) :
    sBil Lg R m U N lab r hcoer x y =
      ∑ c : Cube.CS n' N, Ext.Hb Lg R m U (Ec Lg R m U N lab r c (extZ Lg N x)) (Ec Lg R m U N lab r c (extZ Lg N y)) := by
  unfold sBil
  simp [LinearMap.sum_apply, LinearMap.compl₁₂_apply, HbB, EcL]

theorem sBil_symm (x y : Fr N n' → Lg.𝔤) : sBil Lg R m U N lab r hcoer x y = sBil Lg R m U N lab r hcoer y x := by
  rw [sBil_apply, sBil_apply]
  exact Finset.sum_congr rfl fun c _ => Ext.Hb_symm Lg R m U _ _

theorem sBil_qf : Gauss.qf (sBil Lg R m U N lab r hcoer) = sForm Lg R m U N lab r := by
  funext ζ
  unfold Gauss.qf sForm
  rw [sBil_apply]

theorem sForm_tail (hN : 0 < N) (hd : ∀ i, N ∣ n' i) {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    (ℓ : (Fr N n' → Lg.𝔤) →ₗ[ℝ] ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hℓ : ∀ ζ, ℓ ζ ^ 2 ≤ 2 * κ * sForm Lg R m U N lab r ζ) {s : ℝ} (hs : 0 ≤ s) :
    Gauss.Eav MeasureTheory.volume (sForm Lg R m U N lab r) (fun ζ => if s ≤ |ℓ ζ| then 1 else 0) ≤
      2 * Real.exp (-(s ^ 2) / (4 * κ)) := by
  have hPD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  have e := sBil_qf Lg R m U N lab r hcoer
  have hs' := sBil_symm Lg R m U N lab r hcoer
  rw [← e] at hPD
  obtain ⟨v, hv, hvv⟩ := Gauss.riesz_bound (sBil Lg R m U N lab r hcoer) hs' hPD ℓ hκ (fun y => by
    have := hℓ y; rwa [← e] at this)
  rw [← e]
  have h := Gauss.gam_tail MeasureTheory.volume (sBil Lg R m U N lab r hcoer) hs' hPD v hκ hvv hs
  convert h using 3
  rw [hv]

end Blk
end Lat3
end UVLean
