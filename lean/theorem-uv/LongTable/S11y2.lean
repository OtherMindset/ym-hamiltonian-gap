/- Reply 27, item 2: `Z_c(V^k) = Z_c(V)`.  No `sorry`. -/
import LongTable.S11y1

open scoped Classical
open MeasureTheory Module

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

/-- `ξ ↦ Ad_k ξ` on the free coordinates owned by `c` -/
noncomputable def adFib (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (c : Cube.CS n' N) (k : Site n' → G)
    (ξ : {f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤) :
    {f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤 := fun f => Lg.Ad (k f.1.1.1) (ξ f)

theorem extZ_extF_adFib (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (c : Cube.CS n' N)
    (k : Site n' → G) (ξ : {f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤) :
    extZ Lg N (extF Lg N lab hN hd hlab c (adFib Lg N lab hN hd c k ξ)) =
      Ext.xg Lg k (extZ Lg N (extF Lg N lab hN hd hlab c ξ)) := by
  funext l
  by_cases h : isFree N l
  · by_cases h2 : ownerOf N lab hN hd ⟨l, h⟩ = c
    · simp [extZ, extF, adFib, Ext.xg, h, h2]
    · simp [extZ, extF, Ext.xg, h, h2]
  · simp [extZ, Ext.xg, h]

theorem aBlock_gauge (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (c : Cube.CS n' N)
    (k : Site n' → G)
    (hcoer : ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
    (ξ : {f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤) :
    aBlock Lg R m (gact k U) N lab r hN hd hlab c (adFib Lg N lab hN hd c k ξ) =
      aBlock Lg R m U N lab r hN hd hlab c ξ := by
  unfold aBlock
  rw [extZ_extF_adFib, Ec_gauge_fine Lg R m U N lab r k hcoer, Ext.Hb_gauge]

theorem Zg_gauge (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (c : Cube.CS n' N)
    (k : Site n' → G)
    (hcoer : ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y) :
    Gauss.Zg (Measure.pi fun _ : {f : Fr N n' // ownerOf N lab hN hd f = c} => (volume : Measure Lg.𝔤))
        (aBlock Lg R m (gact k U) N lab r hN hd hlab c) =
      Gauss.Zg (Measure.pi fun _ : {f : Fr N n' // ownerOf N lab hN hd f = c} => (volume : Measure Lg.𝔤))
        (aBlock Lg R m U N lab r hN hd hlab c) := by
  let e : ({f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤) ≃ᵐ ({f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤) :=
    MeasurableEquiv.piCongrRight (fun f => (Lg.Ad (k f.1.1.1)).toHomeomorph.toMeasurableEquiv)
  have hee : (e : _ → _) = adFib Lg N lab hN hd c k := rfl
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : {f : Fr N n' // ownerOf N lab hN hd f = c} => (volume : Measure Lg.𝔤))
      (Measure.pi fun _ : {f : Fr N n' // ownerOf N lab hN hd f = c} => (volume : Measure Lg.𝔤)) := by
    refine measurePreserving_pi _ _ (fun f => ?_)
    exact (Lg.Ad (k f.1.1.1)).measurePreserving
  unfold Gauss.Zg Gauss.gw
  rw [← hmp.integral_comp' (f := e)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [hee, aBlock_gauge Lg R m U N lab r hN hd hlab c k hcoer ξ]

end Blk
end Lat3
end UVLean
