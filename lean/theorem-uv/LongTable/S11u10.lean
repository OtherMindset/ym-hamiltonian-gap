/- Reply 25, C4: `Z(s) = Π_c Z_c` (independence by owner, reply 27 item 2). No `sorry`. -/
import LongTable.S11u9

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
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)

/-- extension by zero from the free links owned by `c` -/
noncomputable def extF (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (c : Cube.CS n' N)
    (ξ : {f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤) : Fr N n' → Lg.𝔤 :=
  fun f => if h : ownerOf N lab hN hd f = c then ξ ⟨f, h⟩ else 0

/-- the block form `a_c` on `𝔤^{own(c)}` -/
noncomputable def aBlock (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (c : Cube.CS n' N)
    (ξ : {f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤) : ℝ :=
  Ext.Hb Lg R m U (Ec Lg R m U N lab r c (extZ Lg N (extF Lg N lab hN hd hlab c ξ)))
    (Ec Lg R m U N lab r c (extZ Lg N (extF Lg N lab hN hd hlab c ξ)))

include hcoer

theorem sForm_eq_sumFib (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab)
    (ζ : Fr N n' → Lg.𝔤) :
    sForm Lg R m U N lab r ζ =
      Gauss.sumFib (ownerOf N lab hN hd) (aBlock Lg R m U N lab r hN hd hlab) ζ := by
  unfold sForm Gauss.sumFib aBlock
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : extZ Lg N (extF Lg N lab hN hd hlab c (fun f => ζ f.1)) = ownVec Lg N lab c (extZ Lg N ζ) := by
    funext l
    simp only [extZ, extF, ownVec, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hf : isFree N l
    · have hown : Own N lab c l ↔ ownerOf N lab hN hd ⟨l, hf⟩ = c := by
        constructor
        · intro ho
          exact (own_unique N lab hlab (ownerOf_own N lab hN hd ⟨l, hf⟩) ho)
        · intro e; rw [← e]; exact ownerOf_own N lab hN hd ⟨l, hf⟩
      by_cases he : ownerOf N lab hN hd ⟨l, hf⟩ = c
      · simp [hf, he, hown.2 he]
      · simp [hf, he, mt hown.1 he]
    · have : ¬ Own N lab c l := fun ho => hf ho.1
      simp [hf, this]
  rw [h, Ec_ownVec]

theorem Zg_sForm (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) :
    Gauss.Zg MeasureTheory.volume (sForm Lg R m U N lab r) =
      ∏ c : Cube.CS n' N, Gauss.Zg (Measure.pi fun _ : {f : Fr N n' // ownerOf N lab hN hd f = c} => (volume : Measure Lg.𝔤))
        (aBlock Lg R m U N lab r hN hd hlab c) := by
  have e : sForm Lg R m U N lab r = Gauss.sumFib (ownerOf N lab hN hd) (aBlock Lg R m U N lab r hN hd hlab) :=
    funext (sForm_eq_sumFib Lg R m U N lab r hcoer hN hd hlab)
  rw [e]
  exact Gauss.Zg_sumFib (ownerOf N lab hN hd) (volume : Measure Lg.𝔤) _

end Blk
end Lat3
end UVLean
