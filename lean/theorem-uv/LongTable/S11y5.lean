/- Reply 27, item 2: the concrete V-dependence of `log Z_c`.  No `sorry`.
If `W = V^k` is `t`-close to `1` near `{c} ∪ S_c` (`hgood`), then `|log Z_c(V) − log Z_c(1)| ≤ (d_c/2)|log(1−δ)|`,
`δ = 432 M |Bx R| C (t+3Rt) |Sup_c| Cz`. -/
import LongTable.S11y4

open scoped Classical
open MeasureTheory Module

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

theorem gact_inv_gact' (k : Site n' → G) (V : Conf n' G) :
    gact (fun z => (k z)⁻¹) (gact k V) = V := by
  funext l
  simp [gact, mul_assoc]

theorem logZc_conc (E : LieEst Lg) (M : ℝ) (hm : ∀ I J d, |m I J d| ≤ M) (t : ℝ) (ht : 0 ≤ t)
    (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (c : Cube.CS n' N)
    (V : Conf n' G) (k : Site n' → G)
    (hgood : ∀ l ∈ SupC N lab r c, ∀ e ∈ Bx (R + 1), ∀ ν, Lg.dist1 (gact k V (l.1 + dsp n' e, ν)) ≤ t)
    {Cz : ℝ} (hCz : 0 < Cz)
    (hP1 : ∀ y, 0 ≤ Ext.Hb Lg R m (1 : Conf n' G) y y)
    (hP2 : ∀ y, 0 ≤ Ext.Hb Lg R m (gact k V) y y)
    (hCoer1 : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m (1 : Conf n' G) x x)
    (hCoer2 : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m (gact k V) x x)
    {δ : ℝ} (hδ : 432 * M * (Bx R).card * E.C * (t + 3 * R * t) * ((SupC N lab r c).card : ℝ) * Cz ≤ δ)
    (hK : 0 ≤ 432 * M * (Bx R).card * E.C * (t + 3 * R * t)) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hcoer₂ : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m (gact k V) y y)
    (hcoer₁ : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m (1 : Conf n' G) y y) :
    |Real.log (Gauss.Zg (Measure.pi fun _ : {f : Fr N n' // ownerOf N lab hN hd f = c} => (volume : Measure Lg.𝔤))
          (aBlock Lg R m V N lab r hN hd hlab c)) -
      Real.log (Gauss.Zg (Measure.pi fun _ : {f : Fr N n' // ownerOf N lab hN hd f = c} => (volume : Measure Lg.𝔤))
          (aBlock Lg R m (1 : Conf n' G) N lab r hN hd hlab c))| ≤
      (Module.finrank ℝ ({f : Fr N n' // ownerOf N lab hN hd f = c} → Lg.𝔤) : ℝ) / 2 * |Real.log (1 - δ)| := by
  have hcmp := fun ζ y hy => hcmp_of_good Lg R m (gact k V) N lab r E M hm t ht hN hd c hgood hCz hCoer1 hδ hK hδ1 ζ y hy
  have h := logZc_close Lg R m N lab r (c := c) (1 : Conf n' G) (gact k V) hN hd hlab hcoer₁ hcoer₂ hCz hP1 hP2 hCoer1 hCoer2
    hδ0 hδ1 hcmp
  -- gauge invariance
  have hcV : ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m V y y := by
    have := hcoer_gauge Lg R m (gact k V) N (Sc N lab r c) (fun z => (k z)⁻¹) (hcoer₂ c)
    rw [gact_inv_gact'] at this
    exact this
  have hz := Zg_gauge Lg R m V N lab r hN hd hlab c k hcV
  rw [← hz]
  exact h

end Blk
end Lat3
end UVLean
