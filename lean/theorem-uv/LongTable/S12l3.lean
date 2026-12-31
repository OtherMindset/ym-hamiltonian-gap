/- Reply 30, property 2 of Ψ, part 3: gauge invariance of `ZP`, `λ_c`, `A_c^σ` on one torus.  No `sorry`. -/
import LongTable.S12l2
import LongTable.S12k9
import LongTable.S11v2

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Gauss
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E)

theorem Zg_equiv (e : E ≃ᵐ E) (hmp : MeasurePreserving e μ μ) (a a' : E → ℝ) (ha : ∀ x, a' (e x) = a x) :
    Zg μ a' = Zg μ a := by
  unfold Zg gw
  rw [← hmp.integral_comp' (f := e)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [ha])

theorem Eav_equiv (e : E ≃ᵐ E) (hmp : MeasurePreserving e μ μ) (a a' f f' : E → ℝ) (ha : ∀ x, a' (e x) = a x)
    (hf : ∀ x, f' (e x) = f x) : Eav μ a' f' = Eav μ a f := by
  have hZ := Zg_equiv μ e hmp a a' ha
  unfold Eav
  rw [hZ, ← hmp.integral_comp' (f := e)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hf, gw, ha]

end Gauss

namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

noncomputable def adFrE (k : Site n' → G) : (Fr N n' → Lg.𝔤) ≃ᵐ (Fr N n' → Lg.𝔤) :=
  MeasurableEquiv.piCongrRight (fun f => (Lg.Ad (k f.1.1)).toHomeomorph.toMeasurableEquiv)

theorem adFrE_mp (k : Site n' → G) :
    MeasurePreserving (adFrE Lg N k) (volume : Measure (Fr N n' → Lg.𝔤)) volume := by
  show MeasurePreserving _ (Measure.pi fun _ => (volume : Measure Lg.𝔤)) (Measure.pi fun _ => (volume : Measure Lg.𝔤))
  refine measurePreserving_pi _ _ (fun f => ?_)
  exact (Lg.Ad (k f.1.1)).measurePreserving

theorem adFrE_apply (k : Site n' → G) (ζ : Fr N n' → Lg.𝔤) : adFrE Lg N k ζ = adFr Lg N k ζ := rfl

variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

theorem sForm_gauge (k : Site n' → G)
    (hcoer' : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m (gact k U) y y)
    (ζ : Fr N n' → Lg.𝔤) :
    sForm Lg R m (gact k U) N lab r (adFr Lg N k ζ) = sForm Lg R m U N lab r ζ := by
  unfold sForm
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [extZ_adFr, Ec_gauge_fine Lg R m U N lab r k (hcoer c), Ext.Hb_gauge]

variable (hN : 0 < N) (hd : ∀ i, N ∣ n' i)
include hN hd

theorem ZP_gauge (jf : Lg.𝔤 → ℝ) (hjf : ∀ h X, jf (Lg.Ad h X) = jf X)
    (ω : (CubeLink R → G) → ℝ) (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (g : ℝ)
    (xf : Link n' → Lg.𝔤) (k : Site n' → G)
    (hcoer' : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m (gact k U) y y)
    {Cz Cz' : ℝ} (hCz : 0 < Cz) (hCz' : 0 < Cz') (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hP' : ∀ y, 0 ≤ Ext.Hb Lg R m (gact k U) y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) → ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    (hCoer' : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz' * Ext.Hb Lg R m (gact k U) x x) (S : Finset (Cube.CS n' N)) :
    Cluster.ZP (Gauss.gam MeasureTheory.volume (sForm Lg R m (gact k U) N lab r))
        (tC Lg R m (gact k U) N lab r hcoer' jf ω g (Ext.xg Lg k xf)) S =
      Cluster.ZP (Gauss.gam MeasureTheory.volume (sForm Lg R m U N lab r))
        (tC Lg R m U N lab r hcoer jf ω g xf) S := by
  have PD := sForm_PD Lg R m U N lab r hcoer hN hd hCz hP hCoer
  have PD' := sForm_PD Lg R m (gact k U) N lab r hcoer' hN hd hCz' hP' hCoer'
  unfold Cluster.ZP
  rw [Gauss.gam_integral _ PD', Gauss.gam_integral _ PD]
  exact Gauss.Eav_equiv _ (adFrE Lg N k) (adFrE_mp Lg N k) _ _ _ _
    (fun ζ => sForm_gauge Lg R m U N lab r hcoer k hcoer' ζ)
    (fun ζ => Finset.prod_congr rfl fun c _ => tC_gauge Lg R m U N lab r hcoer jf hjf ω hω g xf k hcoer' c ζ)

theorem Acell_gauge (hlab : Function.Injective lab) (jf : Lg.𝔤 → ℝ) (hjf : ∀ h X, jf (Lg.Ad h X) = jf X)
    (ω : (CubeLink R → G) → ℝ) (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (g : ℝ)
    (xf : Link n' → Lg.𝔤) (k : Site n' → G)
    (hcoer' : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m (gact k U) y y)
    {Cz Cz' : ℝ} (hCz : 0 < Cz) (hCz' : 0 < Cz') (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y)
    (hP' : ∀ y, 0 ≤ Ext.Hb Lg R m (gact k U) y y)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) → ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x)
    (hCoer' : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz' * Ext.Hb Lg R m (gact k U) x x)
    (σ : Cube.CS n' N ≃ Fin (Fintype.card (Cube.CS n' N))) (k0 : ℕ) (c : Cube.CS n' N) :
    Acell Lg N R m (gact k U) lab r hcoer' hN hd hlab jf ω g (Ext.xg Lg k xf) σ k0 c =
      Acell Lg N R m U lab r hcoer hN hd hlab jf ω g xf σ k0 c := by
  unfold Acell Zcell
  rw [Zg_gauge Lg R m U N lab r hN hd hlab c k (hcoer c)]
  unfold Cluster.lam
  rw [ZP_gauge Lg R m U N lab r hcoer hN hd jf hjf ω hω g xf k hcoer' hCz hCz' hP hP' hCoer hCoer',
    ZP_gauge Lg R m U N lab r hcoer hN hd jf hjf ω hω g xf k hcoer' hCz hCz' hP hP' hCoer hCoer']

end Blk
end Lat3
end UVLean
