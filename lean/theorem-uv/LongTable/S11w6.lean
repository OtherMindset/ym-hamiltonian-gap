/- Reply 27 §3, fact 1 (part 3): `r_z` and `r̃_z` are measurable in `x`. No `sorry`. -/
import LongTable.S11w5
import LongTable.S10i4

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  {n : Tor} [∀ i, NeZero (n i)] (Lg : LieData G)

theorem measurable_Uxv (g : ℝ) (v : Conf n G) : Measurable fun x : Link n → Lg.𝔤 => Uxv Lg g v x :=
  measurable_pi_iff.2 fun l =>
    (Lg.expo_cont.measurable.comp ((measurable_pi_apply l).const_smul g)).mul_const (v l)

theorem measurable_Lc (g : ℝ) (v : Conf n G) (z : Site n) (I : Fin 3) :
    Measurable fun x : Link n → Lg.𝔤 => Lc Lg g v x z I := by
  unfold Lc L0
  have hA : ∀ (h : G) (l : Link n), Measurable fun x : Link n → Lg.𝔤 => Lg.Ad h (x l) := fun h l =>
    (Lg.Ad h).continuous.measurable.comp (measurable_pi_apply l)
  exact ((((measurable_pi_apply _).add (hA _ _)).sub (hA _ _)).sub (measurable_pi_apply _)).add measurable_const

open Classical in
theorem measurable_rz (E2 : LieEst2 Lg) {R : ℕ} (N : ℕ) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) (g : ℝ) (v : Conf n G)
    (z : Site n) : Measurable fun x : Link n → Lg.𝔤 => rz Lg N jf m ω g v x z := by
  unfold rz
  have hU := measurable_Uxv Lg g v (n := n)
  refine Measurable.sub (Measurable.add ?_ ((measurable_omegaAt ω hω z).comp hU)) ?_
  · refine Finset.measurable_sum _ fun I _ => Finset.measurable_sum _ fun J _ =>
      Finset.measurable_sum _ fun d _ => Measurable.sub ?_ ?_
    · refine Measurable.const_mul (Measurable.const_mul ?_ _) _
      refine Measurable.inner ((measurable_Fch Lg z I).comp hU) ?_
      have hA : Measurable (fun p : G × Lg.𝔤 => Lg.Ad p.1 p.2) := E2.Ad_cont.measurable
      exact hA.comp (((measurable_Tst z d).comp hU).prodMk ((measurable_Fch Lg _ J).comp hU))
    · refine Measurable.const_mul (Measurable.const_mul ?_ _) _
      refine Measurable.inner (measurable_Lc Lg g v z I) ?_
      exact (Lg.Ad (Tst v z d)).continuous.measurable.comp (measurable_Lc Lg g v _ J)
  · refine Finset.measurable_sum _ fun μ _ => ?_
    refine Measurable.ite (p := fun _ : Link n → Lg.𝔤 => Blk.isFree N (z, μ)) (MeasurableSet.const _) ?_ measurable_const
    exact (Real.measurable_log.comp (hjf.comp (((measurable_pi_apply (z, μ)).const_smul g))))

open Classical in
theorem measurable_rtz (E2 : LieEst2 Lg) {R : ℕ} (N : ℕ) (jf : Lg.𝔤 → ℝ) (hjf : Measurable jf)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) (g : ℝ) (v : Conf n G)
    (z : Site n) : Measurable fun x : Link n → Lg.𝔤 => rtz Lg N jf m ω g v x z := by
  unfold rtz
  refine Measurable.ite ?_ (measurable_rz Lg E2 N jf hjf m ω hω g v z) measurable_const
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun e => MeasurableSet.iInter fun he => MeasurableSet.iInter fun ν => ?_
  by_cases hf : Blk.isFree N (z + dsp n e, ν)
  · simp only [hf, Set.iInter_true]
    exact measurableSet_le ((measurable_pi_apply (X := fun _ : Link n => Lg.𝔤) (z + dsp n e, ν)).norm) measurable_const
  · simp [hf]

end Ext
end Lat3
end UVLean
