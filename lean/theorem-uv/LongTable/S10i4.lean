/- Reply 22, A5, part 4: `Φ` as a sum over `Bx R`, and its measurability. No `sorry`. -/
import LongTable.S10i3
import LongTable.Meas8a
import LongTable.S10h5
import LongTable.S7c12

open Finset MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

theorem measurable_Fhol : Measurable fun h : G => Fhol Lg h := by
  unfold Fhol
  classical
  exact Measurable.ite (measurableSet_lt Lg.dist1_cont.measurable measurable_const) Lg.Log_meas
    measurable_const

theorem measurable_Fch (z : Site n) (I : Fin 3) : Measurable fun U : Conf n G => Fch Lg U z I :=
  (measurable_Fhol Lg).comp (Stmt2.measurable_hol n z I)

theorem measurable_list_prod_map (l : List ℕ) (f : ℕ → Conf n G → G) (hf : ∀ j, Measurable (f j)) :
    Measurable fun U : Conf n G => (l.map fun j => f j U).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; exact measurable_const
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf a).mul ih

theorem measurable_seg (w : Site n) (μ : Fin 3) (k : ℤ) :
    Measurable fun U : Conf n G => seg U w μ k := by
  unfold seg
  have hp : ∀ l : Link n, Measurable fun U : Conf n G => U l := fun l => measurable_pi_apply l
  by_cases h : 0 ≤ k
  · simp only [if_pos h]
    exact measurable_list_prod_map _ (fun j U => U (w + j • ee n μ, μ)) fun j => hp _
  · simp only [if_neg h]
    exact measurable_list_prod_map _ (fun j U => (U (w - (j + 1) • ee n μ, μ))⁻¹) fun j => (hp _).inv

theorem measurable_rawPath (z : Site n) (d : Fin 3 → ℤ) :
    Measurable fun U : Conf n G => rawPath U z d := by
  unfold rawPath
  exact ((measurable_seg z 0 _).mul (measurable_seg _ 1 _)).mul (measurable_seg _ 2 _)

theorem measurable_Tst (z : Site n) (d : Fin 3 → ℤ) : Measurable fun U : Conf n G => Tst U z d := by
  unfold Tst
  classical
  split_ifs
  · exact measurable_rawPath z d
  · exact (measurable_rawPath _ _).inv

theorem measurable_omegaAt {R : ℕ} (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) (z : Site n) :
    Measurable fun U : Conf n G => omegaAt ω U z := by
  unfold omegaAt
  refine hω.comp (measurable_pi_iff.2 fun l => measurable_pi_apply _)

theorem measurable_Phi (E2 : LieEst2 Lg) {R : ℕ} (g : ℝ) (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (hm : KernelOK κ R m) (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) :
    Measurable fun U : Conf n G => Phi Lg g m ω U := by
  have hfin : ∀ (U : Conf n G) z I J, ∑ᶠ d : Fin 3 → ℤ, m I J d * inner ℝ (Fch Lg U z I)
        (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) =
      ∑ d ∈ Bx R, m I J d * inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) := by
    intro U z I J
    refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
    rw [Function.mem_support] at hd
    have : m I J d ≠ 0 := left_ne_zero_of_mul hd
    by_contra hc
    exact this (Cov.kernel_support_bx hm I J d hc)
  unfold Phi
  simp only [hfin]
  refine Measurable.add (Measurable.const_mul ?_ _) (Finset.measurable_sum _ fun z _ => measurable_omegaAt ω hω z)
  refine Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun I _ =>
    Finset.measurable_sum _ fun J _ => Finset.measurable_sum _ fun d _ => ?_
  refine Measurable.const_mul ?_ _
  refine Measurable.inner (measurable_Fch Lg z I) ?_
  have hA : Measurable (fun p : G × Lg.𝔤 => Lg.Ad p.1 p.2) := E2.Ad_cont.measurable
  exact hA.comp ((measurable_Tst z d).prodMk (measurable_Fch Lg _ J))

end Lat3
end UVLean
