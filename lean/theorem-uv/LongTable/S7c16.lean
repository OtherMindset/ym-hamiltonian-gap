/- Section 7, job C (part 16): measurability of `E` as a function of the cube configuration.
   No `sorry`. -/
import LongTable.S7c15
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

open Finset MeasureTheory

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G]

theorem Fhol_meas (Lg : LieData G) : Measurable (Fhol Lg) := by
  unfold Fhol
  exact Measurable.ite (measurableSet_lt Lg.dist1_cont.measurable measurable_const) Lg.Log_meas measurable_const

theorem meas_extZ {W : ℕ} (p : ZP) (μ : Fin 3) : Measurable (fun c : CubeLink W → G => extZ c p μ) := by
  unfold extZ
  by_cases h : ∀ i, 0 ≤ p i
  · simp only [dif_pos h]
    unfold extC
    by_cases hc : (∀ i, ((fun i => (p i).toNat) i) ≤ W) ∧ (fun i => (p i).toNat) μ < W
    · simp only [dif_pos hc]
      exact measurable_pi_apply _
    · simp only [dif_neg hc]
      exact measurable_const
  · simp only [dif_neg h]
    exact measurable_const

theorem meas_holZ {W : ℕ} (z : ZP) (I : Fin 3) : Measurable (fun c : CubeLink W → G => holZ (extZ c) z I) := by
  unfold holZ
  exact (((meas_extZ _ _).mul (meas_extZ _ _)).mul (meas_extZ _ _).inv).mul (meas_extZ _ _).inv

theorem meas_phiZ (Lg : LieData G) {W : ℕ} (z : ZP) (i : Fin 3) :
    Measurable (fun c : CubeLink W → G => phiZ Lg (extZ c) z i) := by
  unfold phiZ
  exact ((Fhol_meas Lg).comp (meas_holZ _ _)).const_smul _

theorem meas_listprod {α : Type} {X : Type} [MeasurableSpace X] (l : List α) (f : α → X → G)
    (hf : ∀ a, Measurable (f a)) : Measurable (fun x => (l.map (fun a => f a x)).prod) := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; exact measurable_const
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf a).mul ih

theorem meas_segZ {W : ℕ} (w : ZP) (μ : Fin 3) (k : ℤ) :
    Measurable (fun c : CubeLink W → G => segZ (extZ c) w μ k) := by
  unfold segZ
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    exact meas_listprod _ (fun j : ℕ => fun c : CubeLink W → G => extZ c (w + j • eZ μ) μ) (fun j => meas_extZ _ _)
  · simp only [hk, ↓reduceIte]
    exact meas_listprod _ (fun j : ℕ => fun c : CubeLink W → G => (extZ c (w - (j + 1) • eZ μ) μ)⁻¹)
      (fun j => (meas_extZ _ _).inv)

theorem meas_rawZ {W : ℕ} (z d : ZP) : Measurable (fun c : CubeLink W → G => rawZ (extZ c) z d) := by
  unfold rawZ
  exact ((meas_segZ _ _ _).mul (meas_segZ _ _ _)).mul (meas_segZ _ _ _)

theorem meas_TstZ {W : ℕ} (z d : ZP) : Measurable (fun c : CubeLink W → G => TstZ (extZ c) z d) := by
  classical
  unfold TstZ
  by_cases h : lexPos d
  · simp only [h, ↓reduceIte]; exact meas_rawZ _ _
  · simp only [h, ↓reduceIte]; exact (meas_rawZ _ _).inv

theorem meas_PZ (Lg : LieData G) (E2 : LieEst2 Lg) {W : ℕ} (z : ZP) (i j : Fin 3) (d : ZP) :
    Measurable (fun c : CubeLink W → G => PZ Lg (extZ c) z i j d) := by
  haveI : ProperSpace Lg.𝔤 := FiniteDimensional.proper ℝ Lg.𝔤
  unfold PZ
  refine Measurable.inner (meas_phiZ Lg _ _) ?_
  have : Measurable (fun p : G × Lg.𝔤 => Lg.Ad p.1 p.2) := E2.Ad_cont.measurable
  exact this.comp ((meas_TstZ _ _).prodMk (meas_phiZ Lg _ _))

theorem meas_Ec (Lg : LieData G) (E2 : LieEst2 Lg) (R W : ℕ) (τ σ : Fin 3 → ZP → ℝ)
    (hτ : ∀ i d, τ i d ≠ 0 → d ∈ Bx R) (hσ : ∀ j d, σ j d ≠ 0 → d ∈ Bx R) (q : ZP) :
    Measurable (Ec Lg τ σ W q) := by
  have e : Ec Lg τ σ W q = fun c =>
      (∑ i, ∑ d ∈ Bx R, τ i d * ∑ j, (PZ Lg (extZ c) (q - d) i j (d + eZ j) - PZ Lg (extZ c) (q - d) i j d))
      - ∑ j, ∑ d ∈ Bx R, σ j d * ∑ i, (PZ Lg (extZ c) (q + eZ i) i j (d - eZ i) - PZ Lg (extZ c) q i j d) := by
    funext c
    unfold Ec EZ
    exact EP_box τ σ R _ q hτ hσ
  rw [e]
  refine Measurable.sub ?_ ?_
  · refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun d _ =>
      measurable_const.mul (Finset.measurable_sum _ (fun j _ =>
        (meas_PZ Lg E2 _ _ _ _).sub (meas_PZ Lg E2 _ _ _ _)))))
  · refine Finset.measurable_sum _ (fun j _ => Finset.measurable_sum _ (fun d _ =>
      measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
        (meas_PZ Lg E2 _ _ _ _).sub (meas_PZ Lg E2 _ _ _ _)))))

end Cube7
end Lat3
end UVLean
