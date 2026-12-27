/- Section 7, job C (part 20): `Lemma C`.  No `sorry`. -/
import LongTable.S7c19

open Finset MeasureTheory

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

theorem measurable_subC {R W : ℕ} (hRW : R ≤ W) : Measurable (subC (G := G) hRW) :=
  measurable_pi_iff.2 (fun l => measurable_pi_apply _)

/-- the new local term, with the data of the class -/
theorem classC (Lg : LieData G) (E : LieEst Lg) (E2 : LieEst2 Lg) (κ κ₁ : ℝ) (R : ℕ) (η p g ν : ℝ)
    (hp0 : 0 ≤ p) (hg0 : 0 < g) (hpg : p * g ≤ 1 / 100) (hν : 0 ≤ ν)
    (x : ClassData Lg κ R η p g)
    (τ σ : Fin 3 → ZP → ℝ) (hτ : ∀ i d, τ i d ≠ 0 → d ∈ Bx R) (hσ : ∀ j d, σ j d ≠ 0 → d ∈ Bx R)
    (hτν : ∀ i d, |τ i d| ≤ ν) (hσν : ∀ j d, |σ j d| ≤ ν)
    (hm₁ : KernelOK κ₁ (2 * R + 8) (fun I J d => x.m I J d - nulK τ σ I J d)) :
    ∃ x₁ : ClassData Lg κ₁ (2 * R + 8) (η + Kc E.C R (2 * R + 8) / 2 * ν * p ^ 3 * g) p g,
      x₁.m = (fun I J d => x.m I J d - nulK τ σ I J d) ∧
      x₁.ω = omega1 Lg (show R ≤ 2 * R + 8 by omega) p g x.ω τ σ (fun _ => ((R : ℤ) + 3)) := by
  have hRW : R ≤ 2 * R + 8 := by omega
  have hq : Marg R ((2 * R + 8 : ℕ) : ℤ) (fun _ => ((R : ℤ) + 3)) := by
    intro i; push_cast; constructor <;> omega
  have hpg0 : 0 ≤ p * g := mul_nonneg hp0 hg0.le
  refine ⟨{ m := fun I J d => x.m I J d - nulK τ σ I J d
            ω := omega1 Lg hRW p g x.ω τ σ (fun _ => ((R : ℤ) + 3))
            m_ok := hm₁
            ω_meas := ?_
            ω_gauge := ?_
            ω_inv := ?_
            ω_bound := ?_
            ω_default := ?_ }, rfl, rfl⟩
  · unfold omega1
    refine Measurable.ite (measurableSet_good Lg _ p g) ?_ measurable_const
    exact (x.ω_meas.comp (measurable_subC hRW)).add
      (measurable_const.mul (meas_Ec Lg E2 R _ τ σ hτ hσ _))
  · intro h c
    unfold omega1
    by_cases hg : GoodC Lg (2 * R + 8) p g c
    · have hg' : GoodC Lg (2 * R + 8) p g (gactC h c) := (GoodC_gact Lg p g h c).2 hg
      rw [if_pos hg', if_pos hg]
      have e : subC hRW (gactC h c) = gactC h (subC hRW c) := rfl
      rw [e, x.ω_gauge, Ec_gauge Lg R _ τ σ hτ hσ _ hq h c]
    · have hg' : ¬ GoodC Lg (2 * R + 8) p g (gactC h c) := fun h' => hg ((GoodC_gact Lg p g h c).1 h')
      rw [if_neg hg', if_neg hg]
  · intro hc c
    unfold omega1
    by_cases hg : GoodC Lg (2 * R + 8) p g c
    · have hg' : GoodC Lg (2 * R + 8) p g (fun l => (c l)⁻¹) := (GoodC_inv Lg hc p g c).2 hg
      rw [if_pos hg', if_pos hg]
      have e : subC hRW (fun l => (c l)⁻¹) = fun l => (subC hRW c l)⁻¹ := rfl
      rw [e, x.ω_inv hc, Ec_inv Lg E2 hc _ τ σ _ c]
    · have hg' : ¬ GoodC Lg (2 * R + 8) p g (fun l => (c l)⁻¹) := fun h' => hg ((GoodC_inv Lg hc p g c).1 h')
      rw [if_neg hg', if_neg hg]
  · intro c hg
    have hg : GoodC Lg (2 * R + 8) p g c := hg
    show |omega1 Lg hRW p g x.ω τ σ _ c| ≤ _
    unfold omega1
    rw [if_pos hg]
    have h1 := x.ω_bound (GoodC_sub Lg hRW p g c hg)
    have h2 := Ec_bound Lg E E2 R (2 * R + 8) p g ν hpg0 hpg hν τ σ hτ hσ hτν hσν _ hq c hg
    have hK : 0 ≤ Kc E.C R (2 * R + 8) := Kc_nonneg _ (le_trans zero_le_one E.C_ge) _ _
    have e : (1 / (2 * g ^ 2)) * (Kc E.C R (2 * R + 8) * ν * (p * g) ^ 3) =
        Kc E.C R (2 * R + 8) / 2 * ν * p ^ 3 * g := by
      field_simp
    refine le_trans (abs_add_le _ _) ?_
    have h3 : |(1 / (2 * g ^ 2)) * Ec Lg τ σ (2 * R + 8) (fun _ => ((R : ℤ) + 3)) c| ≤
        Kc E.C R (2 * R + 8) / 2 * ν * p ^ 3 * g := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * g ^ 2))]
      calc _ ≤ (1 / (2 * g ^ 2)) * (Kc E.C R (2 * R + 8) * ν * (p * g) ^ 3) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := e
    linarith
  · intro c hng
    have hng : ¬ GoodC Lg (2 * R + 8) p g c := hng
    show omega1 Lg hRW p g x.ω τ σ _ c = omega1 Lg hRW p g x.ω τ σ _ (fun _ => 1)
    rw [omega1_one Lg hRW p g hpg0]
    unfold omega1
    rw [if_neg hng]

end Cube7
end Lat3
end UVLean
