/- Reply 14, theorem 8a, measure-theoretic parts: measurability of `𝒟(q,g)`, finiteness of the chain,
   `levelStep` only depends on `N` up to equality, `Close` from two `Approx`. -/
import LongTable.Module8Stmts2

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section M
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

theorem measurable_hol (n : Lat3.Tor) [∀ i, NeZero (n i)] (z : Lat3.Site n) (I : Fin 3) :
    Measurable fun U : Lat3.Conf n G => Lat3.hol U z I := by
  unfold Lat3.hol
  have hp : ∀ l : Lat3.Link n, Measurable fun U : Lat3.Conf n G => U l := fun l => measurable_pi_apply l
  exact (((hp _).mul (hp _)).mul (hp _).inv).mul (hp _).inv

theorem measurableSet_Dgood (n : Lat3.Tor) [∀ i, NeZero (n i)] (q g : ℝ) :
    MeasurableSet (Lat3.Dgood Lg n q g) := by
  have : Lat3.Dgood Lg n q g = ⋂ z : Lat3.Site n, ⋂ I : Fin 3,
      ({U | Lg.dist1 (Lat3.hol U z I) < 1 / 4} ∩ {U | ‖Lat3.Fch Lg U z I‖ ≤ q * g}) := by
    ext U; simp [Lat3.Dgood]
  rw [this]
  refine MeasurableSet.iInter fun z => MeasurableSet.iInter fun I => ?_
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_lt (Lg.dist1_cont.measurable.comp (measurable_hol n z I)) measurable_const
  · have hF : Measurable fun h : G => Lat3.Fhol Lg h := by
      unfold Lat3.Fhol
      classical
      exact Measurable.ite (measurableSet_lt Lg.dist1_cont.measurable measurable_const) Lg.Log_meas
        measurable_const
    exact measurableSet_le ((hF.comp (measurable_hol n z I)).norm) measurable_const

theorem levelStep_congr {n n' : Lat3.Tor} {N N' : ℕ} (hN : N = N') (h : ∀ i, n' i = N * n i)
    (h' : ∀ i, n' i = N' * n i) (q g : ℝ) (ν : Measure (Lat3.Conf n' G)) :
    Chain.levelStep Lg N h q g ν = Chain.levelStep Lg N' h' q g ν := by
  subst hN; rfl

instance isFinite_levelStep {n n' : Lat3.Tor} (N : ℕ) (h : ∀ i, n' i = N * n i) (q g : ℝ)
    (ν : Measure (Lat3.Conf n' G)) [IsFiniteMeasure ν] : IsFiniteMeasure (Chain.levelStep Lg N h q g ν) := by
  unfold Chain.levelStep; infer_instance

/-! ## `Close` from two `Approx` -/

section Close
variable {X : Type} [MeasurableSpace X]

/-- If `ν₁ ≈ e^{-f₁}η` and `ν₂ ≈ e^{-f₂}η` on `S`, and `f₁ - f₂ = Γ' ± e'` on `S`, then
`ν₁ ≈ e^{-Γ'} ν₂` on `S`. -/
theorem close_of_approx (η ν₁ ν₂ : Measure X) (S : Set X) (f₁ f₂ : X → ℝ) (ε₁ ε₂ Γ e : ℝ)
    (h₁ : Approx η ν₁ S f₁ ε₁) (h₂ : Approx η ν₂ S f₂ ε₂)
    (hf : ∀ x ∈ S, |f₁ x - f₂ x - Γ| ≤ e) : Close ν₁ ν₂ S (-Γ) (ε₁ + ε₂ + e) := by
  intro A hA hAS
  obtain ⟨a1, a2⟩ := h₁ A hA hAS
  obtain ⟨b1, b2⟩ := h₂ A hA hAS
  have key : ∀ x ∈ A, Real.exp (-f₁ x) ≤ Real.exp (-Γ + e) * Real.exp (-f₂ x) ∧
      Real.exp (-Γ - e) * Real.exp (-f₂ x) ≤ Real.exp (-f₁ x) := by
    intro x hx
    have := abs_le.1 (hf x (hAS hx))
    rw [← Real.exp_add, ← Real.exp_add]
    constructor <;> apply Real.exp_le_exp.2 <;> linarith [this.1, this.2]
  have up : ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₁ x)) ∂η ≤
      ENNReal.ofReal (Real.exp (-Γ + e)) * ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₂ x)) ∂η := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hA fun x hx => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (key x hx).1
  have lo : ENNReal.ofReal (Real.exp (-Γ - e)) * ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₂ x)) ∂η ≤
      ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₁ x)) ∂η := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hA fun x hx => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (key x hx).2
  constructor
  · -- e^{-Γ-ε₁-ε₂-e} ν₂(A) ≤ ν₁(A)
    have h3 : ENNReal.ofReal (Real.exp (-ε₂)) * ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₂ x)) ∂η ≤ ν₂ A := b1
    calc ENNReal.ofReal (Real.exp (-Γ - (ε₁ + ε₂ + e))) * ν₂ A
        ≤ ENNReal.ofReal (Real.exp (-Γ - (ε₁ + ε₂ + e))) *
            (ENNReal.ofReal (Real.exp ε₂) * ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₂ x)) ∂η) := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (-ε₁)) * (ENNReal.ofReal (Real.exp (-Γ - e)) *
            ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₂ x)) ∂η) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
          congr 3; ring
      _ ≤ ENNReal.ofReal (Real.exp (-ε₁)) * ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₁ x)) ∂η := by gcongr
      _ ≤ ν₁ A := a1
  · calc ν₁ A ≤ ENNReal.ofReal (Real.exp ε₁) * ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₁ x)) ∂η := a2
      _ ≤ ENNReal.ofReal (Real.exp ε₁) * (ENNReal.ofReal (Real.exp (-Γ + e)) *
            ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₂ x)) ∂η) := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp ε₁) * (ENNReal.ofReal (Real.exp (-Γ + e)) *
            (ENNReal.ofReal (Real.exp ε₂) * ν₂ A)) := by
          have hI : ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₂ x)) ∂η ≤ ENNReal.ofReal (Real.exp ε₂) * ν₂ A := by
            calc ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₂ x)) ∂η
                = ENNReal.ofReal (Real.exp ε₂) * (ENNReal.ofReal (Real.exp (-ε₂)) *
                    ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f₂ x)) ∂η) := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
              _ ≤ _ := by gcongr
          gcongr
      _ = ENNReal.ofReal (Real.exp (-Γ + (ε₁ + ε₂ + e))) * ν₂ A := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
          congr 3; ring

end Close

end M
end Stmt2
end UVLean
