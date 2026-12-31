/- Reply 30, item 3 (part): the symmetrised `ω'_sym = ½ (ω' (V) + ω' (V̄))` for commutative `G`: gauge invariance,
measurability, the bound, the inversion symmetry.  No `sorry`. -/
import LongTable.S12t29

open scoped Classical
open MeasureTheory

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- the inverse cube configuration `V̄` -/
def invC {R : ℕ} (c : CubeLink R → G) : CubeLink R → G := fun l => (c l)⁻¹

/-- `ω_sym = ½ (ω (c) + ω (c̄))` -/
noncomputable def omegaSym {R : ℕ} (ω : (CubeLink R → G) → ℝ) (c : CubeLink R → G) : ℝ :=
  (ω c + ω (invC c)) / 2

theorem invC_invC {R : ℕ} (c : CubeLink R → G) : invC (invC c) = c := by
  funext l; simp [invC]

theorem omegaSym_inv {R : ℕ} (ω : (CubeLink R → G) → ℝ) (c : CubeLink R → G) :
    omegaSym ω (invC c) = omegaSym ω c := by
  unfold omegaSym; rw [invC_invC]; ring

theorem invC_gactC (hc : ∀ x y : G, x * y = y * x) {R : ℕ} (h : (Fin 3 → ℕ) → G) (c : CubeLink R → G) :
    invC (gactC h c) = gactC (fun x => (h x)⁻¹) (invC c) := by
  funext l
  simp only [invC, gactC, mul_inv_rev, inv_inv]
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hc }
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem omegaSym_gauge (hc : ∀ x y : G, x * y = y * x) {R : ℕ} (ω : (CubeLink R → G) → ℝ)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (h : (Fin 3 → ℕ) → G) (c : CubeLink R → G) :
    omegaSym ω (gactC h c) = omegaSym ω c := by
  unfold omegaSym
  rw [hω h c, invC_gactC hc, hω]

theorem measurable_invC {R : ℕ} : Measurable (fun c : CubeLink R → G => invC c) := by
  refine measurable_pi_iff.mpr fun l => ?_
  exact (measurable_pi_apply l).inv

theorem omegaSym_meas {R : ℕ} (ω : (CubeLink R → G) → ℝ) (hω : Measurable ω) : Measurable (omegaSym ω) :=
  (hω.add (hω.comp measurable_invC)).div_const 2

theorem omegaSym_bound {R : ℕ} (ω : (CubeLink R → G) → ℝ) {η : ℝ} (hb : ∀ c, |ω c| ≤ η) (c : CubeLink R → G) :
    |omegaSym ω c| ≤ η := by
  unfold omegaSym
  have h1 := hb c; have h2 := hb (invC c)
  rw [abs_div, abs_two]
  have := abs_add_le (ω c) (ω (invC c))
  linarith

theorem invC_one {R : ℕ} : invC (1 : CubeLink R → G) = 1 := by
  funext l; simp [invC]

theorem omegaSym_one {R : ℕ} (ω : (CubeLink R → G) → ℝ) (h1 : ω 1 = 0) : omegaSym ω 1 = 0 := by
  unfold omegaSym; rw [invC_one, h1]; ring

end Lat3
end UVLean
