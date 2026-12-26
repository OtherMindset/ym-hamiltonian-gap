/- `ρ_B = ρ_A e^X` per slab, and `|S(U) − S(Y)| ≤ 4 Σ_e d(U_e⁻¹ Y_e)`. -/
import LongTable.Cyc
import LongTable.SlicePlaq

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

/-- `S(U) = Σ_x f(plaq U x)`. -/
noncomputable def Sact (D : Gauge G) (U : Link L → G) : ℝ := ∑ x : Sites L, D.f (plaq U x)

theorem wf_eq (D : Gauge G) (lam t : ℝ) (U : Link L → G) : wf D lam t U = Real.exp (-t * lam * Sact D U) := rfl

theorem Sact_diff_le (D : Gauge G) (sd : SliceData D) (U W : Link L → G) :
    |Sact D W - Sact D U| ≤ 2 * ∑ x : Sites L, ddq D sd U W x := by
  unfold Sact
  have h3 : |∑ x : Sites L, D.f (plaq W x) - ∑ x : Sites L, D.f (plaq U x)| ≤
      ∑ x : Sites L, 2 * ddq D sd U W x := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_sub_comm]
    unfold plaq ddq
    exact sd.lip _ _ _ _ _ _ _ _
  rwa [← Finset.mul_sum] at h3

/-- Each link lies in two plaquettes. -/
theorem sum_ddq (D : Gauge G) (sd : SliceData D) (U W : Link L → G) :
    ∑ x : Sites L, ddq D sd U W x = 2 * ∑ e : Link L, sd.dd ((U e)⁻¹ * W e) := by
  unfold ddq
  simp only [Finset.sum_add_distrib]
  have e0 : ∑ x : Sites L, sd.dd ((U (shift 0 x, 1))⁻¹ * W (shift 0 x, 1))
      = ∑ x : Sites L, sd.dd ((U (x, 1))⁻¹ * W (x, 1)) := by
    refine Fintype.sum_equiv (Equiv.addRight ((1 : ZMod L), (0 : ZMod L))) _ _ fun x => ?_
    have hx : x + ((1 : ZMod L), (0 : ZMod L)) = (x.1 + 1, x.2) := by ext <;> simp
    simp [shift, Equiv.addRight, hx]
  have e1 : ∑ x : Sites L, sd.dd ((U (shift 1 x, 0))⁻¹ * W (shift 1 x, 0))
      = ∑ x : Sites L, sd.dd ((U (x, 0))⁻¹ * W (x, 0)) := by
    refine Fintype.sum_equiv (Equiv.addRight ((0 : ZMod L), (1 : ZMod L))) _ _ fun x => ?_
    have hx : x + ((0 : ZMod L), (1 : ZMod L)) = (x.1, x.2 + 1) := by ext <;> simp
    simp [shift, Equiv.addRight, hx]
  rw [e0, e1]
  have : ∑ e : Link L, sd.dd ((U e)⁻¹ * W e)
      = ∑ x : Sites L, sd.dd ((U (x, 0))⁻¹ * W (x, 0)) + ∑ x : Sites L, sd.dd ((U (x, 1))⁻¹ * W (x, 1)) := by
    rw [Fintype.sum_prod_type_right, Fin.sum_univ_two]
  rw [this]; ring

/-- **`|S(U) − S(Y)| ≤ 4 Σ_e d(U_e⁻¹ Y_e)`** for any `d ≥ dd`. -/
theorem Sact_lip (D : Gauge G) (sd : SliceData D) (d : G → ℝ) (hd : ∀ g, sd.dd g ≤ d g) (U W : Link L → G) :
    |Sact D U - Sact D W| ≤ 4 * ∑ e : Link L, d ((U e)⁻¹ * W e) := by
  rw [abs_sub_comm]
  refine (Sact_diff_le D sd U W).trans ?_
  rw [sum_ddq]
  have : ∑ e : Link L, sd.dd ((U e)⁻¹ * W e) ≤ ∑ e : Link L, d ((U e)⁻¹ * W e) :=
    Finset.sum_le_sum fun e _ => hd _
  linarith

end
end UVLean
