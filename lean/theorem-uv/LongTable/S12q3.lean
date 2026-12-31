/- Reply 33, `inst`, small layer (part 3): `hJ` from the pointwise gradient bound (Cauchy–Schwarz over links).
No `sorry`. -/
import LongTable.S12q2
import LongTable.S12e1
import LongTable.S11r9
import LongTable.S11x7

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)] (g : ℝ)

theorem lb_zero : Ext.lb Lg R m g U (0 : Link n' → Lg.𝔤) = 0 := by
  have := Ext.lb_smul Lg R m g U 0 (0 : Link n' → Lg.𝔤)
  simpa using this

theorem lb_sum_fin {ι : Type} (s : Finset ι) (f : ι → Link n' → Lg.𝔤) :
    Ext.lb Lg R m g U (∑ i ∈ s, f i) = ∑ i ∈ s, Ext.lb Lg R m g U (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using lb_zero Lg R m U g
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Ext.lb_add Lg R m g U, ih]

/-- the linear form decomposes over links -/
theorem Jform_split (xf z : Link n' → Lg.𝔤) :
    Ext.Hb Lg R m U xf z + Ext.lb Lg R m g U z =
      ∑ e : Link n', (Ext.Hb Lg R m U xf (Pi.single e (z e)) + Ext.lb Lg R m g U (Pi.single e (z e))) := by
  conv_lhs => rw [← Finset.univ_sum_single z]
  rw [Hb_sum_right Lg R m U Finset.univ xf, lb_sum_fin Lg R m U g, Finset.sum_add_distrib]

/-- **`hJ`** from the pointwise bound `|(H x♭ + ℓ)_e| ≤ K` on free links -/
theorem hJ_of_pointwise (xf : Link n' → Lg.𝔤) (K : ℝ) (hK : 0 ≤ K)
    (hpt : ∀ e : Link n', isFree N e → ∀ b : Lg.𝔤,
      |Ext.Hb Lg R m U xf (Pi.single e b) + Ext.lb Lg R m g U (Pi.single e b)| ≤ K * ‖b‖)
    (y : Fr N n' → Lg.𝔤) :
    (Jlin Lg R m U N g xf y) ^ 2 ≤ (K ^ 2 * (Fintype.card (Link n') : ℝ)) * ∑ l, ‖extZ Lg N y l‖ ^ 2 := by
  have hJ : Jlin Lg R m U N g xf y = Ext.Hb Lg R m U xf (extZ Lg N y) + Ext.lb Lg R m g U (extZ Lg N y) := rfl
  rw [hJ, Jform_split Lg R m U g]
  set z := extZ Lg N y with hz
  have hterm : ∀ e : Link n', |Ext.Hb Lg R m U xf (Pi.single e (z e)) + Ext.lb Lg R m g U (Pi.single e (z e))| ≤ K * ‖z e‖ := by
    intro e
    by_cases he : isFree N e
    · exact hpt e he (z e)
    · have : z e = 0 := extZ_nonfree Lg N y e he
      rw [this]
      simp [Ext.Hb_zero_right, lb_zero Lg R m U g]
  have h1 : |∑ e : Link n', (Ext.Hb Lg R m U xf (Pi.single e (z e)) + Ext.lb Lg R m g U (Pi.single e (z e)))| ≤
      ∑ e : Link n', K * ‖z e‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => hterm e)
  have h2 : (∑ e : Link n', K * ‖z e‖) ^ 2 ≤ (Fintype.card (Link n') : ℝ) * ∑ e : Link n', (K * ‖z e‖) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Link n'))) (f := fun e => K * ‖z e‖)
    simpa using this
  have h0 : 0 ≤ ∑ e : Link n', K * ‖z e‖ := Finset.sum_nonneg fun e _ => mul_nonneg hK (norm_nonneg _)
  calc _ ≤ (∑ e : Link n', K * ‖z e‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2
    _ = (K ^ 2 * (Fintype.card (Link n') : ℝ)) * ∑ l, ‖z l‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring

end Blk
end Lat3
end UVLean
