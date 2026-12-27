/- Section 7, job A1 (generic part): estimates for `LieData`.  No `sorry`. -/
import LongTable.LieSU2
import LongTable.LieU1

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A1(4): `dist1 g ≤ ‖Log g‖/ρ` -/
theorem dist_le_log (Lg : LieData G) {g : G} (hg : Lg.dist1 g < 1 / 4) :
    Lg.dist1 g ≤ ‖Lg.Log g‖ / Lg.ρ := by
  have h := Lg.norm_Log g hg
  have hρ := Lg.ρ_pos
  have hs := Real.sin_le (show 0 ≤ ‖Lg.Log g‖ / (2 * Lg.ρ) by positivity)
  rw [h]
  have : 2 * (‖Lg.Log g‖ / (2 * Lg.ρ)) = ‖Lg.Log g‖ / Lg.ρ := by field_simp
  linarith

/-- the converse, up to `π/2` -/
theorem log_le_dist (Lg : LieData G) {g : G} (hg : Lg.dist1 g < 1 / 4) :
    ‖Lg.Log g‖ ≤ (Real.pi / 2) * Lg.ρ * Lg.dist1 g := by
  have h := Lg.norm_Log g hg
  have hρ := Lg.ρ_pos
  have hx0 : 0 ≤ ‖Lg.Log g‖ / (2 * Lg.ρ) := by positivity
  have hx1 : ‖Lg.Log g‖ / (2 * Lg.ρ) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := Lg.Log_le g hg
    nlinarith [Real.pi_pos]
  have hs := Real.mul_le_sin hx0 hx1
  have hπ := Real.pi_pos
  have e : Lg.dist1 g = 2 * Real.sin (‖Lg.Log g‖ / (2 * Lg.ρ)) := h
  have h2 : 2 / Real.pi * (‖Lg.Log g‖ / (2 * Lg.ρ)) ≤ Lg.dist1 g / 2 := by linarith
  have h3 : ‖Lg.Log g‖ ≤ Real.pi * Lg.ρ * (Lg.dist1 g / 2) := by
    have : 2 / Real.pi * (‖Lg.Log g‖ / (2 * Lg.ρ)) = ‖Lg.Log g‖ / (Real.pi * Lg.ρ) := by field_simp
    rw [this, div_le_iff₀ (by positivity)] at h2
    linarith
  linarith

end Lat3
end UVLean
