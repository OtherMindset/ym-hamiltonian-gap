/- Reply 18, Lemma 6.6 (i), part 4: the curl of `Ã` inside a cell.  No `sorry`. -/
import LongTable.Interp3

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- the coarse curl in the plane `(μ, ν)` at the cell `c` -/
def D3 {n : Lat3.Tor} {N : ℕ} (a : CS n N × Fin 3 → ℝ) (μ ν : Fin 3) (c : CS n N) : ℝ :=
  a (c, μ) + a (cshift μ c, ν) - a (cshift ν c, μ) - a (c, ν)

theorem dC_eq_D3 {n : Lat3.Tor} {N : ℕ} (a : CS n N × Fin 3 → ℝ) (p : CS n N × Fin 3) :
    dC a p = D3 a (Lat3.planeDirs p.2).1 (Lat3.planeDirs p.2).2 p.1 := rfl

theorem Eg_ff {n : Lat3.Tor} {N : ℕ} (c : CS n N) (μ j1 j2 : Fin 3) : Eg c μ j1 j2 false false = (c, μ) := by
  unfold Eg; simp

theorem Eg_tf {n : Lat3.Tor} {N : ℕ} (c : CS n N) (μ j1 j2 : Fin 3) : Eg c μ j1 j2 true false = (cshift j1 c, μ) := by
  unfold Eg cshift; simp

theorem Eg_ft {n : Lat3.Tor} {N : ℕ} (c : CS n N) (μ j1 j2 : Fin 3) : Eg c μ j1 j2 false true = (cshift j2 c, μ) := by
  unfold Eg cshift; simp

theorem Eg_tt {n : Lat3.Tor} {N : ℕ} (c : CS n N) (μ j1 j2 : Fin 3) :
    Eg c μ j1 j2 true true = (cshift j1 (cshift j2 c), μ) := by
  unfold Eg cshift; congr 1; funext j; simp; ring

theorem curl_Fi {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (c : CS n N) (a : CS n N × Fin 3 → ℝ) {μ ν ρ : Fin 3}
    (hμν : μ ≠ ν) (hρμ : ρ ≠ μ) (hρν : ρ ≠ ν) (s : Site) :
    Fi N c a μ s + Fi N c a ν (s + e μ) - Fi N c a μ (s + e ν) - Fi N c a ν s =
      ((N : ℝ)⁻¹) ^ 2 * ((1 - (s ρ : ℝ) / N) * D3 a μ ν c + ((s ρ : ℝ) / N) * D3 a μ ν (cshift ρ c)) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have f1 : ∀ s', Fi N c a μ s' = Fg N c a μ ν ρ s' := fun s' =>
    (Fg_eq_Fi N c a (μ := μ) (j1 := ν) (j2 := ρ) hμν.symm hρμ hρν.symm s').symm
  have f2 : ∀ s', Fi N c a ν s' = Fg N c a ν μ ρ s' := fun s' =>
    (Fg_eq_Fi N c a (μ := ν) (j1 := μ) (j2 := ρ) hμν hρν hρμ.symm s').symm
  rw [f1, f1, f2, f2]
  have a1 : (s + e μ) ν = s ν := e_ne hμν.symm s
  have a2 : (s + e μ) ρ = s ρ := e_ne hρμ s
  have a3 : (s + e μ) μ = s μ + 1 := e_self μ s
  have b1 : (s + e ν) μ = s μ := e_ne hμν s
  have b2 : (s + e ν) ρ = s ρ := e_ne hρν s
  have b3 : (s + e ν) ν = s ν + 1 := e_self ν s
  simp only [Fg, Fintype.sum_bool, wt, Eg_ff, Eg_tf, Eg_ft, Eg_tt, a1, a2, a3, b1, b2, b3, D3]
  push_cast
  field_simp
  ring

end
end Cube
end UVLean
