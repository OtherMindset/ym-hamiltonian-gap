/- Reply 18, Lemma 6.6 (i), part 3: `dec Ã = a` on every cell.  No `sorry`. -/
import LongTable.Interp2

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem Fg_corner {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (c : CS n N) (a : CS n N × Fin 3 → ℝ) (μ j1 j2 : Fin 3)
    (s : Site) (k1 : s j1 = 0 ∨ s j1 = N) (k2 : s j2 = 0 ∨ s j2 = N) :
    Fg N c a μ j1 j2 s =
      (N : ℝ)⁻¹ * a (Eg c μ j1 j2 (decide (s j1 = N)) (decide (s j2 = N))) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN0' : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold Fg
  congr 1
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;>
    simp [Fintype.sum_bool, wt, k1, k2, hN0, hN0', hN0'.symm]

theorem decCell_Atil {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) (a : CS n N × Fin 3 → ℝ) : DecCell N c (Atil N a) a := by
  intro μ s hs hcor
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1 := fin3_ne1 μ
  have h2 := fin3_ne2 μ
  have h12 := fin3_ne12 μ
  have hk : ∀ k ∈ Finset.range N, Atil N a (iota N c (Function.update s μ (k : ℤ)), μ) =
      (N : ℝ)⁻¹ * a (cedge c μ s) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hv : Function.update s μ (k : ℤ) ∈ Vf N := by
      rw [mem_Vf] at hs ⊢
      intro j
      by_cases hj : j = μ
      · subst hj; simp; omega
      · rw [Function.update_of_ne hj]; exact hs j
    rw [Atil_iota hN hd hge c a hv μ (by simp; omega)]
    unfold Fi
    rw [Fg_corner hN c a μ (μ + 1) (μ + 2) _ ?_ ?_]
    · congr 2
      unfold Eg cedge
      congr 1
      funext j
      rw [Function.update_of_ne (fin3_ne1 μ).symm, Function.update_of_ne (fin3_ne2 μ).symm]
      rcases f3_three' μ (μ + 1) (μ + 2) j (fin3_ne1 μ).symm (fin3_ne2 μ).symm (fin3_ne12 μ) with rfl | rfl | rfl
      · simp [h1, h2]
      · simp [h12, h1]
      · simp [h12.symm, h2]
    · rw [Function.update_of_ne (fin3_ne1 μ).symm]; exact hcor _ (fin3_ne1 μ).symm
    · rw [Function.update_of_ne (fin3_ne2 μ).symm]; exact hcor _ (fin3_ne2 μ).symm
  rw [Finset.sum_congr rfl hk]
  simp
  field_simp

end
end Cube
end UVLean
