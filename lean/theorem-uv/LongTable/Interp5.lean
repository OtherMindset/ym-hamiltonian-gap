/- Reply 18, Lemma 6.6 (i), part 5: `‖dÃ‖²_c ≤ (N+1)/N² Σ_faces (da)²`.  No `sorry`. -/
import LongTable.Interp4

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem add_e_mem {N : ℕ} {s : Site} (hs : s ∈ Vf N) {μ : Fin 3} (hμ : s μ < N) : s + e μ ∈ Vf N := by
  rw [mem_Vf] at hs ⊢
  intro j
  by_cases hj : j = μ
  · subst hj; rw [e_self]; have := hs j; omega
  · rw [e_ne hj]; exact hs j

theorem plaq_curl {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) (a : CS n N × Fin 3 → ℝ) (I : Fin 3) {s : Site} (hs : s ∈ Vf N)
    (h1 : s (Lat3.planeDirs I).1 < N) (h2 : s (Lat3.planeDirs I).2 < N) :
    dT (Atil N a) (iota N c s, I) ^ 2 ≤
      ((N : ℝ)⁻¹) ^ 4 * (dC a (c, I) ^ 2 + dC a (cshift (normal I) c, I) ^ 2) := by
  set μ := (Lat3.planeDirs I).1 with hμ
  set ν := (Lat3.planeDirs I).2 with hν
  have hμν : μ ≠ ν := Lat3.planeDirs_ne I
  have hρμ : normal I ≠ μ := normal_ne1 I
  have hρν : normal I ≠ ν := normal_ne2 I
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsμ : s + e μ ∈ Vf N := add_e_mem hs h1
  have hsν : s + e ν ∈ Vf N := add_e_mem hs h2
  have hdT : dT (Atil N a) (iota N c s, I) =
      Atil N a (iota N c s, μ) + Atil N a (iota N c (s + e μ), ν) - Atil N a (iota N c (s + e ν), μ) -
        Atil N a (iota N c s, ν) := by
    unfold dT
    dsimp only
    rw [← iota_add_e, ← iota_add_e]
  rw [hdT, Atil_iota hN hd hge c a hs μ h1, Atil_iota hN hd hge c a hsμ ν (by rw [e_ne hμν.symm]; exact h2),
    Atil_iota hN hd hge c a hsν μ (by rw [e_ne hμν]; exact h1), Atil_iota hN hd hge c a hs ν h2,
    curl_Fi hN c a hμν hρμ hρν s]
  have hr := mem_Vf.mp hs (normal I)
  have hr0 : (0 : ℝ) ≤ (s (normal I) : ℝ) / N := by
    apply div_nonneg; exact_mod_cast hr.1; positivity
  have hr1 : (s (normal I) : ℝ) / N ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hr.2
  set r := (s (normal I) : ℝ) / N
  set D0 := D3 a μ ν c
  set D1 := D3 a μ ν (cshift (normal I) c)
  have e0 : dC a (c, I) = D0 := rfl
  have e1 : dC a (cshift (normal I) c, I) = D1 := rfl
  rw [e0, e1]
  have hp : 0 ≤ ((N : ℝ)⁻¹) ^ 4 := by positivity
  have key : ((1 - r) * D0 + r * D1) ^ 2 ≤ D0 ^ 2 + D1 ^ 2 := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1), sq_nonneg (D0 - D1), sq_nonneg D0, sq_nonneg D1,
      mul_nonneg hr0 (sq_nonneg D1), mul_nonneg (sub_nonneg.mpr hr1) (sq_nonneg D0)]
  calc (((N : ℝ)⁻¹) ^ 2 * ((1 - r) * D0 + r * D1)) ^ 2
      = ((N : ℝ)⁻¹) ^ 4 * ((1 - r) * D0 + r * D1) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hp

end
end Cube
end UVLean
