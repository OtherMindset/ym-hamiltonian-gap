/- Reply 18, Lemma 6.6 (i), part 6: summing over the plaquettes of a cell.  No `sorry`. -/
import LongTable.Interp5

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem card_T (N : ℕ) (I : Fin 3) :
    ((Vf N).filter (fun s => s (Lat3.planeDirs I).1 < (N : ℤ) ∧ s (Lat3.planeDirs I).2 < (N : ℤ))).card ≤ N * N * (N + 1) := by
  have hsub : (Vf N).filter (fun s => s (Lat3.planeDirs I).1 < (N : ℤ) ∧ s (Lat3.planeDirs I).2 < (N : ℤ)) ⊆
      Fintype.piFinset (fun j : Fin 3 =>
        if j = (Lat3.planeDirs I).1 ∨ j = (Lat3.planeDirs I).2 then Finset.Ico (0 : ℤ) N else Finset.Icc (0 : ℤ) N) := by
    intro s hs
    obtain ⟨hv, h1, h2⟩ := Finset.mem_filter.mp hs
    rw [Fintype.mem_piFinset]
    intro j
    have := mem_Vf.mp hv j
    by_cases hj : j = (Lat3.planeDirs I).1 ∨ j = (Lat3.planeDirs I).2
    · rw [if_pos hj]
      rcases hj with rfl | rfl <;> simp <;> omega
    · rw [if_neg hj]; simp; omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset, Fin.prod_univ_three]
  fin_cases I <;> simp [Lat3.planeDirs] <;> nlinarith

theorem sum_plaqsOf {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) (f : Lat3.Site n × Fin 3 → ℝ) :
    ∑ u ∈ plaqsOf N c, f u = ∑ p ∈ bp N, f (iota N c p.1, p.2) := by
  unfold plaqsOf
  rw [Finset.sum_image]
  rintro ⟨s, I⟩ hp ⟨s', I'⟩ hp' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have hs := (Finset.mem_filter.mp hp).1
  have hs' := (Finset.mem_filter.mp hp').1
  rw [Finset.mem_product] at hs hs'
  exact Prod.ext (iota_inj hN hd hge c hs.1 hs'.1 h1) rfl

theorem interp_energy {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) (a : CS n N × Fin 3 → ℝ) :
    ∑ u ∈ plaqsOf N c, dT (Atil N a) u ^ 2 ≤
      ((N : ℝ) + 1) / (N : ℝ) ^ 2 * ∑ I : Fin 3, (dC a (c, I) ^ 2 + dC a (cshift (normal I) c, I) ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [sum_plaqsOf hN hd hge c (fun u => dT (Atil N a) u ^ 2)]
  unfold bp
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun I _ => ?_)
  rw [← Finset.sum_filter]
  have hT : ∀ s ∈ (Vf N).filter (fun s => s (Lat3.planeDirs I).1 < (N : ℤ) ∧ s (Lat3.planeDirs I).2 < (N : ℤ)),
      dT (Atil N a) (iota N c s, I) ^ 2 ≤
        ((N : ℝ)⁻¹) ^ 4 * (dC a (c, I) ^ 2 + dC a (cshift (normal I) c, I) ^ 2) := by
    intro s hs
    obtain ⟨hv, h1, h2⟩ := Finset.mem_filter.mp hs
    exact plaq_curl hN hd hge c a I hv h1 h2
  refine (Finset.sum_le_sum hT).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (((Vf N).filter (fun s => s (Lat3.planeDirs I).1 < (N : ℤ) ∧ s (Lat3.planeDirs I).2 < (N : ℤ))).card : ℝ)
      ≤ (N : ℝ) * N * (N + 1) := by exact_mod_cast card_T N I
  have hB : 0 ≤ ((N : ℝ)⁻¹) ^ 4 * (dC a (c, I) ^ 2 + dC a (cshift (normal I) c, I) ^ 2) := by positivity
  calc _ ≤ ((N : ℝ) * N * (N + 1)) * (((N : ℝ)⁻¹) ^ 4 * (dC a (c, I) ^ 2 + dC a (cshift (normal I) c, I) ^ 2)) :=
        mul_le_mul_of_nonneg_right hc hB
    _ = _ := by field_simp

end
end Cube
end UVLean
