/- Reply 27, B3: coarse edge sums of `a^♯` are the coarse links `a`.  No `sorry`. -/
import LongTable.S11aa1
import LongTable.Interp3
import LongTable.Coarse3

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor}

theorem asharp_edge_sum (N : ℕ) (hN : 1 ≤ N) (hd : ∀ j, N ∣ n' j) (hge : ∀ j, 4 ≤ n' j / N)
    (a : Link (cn n' N) → ℝ) (c : Cube.CS n' N) (μ : Fin 3) (s : Fin 3 → ℤ) (hs : s ∈ Vf N)
    (hsj : ∀ j, j ≠ μ → s j = 0 ∨ s j = N) :
    ∑ k ∈ Finset.range N, asharp N a (iota N c (Function.update s μ (k : ℤ)), μ) =
      a (cedge c μ s) := by
  have hs' : ∀ k : ℕ, k < N → Function.update s μ (k : ℤ) ∈ Vf N := by
    intro k hk
    rw [mem_Vf] at hs ⊢
    intro j
    by_cases hj : j = μ
    · subst hj; simp; omega
    · rw [Function.update_of_ne hj]; exact hs j
  have key : ∀ k : ℕ, k < N → (rm N (iota N c (Function.update s μ (k : ℤ))) μ = k ∧
      csS (n := cn n' N) N (iota N c (Function.update s μ (k : ℤ))) = (cedge c μ s).1) := by
    intro k hk
    have hv := hs' k hk
    constructor
    · have h1 := (iota_coord hN hd hge c hv μ).2
      have h2 : (loc N (iota N c (Function.update s μ (k : ℤ)))) μ =
          ((rm N (iota N c (Function.update s μ (k : ℤ))) μ : ℕ) : ℤ) := rfl
      rw [h2] at h1
      have hkN : (k : ℤ) ≠ N := by omega
      simp only [Function.update_self, hkN, if_false] at h1
      exact_mod_cast h1
    · funext j
      have h1 := (iota_coord hN hd hge c hv j).1
      have h2 : csS (n := cn n' N) N (iota N c (Function.update s μ (k : ℤ))) j =
          canon N (iota N c (Function.update s μ (k : ℤ))) j := rfl
      rw [h2, h1]
      by_cases hj : j = μ
      · subst hj
        have hkN : (k : ℤ) ≠ N := by omega
        simp [cedge, hkN]
      · simp [cedge, hj, Function.update_of_ne hj]
  have hN1 : N - 1 < N := by omega
  rw [Finset.sum_eq_single (N - 1)]
  · obtain ⟨h1, h2⟩ := key (N - 1) hN1
    have : rm N (iota N c (Function.update s μ ((N - 1 : ℕ) : ℤ))) μ + 1 = N := by omega
    unfold asharp
    simp only [this, if_true]
    unfold cl
    simp only [h2]
    rfl
  · intro k hk hne
    have hk' := Finset.mem_range.mp hk
    obtain ⟨h1, _⟩ := key k hk'
    unfold asharp
    have : ¬ (rm N (iota N c (Function.update s μ (k : ℤ))) μ + 1 = N) := by omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr hN1) h

end Blk
end Lat3
end UVLean
