/- Reply 18, Lemma 6.6 (i), part 2: `Ã` at the points of a cell, and `dec Ã = a`.  No `sorry`. -/
import LongTable.Interp1

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem f3_three' : ∀ μ j1 j2 j : Fin 3, j1 ≠ μ → j2 ≠ μ → j1 ≠ j2 → j = μ ∨ j = j1 ∨ j = j2 := by decide

theorem Eg_shift {n : Lat3.Tor} {N : ℕ} (c : CS n N) {μ j1 j2 : Fin 3} (h1 : j1 ≠ μ) (h2 : j2 ≠ μ)
    (h12 : j1 ≠ j2) (s : Site) (hμ : s μ < N) (e1 e2 : Bool)
    (k1 : s j1 = N → e1 = false) (k2 : s j2 = N → e2 = false) :
    Eg (fun j => c j + (if s j = N then 1 else 0)) μ j1 j2 e1 e2 =
      Eg c μ j1 j2 (e1 || decide (s j1 = N)) (e2 || decide (s j2 = N)) := by
  unfold Eg
  congr 1
  funext j
  rcases f3_three' μ j1 j2 j h1 h2 h12 with rfl | rfl | rfl
  · simp [h1.symm, h2.symm, hμ.ne]
  · simp [h12, h1]
    by_cases hh : s j = N
    · simp [hh, k1 hh]
    · simp [hh]
  · simp [h12.symm, h2]
    by_cases hh : s j = N
    · simp [hh, k2 hh]
    · simp [hh]

theorem Fg_shift {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (c : CS n N) (a : CS n N × Fin 3 → ℝ) {μ j1 j2 : Fin 3}
    (h1 : j1 ≠ μ) (h2 : j2 ≠ μ) (h12 : j1 ≠ j2) (s : Site) (hμ : s μ < N) :
    Fg N (fun j => c j + (if s j = N then 1 else 0)) a μ j1 j2 (fun j => if s j = N then 0 else s j) =
      Fg N c a μ j1 j2 s := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold Fg
  congr 1
  have key : ∀ e1 e2 : Bool,
      wt N (if s j1 = N then 0 else s j1) e1 * wt N (if s j2 = N then 0 else s j2) e2 *
        a (Eg (fun j => c j + (if s j = N then 1 else 0)) μ j1 j2 e1 e2) =
      wt N (if s j1 = N then 0 else s j1) e1 * wt N (if s j2 = N then 0 else s j2) e2 *
        a (Eg c μ j1 j2 (e1 || decide (s j1 = N)) (e2 || decide (s j2 = N))) := by
    intro e1 e2
    by_cases q1 : s j1 = N ∧ e1 = true
    · simp [wt, q1.1, q1.2]
    by_cases q2 : s j2 = N ∧ e2 = true
    · simp [wt, q2.1, q2.2]
    rw [Eg_shift c h1 h2 h12 s hμ e1 e2 (fun h => by simpa [h] using q1) (fun h => by simpa [h] using q2)]
  simp only [key]
  by_cases b1 : s j1 = N <;> by_cases b2 : s j2 = N <;>
    simp [Fintype.sum_bool, wt, b1, b2, hN0]

theorem Atil_iota {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) (a : CS n N × Fin 3 → ℝ) {s : Site} (hs : s ∈ Vf N) (μ : Fin 3) (hμ : s μ < N) :
    Atil N a (iota N c s, μ) = Fi N c a μ s := by
  unfold Atil Fi
  dsimp only
  have hc : canon N (iota N c s) = fun j => c j + (if s j = N then 1 else 0) :=
    funext (fun j => (iota_coord hN hd hge c hs j).1)
  have hl : loc N (iota N c s) = fun j => if s j = N then 0 else s j :=
    funext (fun j => (iota_coord hN hd hge c hs j).2)
  rw [hc, hl]
  exact Fg_shift hN c a (fin3_ne1 μ).symm (fin3_ne2 μ).symm (fin3_ne12 μ) s hμ

end
end Cube
end UVLean
