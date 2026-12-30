/- Reply 24, job B1 step 5 (part 1): comparison of the weight on a plaquette and on a link of its cell,
and the number of links whose cell contains a given plaquette. No `sorry`. -/
import LongTable.S11f1
import LongTable.S11f2
import LongTable.S11e1
import LongTable.Decay2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

theorem w_two {n : Tor} {N : ℕ} {W : ℝ} {w : Site n → ℝ} (hw : Cube.WeightOK N W w)
    (hN : 1 ≤ N) (hW : 4 ≤ W) (z z' : Site n) (hd : dst z z' ≤ N) :
    w z ≤ 2 * w z' ∧ w z' ≤ 2 * w z := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : ((N : ℕ) : ℝ) / (N * W) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h := Cube.weight_ratio hw hN (by linarith) z z' N hd hx
  have e : ((N : ℕ) : ℝ) / (N * W) = 1 / W := by field_simp
  rw [e] at h
  have hW0 : 0 < W := by linarith
  have h2 : 2 * (1 / W) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hW0 (by norm_num)]; nlinarith
  have hp := hw.1 z
  have hq := hw.1 z'
  rw [abs_le] at h
  have h3 : w z / w z' ≤ 3 / 2 := by linarith [h.2]
  have h4 : 1 / 2 ≤ w z / w z' := by linarith [h.1]
  rw [div_le_iff₀ hq] at h3
  rw [le_div_iff₀ hq] at h4
  constructor <;> nlinarith

variable {n' : Tor} [∀ i, NeZero (n' i)]

theorem count_links (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) [∀ i, NeZero (n' i / N)]
    (h4 : ∀ i, 4 ≤ n' i / N) (u : Site n' × Fin 3) :
    ((Finset.univ.filter (fun l : Link n' => u ∈ pcell (n' := n') N (csS (n := cn n' N) N l.1))).card : ℝ)
      ≤ 3 * (2 * (N : ℝ) + 1) ^ 3 := by
  have h : ∀ i, n' i = N * (cn n' N) i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < (cn n' N) i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  have hsub : (Finset.univ.filter (fun l : Link n' => u ∈ pcell (n' := n') N (csS (n := cn n' N) N l.1))) ⊆
      (Finset.univ : Finset (Site n' × Fin 3)).filter (fun v => dst u.1 v.1 ≤ N) := by
    intro l hl
    have hl' := (Finset.mem_filter.mp hl).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact dst_pcell_link N hN h hn h4 _ u hl' l rfl
  have := (Finset.card_le_card hsub).trans (Cube.card_near (Finset.univ : Finset (Site n' × Fin 3)) u.1 N)
  have h2 : ((Finset.univ.filter (fun l : Link n' => u ∈ pcell (n' := n') N (csS (n := cn n' N) N l.1))).card : ℝ)
      ≤ ((3 * (2 * N + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast this
  simpa using h2

end Blk
end Lat3
end UVLean
