/- Reply 24, job B1, general `V` (part 4): weighted bound for `δ = (H_V - H_1) x`. No `sorry`. -/
import LongTable.S11i3
import LongTable.S11g1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

theorem w_two' {n : Tor} {N : ℕ} {W : ℝ} {w : Site n → ℝ} (hw : Cube.WeightOK N W w)
    (hN : 1 ≤ N) (hW : 8 ≤ W) (z z' : Site n) (B : ℕ) (hB2 : B ≤ 2 * N) (hd : Cube.dst z z' ≤ B) :
    w z ≤ 2 * w z' ∧ w z' ≤ 2 * w z := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hBr : (B : ℝ) ≤ 2 * N := by exact_mod_cast hB2
  have hx : (B : ℝ) / (N * W) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h := Cube.weight_ratio hw hN (by linarith) z z' B hd hx
  have h2 : 2 * ((B : ℝ) / (N * W)) ≤ 1 / 2 := by
    have : (B : ℝ) / (N * W) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hp := hw.1 z
  have hq := hw.1 z'
  rw [abs_le] at h
  have h3 : w z / w z' ≤ 3 / 2 := by linarith [h.2]
  have h4 : 1 / 2 ≤ w z / w z' := by linarith [h.1]
  rw [div_le_iff₀ hq] at h3
  rw [le_div_iff₀ hq] at h4
  constructor <;> nlinarith

variable {Lk : Type*} [Fintype Lk]

theorem nbhd_sq (A : Lk → Finset Lk) (hsymm : ∀ e l, l ∈ A e → e ∈ A l) (a ω : Lk → ℝ) (c : ℝ)
    (hc1 : ∀ e, ((A e).card : ℝ) ≤ c)
    (hω : ∀ e, ∀ l ∈ A e, ω e ≤ 2 * ω l) (hω0 : ∀ e, 0 ≤ ω e) (hc0 : 0 ≤ c) :
    ∑ e, ω e ^ 2 * (∑ l ∈ A e, a l) ^ 2 ≤ 4 * c ^ 2 * ∑ l, ω l ^ 2 * a l ^ 2 := by
  have step : ∀ e, ω e ^ 2 * (∑ l ∈ A e, a l) ^ 2 ≤ c * ∑ l ∈ A e, 4 * (ω l ^ 2 * a l ^ 2) := by
    intro e
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (A e) (fun _ => (1 : ℝ)) a
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have h1 : ω e ^ 2 * (∑ l ∈ A e, a l) ^ 2 ≤ ω e ^ 2 * (c * ∑ l ∈ A e, a l ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact hcs.trans (mul_le_mul_of_nonneg_right (hc1 e) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    refine h1.trans ?_
    have : ω e ^ 2 * (c * ∑ l ∈ A e, a l ^ 2) = c * ∑ l ∈ A e, ω e ^ 2 * a l ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_; ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hc0
    refine Finset.sum_le_sum fun l hl => ?_
    have h3 : ω e ^ 2 ≤ (2 * ω l) ^ 2 := pow_le_pow_left₀ (hω0 e) (hω e l hl) 2
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (a l))]
  have swap : ∀ g : Lk → ℝ, ∑ e, ∑ l ∈ A e, g l = ∑ l, ((A l).card : ℝ) * g l := by
    intro g
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun l => A l)]
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp
    · intro e l
      simp only [Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨hsymm e l h, trivial⟩, fun h => hsymm l e h.1⟩
  calc ∑ e, ω e ^ 2 * (∑ l ∈ A e, a l) ^ 2 ≤ ∑ e, c * ∑ l ∈ A e, 4 * (ω l ^ 2 * a l ^ 2) :=
        Finset.sum_le_sum fun e _ => step e
    _ = c * ∑ u, ((A u).card : ℝ) * (4 * (ω u ^ 2 * a u ^ 2)) := by
        rw [← Finset.mul_sum, swap]
    _ ≤ c * ∑ u, c * (4 * (ω u ^ 2 * a u ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hc0
        exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hc1 u) (by positivity)
    _ = 4 * c ^ 2 * ∑ l, ω l ^ 2 * a l ^ 2 := by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

end Blk
end Lat3
end UVLean
