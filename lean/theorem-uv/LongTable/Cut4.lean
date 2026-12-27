/- Reply 18, Lemma 6.5b: the decay estimate with cut-off.  -/
import LongTable.Cut3

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem ssum_sub {n : Lat3.Tor} {N : ℕ} {W : ℝ} {w : Lat3.Site n → ℝ} (hw : WeightOK N W w)
    (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) (hW : 4 ≤ W)
    (Y Y' : Finset (CS n N)) (X : Lat3.Link n → ℝ) :
    ∑ c ∈ Y', w (iota N c 0) ^ 2 * Ssum Y X c ≤
      108 * ∑ c' ∈ Y.filter (fun c' => ∃ c ∈ Y', Touch c c'), w (iota N c' 0) ^ 2 * Ener N (Xc N c' X) := by
  have e1 : ∀ c, w (iota N c 0) ^ 2 * Ssum Y X c =
      ∑ c' ∈ Y, if Touch c c' then w (iota N c 0) ^ 2 * Ener N (Xc N c' X) else 0 := by
    intro c
    unfold Ssum
    rw [Finset.mul_sum, Finset.sum_filter]
  simp_rw [e1]
  calc ∑ c ∈ Y', ∑ c' ∈ Y, (if Touch c c' then w (iota N c 0) ^ 2 * Ener N (Xc N c' X) else 0)
      ≤ ∑ c ∈ Y', ∑ c' ∈ Y, (if Touch c c' then 4 * (w (iota N c' 0) ^ 2 * Ener N (Xc N c' X)) else 0) := by
        refine Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun c' _ => ?_))
        split_ifs with ht
        · have hdd : dst (iota N c' 0) (iota N c 0) ≤ 2 * N :=
            dst_cells hN hd hge ht (zero_mem_Vf N) (zero_mem_Vf N)
          have := wsq_le hw hN hW hdd
          have hE := Ener_nonneg N (Xc N c' X)
          nlinarith
        · exact le_refl _
    _ = ∑ c' ∈ Y, ∑ c ∈ Y', (if Touch c c' then 4 * (w (iota N c' 0) ^ 2 * Ener N (Xc N c' X)) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ c' ∈ Y, if ∃ c ∈ Y', Touch c c' then 27 * (4 * (w (iota N c' 0) ^ 2 * Ener N (Xc N c' X))) else 0 := by
        refine Finset.sum_le_sum (fun c' _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h0 : 0 ≤ 4 * (w (iota N c' 0) ^ 2 * Ener N (Xc N c' X)) := by
          have := Ener_nonneg N (Xc N c' X); positivity
        split_ifs with hex
        · have hcard : ((Y'.filter (fun c => Touch c c')).card : ℝ) ≤ 27 := by
            exact_mod_cast touch_card Y' c'
          exact mul_le_mul_of_nonneg_right hcard h0
        · have : Y'.filter (fun c => Touch c c') = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro c hc ht
            exact hex ⟨c, hc, ht⟩
          rw [this]; simp
    _ = 108 * ∑ c' ∈ Y.filter (fun c' => ∃ c ∈ Y', Touch c c'), w (iota N c' 0) ^ 2 * Ener N (Xc N c' X) := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun c _ => by ring)

end
end Cube
end UVLean
