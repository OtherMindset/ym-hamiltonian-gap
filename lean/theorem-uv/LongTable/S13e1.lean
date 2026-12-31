/- Reply 33, job K3: lemma Q (first order of `Log` of a product).  No `sorry`. -/
import LongTable.S13d3

namespace UVLean
namespace Lat3
namespace Blk

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {Lg : LieData G}

/-- **Q.** `dist1 h, dist1 k ≤ s ≤ 1/200` gives `‖Log(hk) − Log h − Log k‖ ≤ 4 C s²`. -/
theorem Q_first (E : LieEst Lg) (h k : G) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 200)
    (hh : Lg.dist1 h ≤ s) (hk : Lg.dist1 k ≤ s) :
    ‖Lg.Log (h * k) - Lg.Log h - Lg.Log k‖ ≤ 4 * E.C * s ^ 2 := by
  have hhk : Lg.dist1 (h * k) ≤ 2 * s := (E.dist_mul h k).trans (by linarith)
  have h4 : Lg.dist1 (h * k) < 1 / 4 := by linarith
  have h3 : Lg.dist1 (h * k)⁻¹ ≤ 2 * s := by rw [Lg.dist1_inv]; exact hhk
  have h0 : Lg.dist1 (1 : G) ≤ 2 * s := by rw [Lg.dist1_one]; linarith
  have six := E.log_sum6 h k (h * k)⁻¹ 1 1 1 (2 * s) (by linarith) (by linarith) (by linarith) (by linarith) h3 h0 h0 h0
    (by group)
  rw [Lg.Log_inv _ h4, Lg.Log_one] at six
  have : Lg.Log h + Lg.Log k + -Lg.Log (h * k) + 0 + 0 + 0 = -(Lg.Log (h * k) - Lg.Log h - Lg.Log k) := by abel
  rw [this, norm_neg] at six
  calc _ ≤ E.C * (2 * s) ^ 2 := six
    _ = 4 * E.C * s ^ 2 := by ring

end Blk
end Lat3
end UVLean
