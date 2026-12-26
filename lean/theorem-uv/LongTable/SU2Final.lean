/- Lemma SL for SU(2): no hypotheses left (`GaussSU2` is proved in GaussSU2Real). -/
import LongTable.GaussSU2Data
import LongTable.GaussSU2Real

namespace UVLean

/-- **`GaussSU2`**: `p_t(g) e^{d(g)²/8t} ≤ 128 p_{4t}(g)` for `0 < t ≤ 1/4`. -/
theorem GaussSU2_true : Gauss.GaussSU2 :=
  GaussSU2Red.gaussSU2_of_NIneq GaussSU2Red.NIneq_true

/-- **Lemma SL for SU(2)** — no hypotheses left. `C` depends on `T` only; valid for `m ≥ max 2 (2T)`. -/
theorem SL_SU2 {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (lam : ℝ), 0 ≤ lam → ∀ m : ℕ, 2 ≤ m → 2 * T ≤ m →
      |Real.log (Zn SU2 lam T L m) - Real.log (Zfun SU2 lam L T)| ≤
        C * lam * (L : ℝ) ^ 2 * Real.sqrt (1 + lam * T / m) / Real.sqrt m :=
  SL_SU2_of_gauss GaussSU2_true hT

end UVLean
