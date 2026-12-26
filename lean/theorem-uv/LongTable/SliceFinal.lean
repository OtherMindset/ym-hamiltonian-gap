/- Slice independence, final: for U(1) and SU(2), `Z_m → Zfun` along all `m`.

   READ BEFORE CITING THE RATE. The constant `K` in `slice_rate_*` contains a bound `M` on the heat
   kernels of the form `C^(2 L²)`, so on the tori of Theorem UV (`L ~ 1/a`) it grows exponentially in
   `1/a²`. The rate therefore cannot replace Lemma SL (`|log Z_m - log Z| ≤ a^K`); what later parts use
   from this file is only the limit along all `m` (`slice_U1`, `slice_SU2`). -/
import LongTable.SliceIndep
import LongTable.SliceU1
import LongTable.SliceSU2

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean

/-- **U(1), slice independence with rate.** -/
theorem slice_rate_U1 (L : ℕ) [NeZero L] {lam : ℝ} (hl : 0 ≤ lam) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, ∀ n : ℕ, |Zm U1 lam T L (n + 2) - Zfun U1 lam L T| ≤ K / Real.sqrt ((n : ℝ) + 2) :=
  slice_rate U1 U1k.kernelFacts_U1 U1_plaq U1_plaqConj sliceU1 hl hT

/-- **U(1): `Z_m → Zfun` along all `m`.** -/
theorem slice_U1 (L : ℕ) [NeZero L] {lam : ℝ} (hl : 0 ≤ lam) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => Zm U1 lam T L (n + 2)) atTop (𝓝 (Zfun U1 lam L T)) :=
  slice_independence U1 U1k.kernelFacts_U1 U1_plaq U1_plaqConj sliceU1 hl hT

/-- **SU(2), slice independence with rate.** -/
theorem slice_rate_SU2 (L : ℕ) [NeZero L] {lam : ℝ} (hl : 0 ≤ lam) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, ∀ n : ℕ, |Zm SU2 lam T L (n + 2) - Zfun SU2 lam L T| ≤ K / Real.sqrt ((n : ℝ) + 2) :=
  slice_rate SU2 SU2k.kernelFacts_SU2 SU2_plaq SU2_plaqConj sliceSU2 hl hT

/-- **SU(2): `Z_m → Zfun` along all `m`.** -/
theorem slice_SU2 (L : ℕ) [NeZero L] {lam : ℝ} (hl : 0 ≤ lam) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => Zm SU2 lam T L (n + 2)) atTop (𝓝 (Zfun SU2 lam L T)) :=
  slice_independence SU2 SU2k.kernelFacts_SU2 SU2_plaq SU2_plaqConj sliceSU2 hl hT

end UVLean

#print axioms UVLean.sliceU1
#print axioms UVLean.sliceSU2
#print axioms UVLean.slice_rate_U1
#print axioms UVLean.slice_U1
#print axioms UVLean.slice_rate_SU2
#print axioms UVLean.slice_SU2
