/- Reply 22, A5, part 10: **A5**, the fibre integral. No `sorry`. -/
import LongTable.S10j4

open MeasureTheory
open scoped ENNReal

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

open Classical in
theorem A5_step1 (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (V : Conf n G) (F : Conf n' G → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ hh, F (Ucfg N hh V) ∂(eta n' G) =
      ∫⁻ h, F (Ucfg N (ext1 N h) V) ∂(Measure.pi fun _ : Xfree n' N => haarP G) := by
  have hmp := restrict_mp (n' := n') (G := G) N
  have hmeas : Measurable (fun h : Xfree n' N → G => F (Ucfg N (ext1 N h) V)) :=
    hF.comp ((measurable_Ucfg2 (n := n) (n' := n') (G := G) N).comp
      ((measurable_ext1 (G := G) N).prodMk measurable_const))
  rw [← hmp.lintegral_comp hmeas]
  unfold eta
  refine lintegral_congr fun hh => ?_
  congr 1
  refine Ucfg_congr_free N _ _ V (fun l hl => ?_)
  rw [show ext1 N (fun e : Xfree n' N => hh e.1) l = hh l from by
    have := ext1_free N (fun e : Xfree n' N => hh e.1) ⟨l, hl⟩
    simpa using this]

end Blk
end Lat3
end UVLean
