/- Reply 17, step 7: `C1sum` is no longer a hypothesis.  The constant `c1` of the level-1 data is *defined* from the
   data of the first steps (`Choice2.withC1`), so `C1sum` is a theorem (`c1sum_withC1`), not an assumption.
   The statements that remain are `Hyp8cS` below. -/
import LongTable.Cor8a

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section T8c
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- `ch` with `c1` replaced by the constant per level-1 cell computed from the data of the first steps. -/
noncomputable def Choice2.withC1 (ch : Choice2 Lg) (ex : Extra Lg) (c : ℝ) : Choice2 Lg :=
  { ch with
    c1 := fun θ l0 j =>
      if θ then
        ((Nfirst true (tau c l0 j) : ℕ) : ℝ) ^ 3 * ex.cvol true l0 j + ex.cmid true l0 j - ex.e true l0 j
      else
        ((Nfirst false (tau c l0 j) : ℕ) : ℝ) ^ 3 * ex.cvol false l0 j + ex.cmid false l0 j +
          ex.cnoi l0 j - ex.e false l0 j }

theorem c1sum_withC1 (ch : Choice2 Lg) (ex : Extra Lg) (c : ℝ) : C1sum Lg c (ch.withC1 Lg ex c) ex := by
  intro l0 j
  exact ⟨by simp [Choice2.withC1], by simp [Choice2.withC1]⟩

/-- The statements that remain (reply 17): as `Hyp8bS`, but `c1` is defined, not assumed. All are not proved. -/
def Hyp8cS (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K : ℕ) : Prop :=
  ∃ c0 > 0, ∀ c ∈ Icc (c0 / 8) (c0 / 2), ∃ (ch0 : Choice2 Lg) (ex : Extra Lg),
    (∀ l0 j μ, 0 < (ch0.withC1 Lg ex c).s l0 j μ) ∧ EnvOK (ch0.withC1 Lg ex c).E ∧
    S Lg K (ch0.withC1 Lg ex c) ∧ Sc Lg (ch0.withC1 Lg ex c) ∧ Lev1Data Lg c (ch0.withC1 Lg ex c) ∧
    E4 Lg D hK hP K c (ch0.withC1 Lg ex c) ex ∧ S0 Lg K c (ch0.withC1 Lg ex c) ex ∧
    Na Lg D K c (ch0.withC1 Lg ex c) ex ∧ Rep Lg c (ch0.withC1 Lg ex c) ex ∧
    Tgood2 Lg D hK hP K c (ch0.withC1 Lg ex c)

theorem hyp8bS_of_8cS (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K : ℕ)
    (h : Hyp8cS Lg D hK hP K) : Hyp8bS Lg D hK hP K := by
  obtain ⟨c0, hc0, H⟩ := h
  refine ⟨c0, hc0, fun c hc => ?_⟩
  obtain ⟨ch0, ex, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := H c hc
  exact ⟨ch0.withC1 Lg ex c, ex, h1, h2, h3, h4, h5, h6, h7, h8, h9, c1sum_withC1 Lg ch0 ex c, h10⟩

theorem partH'_of_8c (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (K : ℕ)
    (hK6 : 6 ≤ K) (hSL : SLmod8 D K) (h : Hyp8cS Lg D hK hP K) : PartH' (Zfun D) :=
  partH'_of_8b Lg D hK hP hC K hK6 hSL (hyp8bS_of_8cS Lg D hK hP K h)

end T8c

theorem partH'_U1_of_8c (K : ℕ) (hK6 : 6 ≤ K)
    (h : Hyp8cS Lat3.lieU1 U1 U1k.kernelFacts_U1 U1_plaq K) : PartH' (Zfun U1) :=
  partH'_of_8c Lat3.lieU1 U1 U1k.kernelFacts_U1 U1_plaq U1_plaqConj K hK6 (SL_module8_U1 K) h

theorem partH'_SU2_of_8c (K : ℕ) (hK6 : 6 ≤ K)
    (h : Hyp8cS Lat3.lieSU2 SU2 SU2k.kernelFacts_SU2 SU2_plaq K) : PartH' (Zfun SU2) :=
  partH'_of_8c Lat3.lieSU2 SU2 SU2k.kernelFacts_SU2 SU2_plaq SU2_plaqConj K hK6 (SL_module8_SU2 K) h

theorem UV_U1_of_8c (K : ℕ) (hK6 : 6 ≤ K)
    (h : Hyp8cS Lat3.lieU1 U1 U1k.kernelFacts_U1 U1_plaq K) : TheoremUV (Zfun U1) :=
  TheoremUV_U1' (partH'_U1_of_8c K hK6 h)

theorem UV_SU2_of_8c (K : ℕ) (hK6 : 6 ≤ K)
    (h : Hyp8cS Lat3.lieSU2 SU2 SU2k.kernelFacts_SU2 SU2_plaq K) : TheoremUV (Zfun SU2) :=
  TheoremUV_SU2'' (partH'_SU2_of_8c K hK6 h)

end Stmt2
end UVLean
