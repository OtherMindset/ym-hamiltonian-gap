/- Reply 15, job G: Theorem 8b. `E4 ∧ S0 ∧ Na ∧ Rep ⟹ Lev1Meas`, and the final form `Hyp8bS ⟹ PartH'`. -/
import LongTable.HypFirst

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section T8b
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

theorem chain2_zero (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K L₀ M₀ : ℕ) (c l0 : ℝ) (j : ℕ)
    (ch : Choice2 Lg) (θ : Bool) {tl : Chain.Tail} (hd : Chain.Head tl) :
    chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd 0 =
      if θ then Chain.levelStep Lg hd.N0 hd.h0 (ch.E.p 0 (tau c l0 j)) (g0 θ (tau c l0 j))
          (nuZero D hK hP K L₀ M₀ c l0 j θ hd)
      else Chain.noiseStep Lg D (tl.m 0) (ch.s l0 j) (ch.phalf (tau c l0 j)) (Params.gg (tau c l0 j) 1)
          (Chain.levelStep Lg hd.N0 hd.h0 (ch.E.p 0 (tau c l0 j)) (g0 θ (tau c l0 j))
            (nuZero D hK hP K L₀ M₀ c l0 j θ hd)) := by
  unfold chain2 Chain.theoryChain Chain.chainFrom Chain.firstStep
  rfl

theorem lev1Meas_of_8b (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K : ℕ) (c : ℝ) (hc : 0 < c)
    (ch : Choice2 Lg) (ex : Extra Lg) (hs : ∀ l0 j μ, 0 < ch.s l0 j μ)
    (hE4 : E4 Lg D hK hP K c ch ex) (hS0 : S0 Lg K c ch ex) (hNa : Na Lg D K c ch ex)
    (hRep : Rep Lg c ch ex) (hC : C1sum Lg c ch ex) : Lev1Meas Lg D hK hP K c ch := by
  intro L₀ M₀ hL hM hLe hMe
  obtain ⟨⟨Q, hQ, _, a1, ha1, hdata⟩, _, hmeas⟩ := hE4
  obtain ⟨a2, ha2, hm⟩ := hmeas L₀ M₀ hL hM hLe hMe
  obtain ⟨Pk, PR, _, _, a3, ha3, hS⟩ := hS0
  obtain ⟨a4, ha4, hN⟩ := hNa
  obtain ⟨a5, ha5, hR⟩ := hRep
  obtain ⟨a6, ha6, hH⟩ := hypH_first Lg hQ
  obtain ⟨a7, ha7, hHm⟩ := hypH_mid Lg
  obtain ⟨a8, ha8, hTor⟩ := torus_head hc L₀ M₀ hL hM
  refine ⟨min a1 (min a2 (min a3 (min a4 (min a5 (min a6 (min a7 a8)))))), by positivity, ?_⟩
  intro l0 hl j hj θ tl hd _ hHead
  simp only [lt_min_iff] at hj
  obtain ⟨hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8⟩ := hj
  set a := tau c l0 j with hadef
  have ha : 0 < a := by
    rw [hadef]; unfold tau
    have : 0 < Real.sqrt l0 := lt_of_lt_of_le one_pos (sqrt_range hl).1
    positivity
  have hK0 : 0 ≤ a ^ K := by positivity
  have hN0 : hd.N0 = Nfirst θ a := hHead.N0_eq
  have h' : ∀ k, Chain.n3 hd.L hd.Nt k = Nfirst θ a * tl.m 0 k := fun k => by rw [← hN0]; exact hd.h0 k
  obtain ⟨hTA, hTB⟩ := hTor l0 hl j hj8 θ tl hd hHead
  have hTA' : TorusOK a (Nfirst θ a) (Chain.n3 hd.L hd.Nt) (tl.m 0) := by rw [← hN0]; exact hTA
  haveI := isFinite_nuZero D hK hP K L₀ M₀ c l0 j θ hd
  obtain ⟨hdκ, hdR, hdp, hdg, hdη⟩ := hdata l0 hl j hj1 θ
  have hH0 := hH a ha hj6 θ _ hdg hdη
  have hA := hm l0 hl j hj2 θ tl hd hHead
  obtain ⟨hmg, hmp, hmη, _, _, hS1⟩ := hS l0 hl j hj3 θ
  have hS2 := hS1 hH0 (Chain.n3 hd.L hd.Nt) (tl.m 0) h' hTA' _ (ex.cvol θ l0 j) (a ^ K) hA
  have hlv : Chain.levelStep Lg hd.N0 hd.h0 (ch.E.p 0 a) (g0 θ a) (nuZero D hK hP K L₀ M₀ c l0 j θ hd) =
      Chain.levelStep Lg (Nfirst θ a) h' (ch.E.p 0 a) (g0 θ a) (nuZero D hK hP K L₀ M₀ c l0 j θ hd) :=
    levelStep_congr Lg hN0 hd.h0 h' _ _ _
  rw [chain2_zero]
  cases θ
  · -- theory I: block step, then noise step
    simp only [Bool.false_eq_true, if_false] at hS2 ⊢
    rw [hlv]
    haveI := isFinite_levelStep Lg (Nfirst false a) h' (ch.E.p 0 a) (g0 false a)
      (nuZero D hK hP K L₀ M₀ c l0 j false hd)
    obtain ⟨hng, hnp, hN2⟩ := hN l0 hl j hj4
    have hHm' := hHm a ha hj7 (ex.mid false l0 j) hmg hmη
    have hS3 := hN2 hHm' (tl.m 0) hTB _ _ _ hS2
    refine approx_congr hS3 ?_ (by linarith)
    intro U hU
    obtain ⟨hr1, _⟩ := hR l0 hl j hj5 (tl.m 0) hTB U hU
    rw [(hC l0 j).1, hr1]
    simp only [Nfirst]; push_cast; ring
  · -- theory II: one block step
    simp only [if_true] at hS2 ⊢
    rw [hlv]
    refine approx_congr hS2 ?_ (by linarith)
    intro U hU
    obtain ⟨_, hr2⟩ := hR l0 hl j hj5 (tl.m 0) hTB U (by simpa using hU)
    rw [(hC l0 j).2, hr2]
    simp only [Nfirst]; push_cast; ring

/-- **Final form** (reply 15): the statements that remain, all visible; `Lev1Meas` is no longer among them. -/
def Hyp8bS (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K : ℕ) : Prop :=
  ∃ c0 > 0, ∀ c ∈ Icc (c0 / 8) (c0 / 2), ∃ (ch : Choice2 Lg) (ex : Extra Lg),
    (∀ l0 j μ, 0 < ch.s l0 j μ) ∧ EnvOK ch.E ∧ S Lg K ch ∧ Sc Lg ch ∧ Lev1Data Lg c ch ∧
    E4 Lg D hK hP K c ch ex ∧ S0 Lg K c ch ex ∧ Na Lg D K c ch ex ∧ Rep Lg c ch ex ∧ C1sum Lg c ch ex ∧
    Tgood2 Lg D hK hP K c ch

theorem hyp8aS_of_8bS (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K : ℕ)
    (h : Hyp8bS Lg D hK hP K) : Hyp8aS Lg D hK hP K := by
  obtain ⟨c0, hc0, H⟩ := h
  refine ⟨c0, hc0, fun c hc => ?_⟩
  obtain ⟨ch, ex, hs, hE, hSS, hSc, hL1, hE4, hS0, hNa, hRep, hC, hTg⟩ := H c hc
  have hcpos : 0 < c := lt_of_lt_of_le (by linarith [hc0]) hc.1
  exact ⟨ch, hs, hE, hSS, hSc, hL1,
    lev1Meas_of_8b Lg D hK hP K c hcpos ch ex hs hE4 hS0 hNa hRep hC, hTg⟩

theorem partH'_of_8b (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (K : ℕ)
    (hK6 : 6 ≤ K) (hSL : SLmod8 D K) (h : Hyp8bS Lg D hK hP K) : PartH' (Zfun D) :=
  partH'_of_8a Lg D hK hP hC K hK6 hSL (hyp8aS_of_8bS Lg D hK hP K h)

end T8b
end Stmt2
end UVLean
