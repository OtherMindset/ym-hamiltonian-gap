/- Reply 14, theorem 8a: the induction along the chain (`Approx` at every level `≤ k`). -/
import LongTable.ActDiff
import LongTable.TailExists

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section M
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- The body of `S` at a fixed `a`. -/
def StepAt (K : ℕ) (ch : Choice2 Lg) (P : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i < Params.kk a → ∀ x : Datum Lg,
      InLevel Lg ch.E a i x → HypH Lg a (Params.NN a) x →
        InLevel Lg ch.E a (i + 1) (ch.nxt a i x) ∧
        (ch.nxt a i x).η ≤ P a * x.η + (Params.NN a : ℝ) ^ 700 * x.g + (Params.NN a : ℝ) ^ 700 * x.η ^ 2 ∧
        ∀ (n' n : Lat3.Tor) [∀ k, NeZero (n' k)] [∀ k, NeZero (n k)] (h : ∀ k, n' k = Params.NN a * n k),
          TorusOK a (Params.NN a) n' n →
          ∀ (ν : Measure (Lat3.Conf n' G)) [IsFiniteMeasure ν] (c_in ε_in : ℝ),
            Approx (Lat3.eta n' G) ν (Lat3.Dgood Lg n' (ch.E.p i a) x.g)
                (fun U => c_in * cells n' + x.act Lg n' U) ε_in →
            Approx (Lat3.eta n G) (Chain.levelStep Lg (Params.NN a) h (ch.E.p i a) x.g ν)
                (Lat3.Dgood Lg n (ch.E.p (i + 1) a) (Params.gg a (i + 1)))
                (fun V => ((Params.NN a : ℝ) ^ 3 * c_in + ch.cstep a i x) * cells n +
                  (ch.nxt a i x).act Lg n V) (ε_in + a ^ K)

theorem S_iff (K : ℕ) (ch : Choice2 Lg) :
    S Lg K ch ↔ ∃ P : ℝ → ℝ, IsPolylog P ∧ ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 < a → a < a₀ → StepAt Lg K ch P a :=
  Iff.rfl

/-- The data and constants along the chain: index `i` is level `i + 1`. -/
noncomputable def iterD (ch : Choice2 Lg) (a : ℝ) (x₁ : Datum Lg) (c₁ : ℝ) : ℕ → Datum Lg × ℝ
  | 0 => (x₁, c₁)
  | i + 1 => (ch.nxt a (i + 1) (iterD ch a x₁ c₁ i).1,
      (Params.NN a : ℝ) ^ 3 * (iterD ch a x₁ c₁ i).2 + ch.cstep a (i + 1) (iterD ch a x₁ c₁ i).1)

theorem holC_one (R : ℕ) (w : Fin 3 → ℕ) (I : Fin 3) :
    Lat3.holC (fun _ : Lat3.CubeLink R => (1 : G)) w I = 1 := by
  have h : ∀ q, Lat3.extC (fun _ : Lat3.CubeLink R => (1 : G)) q = 1 := by
    intro q; unfold Lat3.extC; split_ifs <;> rfl
  simp [Lat3.holC, h]

theorem Datum.eta_nonneg (x : Datum Lg) (h : 0 ≤ x.p * x.g) : 0 ≤ x.η := by
  have := x.d.ω_bound (c := fun _ => (1 : G)) (fun w I _ => by
    refine ⟨?_, ?_⟩
    · rw [holC_one, Lg.dist1_one]; norm_num
    · rw [holC_one, Lat3.Fhol_one]; simpa using h)
  exact le_trans (abs_nonneg _) this

/-! ### Finiteness of the chain -/

theorem isFinite_noiseLaw (D : Gauge G) (hK : KernelFacts D) (n : Lat3.Tor) [∀ i, NeZero (n i)]
    (s : Fin 3 → ℝ) (hs : ∀ μ, 0 < s μ) (g : ℝ) (hg : g ≠ 0) : IsFiniteMeasure (Chain.noiseLaw D n s g) := by
  unfold Chain.noiseLaw
  have : ∀ b : Lat3.Link n, IsFiniteMeasure ((haarP G).withDensity fun z => ENNReal.ofReal (D.p (s b.2 * g ^ 2) z)) := by
    intro b
    refine isFiniteMeasure_withDensity_ofReal ?_
    have ht : 0 < s b.2 * g ^ 2 := mul_pos (hs _) (by positivity)
    have hc : Continuous (D.p (s b.2 * g ^ 2)) := by
      have := hK.cont.comp_continuous (f := fun z : G => ((s b.2 * g ^ 2, z) : ℝ × G)) (by fun_prop)
        (fun z => ⟨ht, mem_univ _⟩)
      exact this
    exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
  infer_instance

theorem isFinite_nu0 (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (j : ℕ) (L Nt : ℕ) [NeZero L] [NeZero Nt] : IsFiniteMeasure (Chain.nu0 (L := L) D hK hP lam hτ j Nt) := by
  unfold Chain.nu0
  refine isFiniteMeasure_withDensity_ofReal ?_
  have hc := Chain.cont_w0 (L := L) (G := G) D hK hP lam hτ j (Nt := Nt)
  exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral

theorem isFinite_nuZero (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K L₀ M₀ : ℕ) (c l0 : ℝ)
    (j : ℕ) (θ : Bool) {tl : Chain.Tail} (hd : Chain.Head tl) :
    IsFiniteMeasure (nuZero D hK hP K L₀ M₀ c l0 j θ hd) := by
  unfold nuZero
  split_ifs with h
  · exact isFinite_nu0 D hK hP _ h _ _ _
  · infer_instance

theorem isFinite_chain2 (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K L₀ M₀ : ℕ) (c l0 : ℝ)
    (j : ℕ) (ch : Choice2 Lg) (θ : Bool) {tl : Chain.Tail} (hd : Chain.Head tl)
    (hs : ∀ μ, 0 < ch.s l0 j μ) (ha : 0 < tau c l0 j) (i : ℕ) :
    IsFiniteMeasure (chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd i) := by
  haveI := isFinite_nuZero D hK hP K L₀ M₀ c l0 j θ hd
  have hg1 : Params.gg (tau c l0 j) 1 ≠ 0 := (Real.sqrt_pos.2 (Params.mesh_pos ha 1)).ne'
  induction i with
  | zero =>
    unfold chain2 Chain.theoryChain Chain.chainFrom Chain.firstStep
    cases θ
    · simp only [Bool.false_eq_true, if_false]
      haveI := isFinite_noiseLaw D hK (tl.m 0) (ch.s l0 j) hs (Params.gg (tau c l0 j) 1) hg1
      unfold Chain.noiseStep
      infer_instance
    · simp only [if_true]
      unfold Chain.levelStep; infer_instance
  | succ i ih =>
    haveI := ih
    show IsFiniteMeasure (Chain.levelStep Lg (tl.N i) (tl.h i) _ _ (chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd i))
    infer_instance

/-- The induction along the chain. The hypotheses: `S` at this `a` (`hSa`), the tail and its tori, the
level-1 `Approx` (`h1`) and `HypH` along the data (`hH`). -/
theorem chain_approx (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K L₀ M₀ : ℕ) (c l0 : ℝ)
    (j : ℕ) (ch : Choice2 Lg) (θ : Bool) {tl : Chain.Tail} (hd : Chain.Head tl) (P : ℝ → ℝ)
    (hs : ∀ μ, 0 < ch.s l0 j μ) (ha : 0 < tau c l0 j)
    (hSa : StepAt Lg K ch P (tau c l0 j)) (hTail : TailFor2 (tau c l0 j) tl)
    (hcells : ∀ i, (cells (tl.m i) : ℝ) ≤ (tau c l0 j) ^ (-4 : ℤ))
    (hsides : ∀ i μ, (tau c l0 j) ^ (-(26 * (nn : ℝ))) ≤ (tl.m i μ : ℝ))
    (x₁ : Datum Lg) (c₁ : ℝ) (hx₁ : InLevel Lg ch.E (tau c l0 j) 1 x₁)
    (h1 : Approx (Lat3.eta (tl.m 0) G) (chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd 0)
        (Lat3.Dgood Lg (tl.m 0) (ch.E.p 1 (tau c l0 j)) (Params.gg (tau c l0 j) 1))
        (fun U => c₁ * cells (tl.m 0) + x₁.act Lg (tl.m 0) U) (3 * (tau c l0 j) ^ K))
    (hH : ∀ i, 1 ≤ i → i < Params.kk (tau c l0 j) →
      HypH Lg (tau c l0 j) (Params.NN (tau c l0 j)) (iterD Lg ch (tau c l0 j) x₁ c₁ (i - 1)).1) :
    ∀ i, i + 1 ≤ Params.kk (tau c l0 j) →
      InLevel Lg ch.E (tau c l0 j) (i + 1) (iterD Lg ch (tau c l0 j) x₁ c₁ i).1 ∧
      Approx (Lat3.eta (tl.m i) G) (chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd i)
        (Lat3.Dgood Lg (tl.m i) (ch.E.p (i + 1) (tau c l0 j)) (Params.gg (tau c l0 j) (i + 1)))
        (fun U => (iterD Lg ch (tau c l0 j) x₁ c₁ i).2 * cells (tl.m i) +
          (iterD Lg ch (tau c l0 j) x₁ c₁ i).1.act Lg (tl.m i) U) ((3 + i) * (tau c l0 j) ^ K) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨hx₁, ?_⟩
    simpa [iterD] using h1
  | succ i ih =>
    intro hi
    obtain ⟨hIn, hAp⟩ := ih (by omega)
    set a := tau c l0 j with hadef
    set x := (iterD Lg ch a x₁ c₁ i).1 with hx
    have hlev1 : 1 ≤ i + 1 := by omega
    have hlev2 : i + 1 < Params.kk a := by omega
    have hHyp : HypH Lg a (Params.NN a) x := by
      have := hH (i + 1) hlev1 hlev2
      simpa using this
    obtain ⟨hnext, _, hmeas⟩ := hSa (i + 1) hlev1 hlev2 x hIn hHyp
    have hN : tl.N i = Params.NN a := by rw [hTail i, if_pos hlev2]
    have hh : ∀ k, tl.m i k = Params.NN a * tl.m (i + 1) k := fun k => by rw [← hN]; exact tl.h i k
    haveI := isFinite_chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd hs ha i
    have hcm : chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd (i + 1) =
        Chain.levelStep Lg (Params.NN a) hh (ch.E.p (i + 1) a) x.g
          (chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd i) := by
      have e : x.g = Params.gg a (i + 1) := hIn.2.2.2
      rw [e]
      show Chain.levelStep Lg (tl.N i) (tl.h i) _ _ _ = _
      exact levelStep_congr Lg hN _ _ _ _ _
    have hTor : TorusOK a (Params.NN a) (tl.m i) (tl.m (i + 1)) :=
      ⟨hh, hcells i, fun k => hsides (i + 1) k⟩
    have e : x.g = Params.gg a (i + 1) := hIn.2.2.2
    have hAp' : Approx (Lat3.eta (tl.m i) G) (chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd i)
        (Lat3.Dgood Lg (tl.m i) (ch.E.p (i + 1) a) x.g)
        (fun U => (iterD Lg ch a x₁ c₁ i).2 * cells (tl.m i) + x.act Lg (tl.m i) U) ((3 + i) * a ^ K) := by
      rw [e]; exact hAp
    have := hmeas (tl.m i) (tl.m (i + 1)) hh hTor
      (chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd i) (iterD Lg ch a x₁ c₁ i).2 ((3 + i) * a ^ K) hAp'
    refine ⟨hnext, ?_⟩
    rw [hcm]
    have e1 : (3 + ((i + 1 : ℕ) : ℝ)) * a ^ K = (3 + i) * a ^ K + a ^ K := by push_cast; ring
    rw [e1]
    exact this

end M
end Stmt2
end UVLean
