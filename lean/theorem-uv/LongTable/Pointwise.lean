/- Theorem 8a: the bookkeeping at one `(l0, j)`. -/
import LongTable.NuZeroFacts

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem log_assembly {X : Type} [MeasurableSpace X] (η μ₁ μ₂ : Measure X) (S : Set X)
    (hS : MeasurableSet S) (f₁ f₂ : X → ℝ) (ε₁ ε₂ Γ e δ δ' v₁ v₂ Z₁ Z₂ : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (h₁ : Approx η μ₁ S f₁ ε₁) (h₂ : Approx η μ₂ S f₂ ε₂)
    (hf : ∀ x ∈ S, |f₁ x - f₂ x - Γ| ≤ e)
    (a1 : ENNReal.ofReal ((1 - δ) * v₁) ≤ μ₁ S) (a1' : μ₁ S ≤ ENNReal.ofReal v₁)
    (a2 : ENNReal.ofReal ((1 - δ) * v₂) ≤ μ₂ S) (a2' : μ₂ S ≤ ENNReal.ofReal v₂)
    (hz₁ : |Real.log v₁ - Real.log Z₁| ≤ δ') (hz₂ : |Real.log v₂ - Real.log Z₂| ≤ δ') :
    |(Real.log Z₁ - Real.log Z₂) + Γ| ≤ ε₁ + ε₂ + e + 2 * δ + 2 * δ' := by
  have hc := close_of_approx η μ₁ μ₂ S f₁ f₂ ε₁ ε₂ Γ e h₁ h₂ hf
  have h := abs_log_sub_le μ₁ μ₂ S hS hv₁ hv₂ hδ0 hδ a1 a1' a2 a2' hc
  have e1 : (Real.log Z₁ - Real.log Z₂) + Γ =
      (Real.log v₁ - Real.log v₂ - (-Γ)) - (Real.log v₁ - Real.log Z₁) + (Real.log v₂ - Real.log Z₂) := by ring
  rw [e1]
  have t1 := abs_sub (Real.log v₁ - Real.log v₂ - (-Γ)) (Real.log v₁ - Real.log Z₁)
  have t2 := abs_add_le ((Real.log v₁ - Real.log v₂ - (-Γ)) - (Real.log v₁ - Real.log Z₁))
    (Real.log v₂ - Real.log Z₂)
  linarith

section M
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- The bookkeeping at one `(l0, j)`: from the chain `Approx` at level `k`, the ζ-bound and `Tgood`,
to the difference of the two `log Z`. Everything about smallness of `a` is a hypothesis. -/
theorem pointwise (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K L₀ M₀ : ℕ) (c l0 : ℝ) (j : ℕ)
    (ch : Choice2 Lg) (hs : ∀ μ, 0 < ch.s l0 j μ) (Pc : ℝ) {tl : Chain.Tail} (hdI hdII : Chain.Head tl)
    (hT : TailFor2 (tau c l0 j) tl) (hHI : HeadFor c l0 L₀ M₀ j false hdI) (hHII : HeadFor c l0 L₀ M₀ j true hdII)
    (ha0 : 0 < tau c l0 j) (ha1 : tau c l0 j < 1) (haK : (tau c l0 j) ^ K ≤ 1 / 2) (P : ℝ → ℝ)
    (hSa : StepAt Lg K ch P (tau c l0 j))
    (hcells : ∀ i, (cells (tl.m i) : ℝ) ≤ (tau c l0 j) ^ (-4 : ℤ))
    (hsides : ∀ i μ, (tau c l0 j) ^ (-(26 * (nn : ℝ))) ≤ (tl.m i μ : ℝ))
    (hchI : ∀ i, i + 1 ≤ Params.kk (tau c l0 j) →
      InLevel Lg ch.E (tau c l0 j) (i + 1) (iterD Lg ch (tau c l0 j) (ch.dat1 false l0 j) (ch.c1 false l0 j) i).1 ∧
      (i + 1 < Params.kk (tau c l0 j) → HypH Lg (tau c l0 j) (Params.NN (tau c l0 j))
        (iterD Lg ch (tau c l0 j) (ch.dat1 false l0 j) (ch.c1 false l0 j) i).1))
    (hchII : ∀ i, i + 1 ≤ Params.kk (tau c l0 j) →
      InLevel Lg ch.E (tau c l0 j) (i + 1) (iterD Lg ch (tau c l0 j) (ch.dat1 true l0 j) (ch.c1 true l0 j) i).1 ∧
      (i + 1 < Params.kk (tau c l0 j) → HypH Lg (tau c l0 j) (Params.NN (tau c l0 j))
        (iterD Lg ch (tau c l0 j) (ch.dat1 true l0 j) (ch.c1 true l0 j) i).1))
    (h1I : Approx (Lat3.eta (tl.m 0) G) (chain2 Lg D hK hP K L₀ M₀ c l0 j ch false hdI 0)
        (Lat3.Dgood Lg (tl.m 0) (ch.E.p 1 (tau c l0 j)) (Params.gg (tau c l0 j) 1))
        (fun U => ch.c1 false l0 j * cells (tl.m 0) + (ch.dat1 false l0 j).act Lg (tl.m 0) U)
        (3 * (tau c l0 j) ^ K))
    (h1II : Approx (Lat3.eta (tl.m 0) G) (chain2 Lg D hK hP K L₀ M₀ c l0 j ch true hdII 0)
        (Lat3.Dgood Lg (tl.m 0) (ch.E.p 1 (tau c l0 j)) (Params.gg (tau c l0 j) 1))
        (fun U => ch.c1 true l0 j * cells (tl.m 0) + (ch.dat1 true l0 j).act Lg (tl.m 0) U)
        (3 * (tau c l0 j) ^ K))
    (ζ1 : ℝ) (hζ1 : 0 ≤ ζ1) (hn1 : (ch.dat1 false l0 j).near Lg (ch.dat1 true l0 j) ζ1)
    (hScA : ∀ i : ℕ, 1 ≤ i → i < Params.kk (tau c l0 j) → ∀ x y : Datum Lg,
      InLevel Lg ch.E (tau c l0 j) i x → InLevel Lg ch.E (tau c l0 j) i y →
      HypH Lg (tau c l0 j) (Params.NN (tau c l0 j)) x → HypH Lg (tau c l0 j) (Params.NN (tau c l0 j)) y →
      ∀ ζ : ℝ, 0 ≤ ζ → x.near Lg y ζ → (ch.nxt (tau c l0 j) i x).near Lg (ch.nxt (tau c l0 j) i y) (Pc * ζ))
    (hpk : 1 ≤ ch.E.p (Params.kk (tau c l0 j)) (tau c l0 j))
    (hTgI : ENNReal.ofReal (1 - (tau c l0 j) ^ K) * nuZero D hK hP K L₀ M₀ c l0 j false hdI Set.univ ≤
        chain2 Lg D hK hP K L₀ M₀ c l0 j ch false hdI (Params.kk (tau c l0 j) - 1)
          (Lat3.Dgood Lg (tl.m (Params.kk (tau c l0 j) - 1)) (ch.E.p (Params.kk (tau c l0 j)) (tau c l0 j))
            (Params.gg (tau c l0 j) (Params.kk (tau c l0 j)))) ∧
      chain2 Lg D hK hP K L₀ M₀ c l0 j ch false hdI (Params.kk (tau c l0 j) - 1)
          (Lat3.Dgood Lg (tl.m (Params.kk (tau c l0 j) - 1)) (ch.E.p (Params.kk (tau c l0 j)) (tau c l0 j))
            (Params.gg (tau c l0 j) (Params.kk (tau c l0 j)))) ≤ nuZero D hK hP K L₀ M₀ c l0 j false hdI Set.univ)
    (hTgII : ENNReal.ofReal (1 - (tau c l0 j) ^ K) * nuZero D hK hP K L₀ M₀ c l0 j true hdII Set.univ ≤
        chain2 Lg D hK hP K L₀ M₀ c l0 j ch true hdII (Params.kk (tau c l0 j) - 1)
          (Lat3.Dgood Lg (tl.m (Params.kk (tau c l0 j) - 1)) (ch.E.p (Params.kk (tau c l0 j)) (tau c l0 j))
            (Params.gg (tau c l0 j) (Params.kk (tau c l0 j)))) ∧
      chain2 Lg D hK hP K L₀ M₀ c l0 j ch true hdII (Params.kk (tau c l0 j) - 1)
          (Lat3.Dgood Lg (tl.m (Params.kk (tau c l0 j) - 1)) (ch.E.p (Params.kk (tau c l0 j)) (tau c l0 j))
            (Params.gg (tau c l0 j) (Params.kk (tau c l0 j)))) ≤ nuZero D hK hP K L₀ M₀ c l0 j true hdII Set.univ)
    (hvI : 0 < (nuZero D hK hP K L₀ M₀ c l0 j false hdI Set.univ).toReal ∧
      nuZero D hK hP K L₀ M₀ c l0 j false hdI Set.univ =
        ENNReal.ofReal (nuZero D hK hP K L₀ M₀ c l0 j false hdI Set.univ).toReal ∧
      |Real.log (nuZero D hK hP K L₀ M₀ c l0 j false hdI Set.univ).toReal -
        Real.log (Zfun D (lam l0 (j + (false : Bool).toNat)) (2 ^ (j + (false : Bool).toNat) * L₀)
          (M₀ * c / Real.sqrt l0))| ≤ (tau c l0 j) ^ K)
    (hvII : 0 < (nuZero D hK hP K L₀ M₀ c l0 j true hdII Set.univ).toReal ∧
      nuZero D hK hP K L₀ M₀ c l0 j true hdII Set.univ =
        ENNReal.ofReal (nuZero D hK hP K L₀ M₀ c l0 j true hdII Set.univ).toReal ∧
      |Real.log (nuZero D hK hP K L₀ M₀ c l0 j true hdII Set.univ).toReal -
        Real.log (Zfun D (lam l0 (j + (true : Bool).toNat)) (2 ^ (j + (true : Bool).toNat) * L₀)
          (M₀ * c / Real.sqrt l0))| ≤ (tau c l0 j) ^ K) :
    ∃ x y : Datum Lg, ∃ cI cII : ℝ,
      InLevel Lg ch.E (tau c l0 j) (Params.kk (tau c l0 j)) x ∧
      x = (iterD Lg ch (tau c l0 j) (ch.dat1 false l0 j) (ch.c1 false l0 j) (Params.kk (tau c l0 j) - 1)).1 ∧
      y = (iterD Lg ch (tau c l0 j) (ch.dat1 true l0 j) (ch.c1 true l0 j) (Params.kk (tau c l0 j) - 1)).1 ∧
      cI = (iterD Lg ch (tau c l0 j) (ch.dat1 false l0 j) (ch.c1 false l0 j) (Params.kk (tau c l0 j) - 1)).2 ∧
      cII = (iterD Lg ch (tau c l0 j) (ch.dat1 true l0 j) (ch.c1 true l0 j) (Params.kk (tau c l0 j) - 1)).2 ∧
      |(Real.log (Zfun D (lam l0 j) (2 ^ j * L₀) (M₀ * c / Real.sqrt l0)) -
          Real.log (Zfun D (lam l0 (j + 1)) (2 ^ (j + 1) * L₀) (M₀ * c / Real.sqrt l0))) +
        (cI - cII + (x.d.ω (fun _ => 1) - y.d.ω (fun _ => 1))) *
          (cells (tl.m (Params.kk (tau c l0 j) - 1)) : ℝ)| ≤
      2 * ((3 + ((Params.kk (tau c l0 j) - 1 : ℕ) : ℝ)) * (tau c l0 j) ^ K) +
        ((9 / 2) * (2 * (x.R : ℝ) + 1) ^ 3 * (ch.E.p (Params.kk (tau c l0 j)) (tau c l0 j)) ^ 2 + 1) *
          (|Pc| ^ (Params.kk (tau c l0 j) - 1) * ζ1) * (cells (tl.m (Params.kk (tau c l0 j) - 1)) : ℝ) +
        2 * (tau c l0 j) ^ K + 2 * (tau c l0 j) ^ K := by
  set a := tau c l0 j with hadef
  have hk1 : 1 ≤ Params.kk a := (Params.kk_spec ha0 ha1).1.1
  have hsm : Params.kk a - 1 + 1 ≤ Params.kk a := by omega
  have hk : Params.kk a - 1 + 1 = Params.kk a := by omega
  have hHX : ∀ i, 1 ≤ i → i < Params.kk a →
      HypH Lg a (Params.NN a) (iterD Lg ch a (ch.dat1 false l0 j) (ch.c1 false l0 j) (i - 1)).1 :=
    fun i hi1 hi2 => (hchI (i - 1) (by omega)).2 (by omega)
  have hHY : ∀ i, 1 ≤ i → i < Params.kk a →
      HypH Lg a (Params.NN a) (iterD Lg ch a (ch.dat1 true l0 j) (ch.c1 true l0 j) (i - 1)).1 :=
    fun i hi1 hi2 => (hchII (i - 1) (by omega)).2 (by omega)
  have hx1 : InLevel Lg ch.E a 1 (ch.dat1 false l0 j) := by
    simpa [iterD] using (hchI 0 (by omega)).1
  have hy1 : InLevel Lg ch.E a 1 (ch.dat1 true l0 j) := by
    simpa [iterD] using (hchII 0 (by omega)).1
  obtain ⟨hInI, hApI⟩ := chain_approx Lg D hK hP K L₀ M₀ c l0 j ch false hdI P hs ha0 hSa hT hcells hsides
    (ch.dat1 false l0 j) (ch.c1 false l0 j) hx1 h1I hHX (Params.kk a - 1) hsm
  obtain ⟨hInII, hApII⟩ := chain_approx Lg D hK hP K L₀ M₀ c l0 j ch true hdII P hs ha0 hSa hT hcells hsides
    (ch.dat1 true l0 j) (ch.c1 true l0 j) hy1 h1II hHY (Params.kk a - 1) hsm
  rw [hk] at hInI hInII hApI hApII
  have hζ := zeta_chain Lg ch a Pc hScA (ch.dat1 false l0 j) (ch.dat1 true l0 j) (ch.c1 false l0 j)
    (ch.c1 true l0 j) ζ1 hζ1 hn1 (fun i hi => (hchI i hi).1) (fun i hi => (hchII i hi).1)
    (fun i hi => (hchI i (by omega)).2 hi) (fun i hi => (hchII i (by omega)).2 hi) (Params.kk a - 1) hsm
  set x := (iterD Lg ch a (ch.dat1 false l0 j) (ch.c1 false l0 j) (Params.kk a - 1)).1 with hxdef
  set y := (iterD Lg ch a (ch.dat1 true l0 j) (ch.c1 true l0 j) (Params.kk a - 1)).1 with hydef
  set cI := (iterD Lg ch a (ch.dat1 false l0 j) (ch.c1 false l0 j) (Params.kk a - 1)).2 with hcI
  set cII := (iterD Lg ch a (ch.dat1 true l0 j) (ch.c1 true l0 j) (Params.kk a - 1)).2 with hcII
  have hxg : x.g = Params.gg a (Params.kk a) := hInI.2.2.2
  have hyg : y.g = Params.gg a (Params.kk a) := hInII.2.2.2
  have hxp : x.p = ch.E.p (Params.kk a) a := hInI.2.2.1
  have hxR : x.R = ch.E.R (Params.kk a) a := hInI.2.1
  have hgpos : 0 < Params.gg a (Params.kk a) := Real.sqrt_pos.2 (Params.mesh_pos ha0 _)
  have hζk : 0 ≤ |Pc| ^ (Params.kk a - 1) * ζ1 := by positivity
  set S := Lat3.Dgood Lg (tl.m (Params.kk a - 1)) (ch.E.p (Params.kk a) a) (Params.gg a (Params.kk a)) with hS
  have hf : ∀ U ∈ S, |(cI * cells (tl.m (Params.kk a - 1)) + x.act Lg (tl.m (Params.kk a - 1)) U) -
      (cII * cells (tl.m (Params.kk a - 1)) + y.act Lg (tl.m (Params.kk a - 1)) U) -
      (cI - cII + (x.d.ω (fun _ => 1) - y.d.ω (fun _ => 1))) * (cells (tl.m (Params.kk a - 1)) : ℝ)| ≤
      ((9 / 2) * (2 * (x.R : ℝ) + 1) ^ 3 * (ch.E.p (Params.kk a) a) ^ 2 + 1) *
        (|Pc| ^ (Params.kk a - 1) * ζ1) * (cells (tl.m (Params.kk a - 1)) : ℝ) := by
    intro U hU
    have := act_diff Lg (n := tl.m (Params.kk a - 1)) x y (|Pc| ^ (Params.kk a - 1) * ζ1) (ch.E.p (Params.kk a) a)
      hζk hζ (by rw [hyg, hxg]) (by rw [hxg]; exact hgpos.ne')
      (by rw [hxg]; exact mul_nonneg (by linarith) hgpos.le) U (by rw [hxg]; exact hU)
    have e1 : (cI * cells (tl.m (Params.kk a - 1)) + x.act Lg (tl.m (Params.kk a - 1)) U) -
      (cII * cells (tl.m (Params.kk a - 1)) + y.act Lg (tl.m (Params.kk a - 1)) U) -
      (cI - cII + (x.d.ω (fun _ => 1) - y.d.ω (fun _ => 1))) * (cells (tl.m (Params.kk a - 1)) : ℝ) =
      x.act Lg (tl.m (Params.kk a - 1)) U - y.act Lg (tl.m (Params.kk a - 1)) U -
        (x.d.ω (fun _ => 1) - y.d.ω (fun _ => 1)) * cells (tl.m (Params.kk a - 1)) := by ring
    rw [e1]
    exact this
  have hδ0 : 0 ≤ a ^ K := by positivity
  have eI : (false : Bool).toNat = 0 := rfl
  have eII : (true : Bool).toNat = 1 := rfl
  simp only [eI, eII, add_zero] at hvI hvII
  obtain ⟨hv1, hv1e, hz1⟩ := hvI
  obtain ⟨hv2, hv2e, hz2⟩ := hvII
  have hmul : ∀ v : ℝ, ENNReal.ofReal (1 - a ^ K) * ENNReal.ofReal v = ENNReal.ofReal ((1 - a ^ K) * v) :=
    fun v => (ENNReal.ofReal_mul (by linarith)).symm
  have a1 : ENNReal.ofReal ((1 - a ^ K) * (nuZero D hK hP K L₀ M₀ c l0 j false hdI Set.univ).toReal) ≤
      chain2 Lg D hK hP K L₀ M₀ c l0 j ch false hdI (Params.kk a - 1) S := by
    rw [← hmul, ← hv1e]; exact hTgI.1
  have a2 : ENNReal.ofReal ((1 - a ^ K) * (nuZero D hK hP K L₀ M₀ c l0 j true hdII Set.univ).toReal) ≤
      chain2 Lg D hK hP K L₀ M₀ c l0 j ch true hdII (Params.kk a - 1) S := by
    rw [← hmul, ← hv2e]; exact hTgII.1
  have a1' : chain2 Lg D hK hP K L₀ M₀ c l0 j ch false hdI (Params.kk a - 1) S ≤
      ENNReal.ofReal (nuZero D hK hP K L₀ M₀ c l0 j false hdI Set.univ).toReal := by
    rw [← hv1e]; exact hTgI.2
  have a2' : chain2 Lg D hK hP K L₀ M₀ c l0 j ch true hdII (Params.kk a - 1) S ≤
      ENNReal.ofReal (nuZero D hK hP K L₀ M₀ c l0 j true hdII Set.univ).toReal := by
    rw [← hv2e]; exact hTgII.2
  have key := log_assembly (Lat3.eta (tl.m (Params.kk a - 1)) G) _ _ S
    (measurableSet_Dgood Lg _ _ _) _ _ _ _ _ _ _ _ _ _ _ _ hv1 hv2 hδ0 haK hApI hApII hf a1 a1' a2 a2' hz1 hz2
  refine ⟨x, y, cI, cII, hInI, rfl, rfl, rfl, rfl, ?_⟩
  refine key.trans (le_of_eq ?_)
  ring

end M
end Stmt2
end UVLean
