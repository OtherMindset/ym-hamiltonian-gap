/- Definitions shared by the module-8 statements (`Module8Stmts2`): `Approx`, `Below`, `Close`, `IsPolylog`, `Datum`,
   `near`, `quadF`, `g0`, `HypH`, `TorusOK`, `nuZero`, `HeadFor`, and small sanity lemmas. All proved; no `sorry`.
   (The old `Choice`, `Sa`, `Sc`, `Na`, `E4`, `Tgood`, … and `module8_implies_partH'` were removed in reply 15, job F;
   the statements are in `Module8Stmts2`.) -/
import LongTable.Chain4
import LongTable.Params
import LongTable.Theories
import LongTable.ActionClass
import LongTable.Statement

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Comparison of measures (definitions file, section 5) -/

section Defs
variable {X : Type} [MeasurableSpace X]

/-- `ν ≈ e^{-f} η` on `S` up to the factor `e^{±ε}`. -/
def Approx (η ν : Measure X) (S : Set X) (f : X → ℝ) (ε : ℝ) : Prop :=
  ∀ A : Set X, MeasurableSet A → A ⊆ S →
    ENNReal.ofReal (Real.exp (-ε)) * ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f x)) ∂η ≤ ν A ∧
    ν A ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f x)) ∂η

/-- `ν ≤ e^{-f} η` on `S`. -/
def Below (η ν : Measure X) (S : Set X) (f : X → ℝ) : Prop :=
  ∀ A : Set X, MeasurableSet A → A ⊆ S → ν A ≤ ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f x)) ∂η

/-- `ν ≈ e^{γ} ν'` on `S` up to `e^{±ε}`. -/
def Close (ν ν' : Measure X) (S : Set X) (γ ε : ℝ) : Prop :=
  ∀ A : Set X, MeasurableSet A → A ⊆ S →
    ENNReal.ofReal (Real.exp (γ - ε)) * ν' A ≤ ν A ∧ ν A ≤ ENNReal.ofReal (Real.exp (γ + ε)) * ν' A

end Defs

/-- `f` is bounded by a power of `log (1/a)` as `a → 0⁺`. -/
def IsPolylog (f : ℝ → ℝ) : Prop :=
  ∃ d : ℕ, ∀ᶠ a in 𝓝[>] (0 : ℝ), |f a| ≤ (Real.log (1 / a)) ^ d

section Main
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-! ## Data of the class `A(κ, R, η, p, g)` -/

/-- A datum `(m, ω)` of the class, with its parameters. -/
structure Datum where
  κ : ℝ
  R : ℕ
  η : ℝ
  p : ℝ
  g : ℝ
  d : Lat3.ClassData Lg κ R η p g

/-- Number of cells of a torus. -/
def cells (n : Lat3.Tor) : ℕ := n 0 * n 1 * n 2

/-- The action `Φ` of the datum on a torus. -/
noncomputable def Datum.act (x : Datum Lg) (n : Lat3.Tor) [∀ i, NeZero (n i)] (U : Lat3.Conf n G) : ℝ :=
  Lat3.Phi Lg x.g x.d.m x.d.ω U

/-- Closeness of two data with the same range `R`: `m` in sup norm, and `ω - ω(1)` in sup norm. -/
def Datum.near (x y : Datum Lg) (ζ : ℝ) : Prop :=
  ∃ h : x.R = y.R, (∀ I J d, |x.d.m I J d - y.d.m I J d| ≤ ζ) ∧
    ∀ c : Lat3.CubeLink y.R → G,
      |(x.d.ω (h ▸ c) - x.d.ω fun _ => 1) - (y.d.ω c - y.d.ω fun _ => 1)| ≤ ζ

/-- `(1 / 4κg²) Σ_P |F_P|²`, the quadratic term of the upper bound (b). -/
noncomputable def quadF (n : Lat3.Tor) [∀ i, NeZero (n i)] (κ g : ℝ) (V : Lat3.Conf n G) : ℝ :=
  (1 / (4 * κ * g ^ 2)) * ∑ z : Lat3.Site n, ∑ I : Fin 3, ‖Lat3.Fch Lg V z I‖ ^ 2

/-- `g₀ = (time step)^{1/2}`: `√a` in theory I, `√(a/2)` in theory II (the paper; see the report). -/
noncomputable def g0 (θ : Bool) (a : ℝ) : ℝ := Real.sqrt (a / (if θ then 2 else 1))

/-- The exponent `θ'` of hypothesis (H): `1/5` in the first and noise steps, `ε/5` later. -/
noncomputable def thetaOf (a : ℝ) (N' : ℕ) : ℝ := if N' = Params.NN a then (eps : ℝ) / 5 else 1 / 5

/-- The allowed block sizes. -/
def IsBlock (a : ℝ) (N' : ℕ) : Prop := N' = Params.N1 a ∨ N' = 2 * Params.N1 a ∨ N' = Params.NN a

/-- The envelope of a polylog family of data. -/
def InEnv (κ : ℝ) (R η p : ℝ → ℝ) (a : ℝ) (x : Datum Lg) : Prop :=
  x.κ ≤ κ ∧ (x.R : ℝ) ≤ R a ∧ x.η ≤ η a ∧ x.p = p a

/-- Hypothesis (H): `N'^{2000}(g + η) ≤ a^{θ'}`. -/
def HypH (a : ℝ) (N' : ℕ) (x : Datum Lg) : Prop :=
  (N' : ℝ) ^ 2000 * (x.g + x.η) ≤ a ^ thetaOf a N'

/-- Torus hypotheses of the step statements: `n' = N'·n`, at most `a^{-4}` cells, sides `≥ a^{-26 n}`. -/
def TorusOK (a : ℝ) (N' : ℕ) (n' n : Lat3.Tor) : Prop :=
  (∀ i, n' i = N' * n i) ∧ ((cells n' : ℝ) ≤ a ^ (-4 : ℤ)) ∧ ∀ i, a ^ (-(26 * (nn : ℝ))) ≤ (n i : ℝ)

/-! ## The chains and the statements `E4`, `G4`, `Tgood` -/

/-- The starting measure `ν₀` of theory `θ` (the one of `Chain2`, with `S = S(τ_j)` sub-steps). -/
noncomputable def nuZero (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K L₀ M₀ : ℕ) (c l0 : ℝ)
    (j : ℕ) (θ : Bool) {tl : Chain.Tail} (hd : Chain.Head tl) : Measure (Lat3.Conf (Chain.n3 hd.L hd.Nt) G) :=
  if h : 0 < (M₀ * c / Real.sqrt l0) / (((hd.Nt * Sfun (2 * K + 14) (tau c l0 j) : ℕ)) : ℝ) then
    Chain.nu0 (L := hd.L) D hK hP (lam l0 (j + θ.toNat)) h (Sfun (2 * K + 14) (tau c l0 j) - 1) hd.Nt
  else 0

/-- The head of theory `θ` for `(L₀, M₀, j)`: finest torus `(2^p L₀, 2^p L₀, 2^p M₀)`, `p = j + θ`,
first block `N₁` (I) or `2N₁` (II). -/
structure HeadFor (c l0 : ℝ) (L₀ M₀ j : ℕ) (θ : Bool) {tl : Chain.Tail} (hd : Chain.Head tl) : Prop where
  L_eq : hd.L = 2 ^ (j + θ.toNat) * L₀
  Nt_eq : hd.Nt = 2 ^ (j + θ.toNat) * M₀
  N0_eq : hd.N0 = (if θ then 2 else 1) * Params.N1 (tau c l0 j)

/-! ## Sanity checks (these ARE proved) -/

/-- (i) the Gaussian datum `m = 1, ω = 0` lies in the class (any `κ ≥ 1`, `R`, `η ≥ 0`). -/
noncomputable def gaussDatum (R : ℕ) (η p g : ℝ) (hη : 0 ≤ η) : Datum Lg :=
  { κ := 1, R := R, η := η, p := p, g := g,
    d := Lat3.idData Lg (c := 1) R hη one_pos (by norm_num) le_rfl }

theorem gaussDatum_m (R : ℕ) (η p g : ℝ) (hη : 0 ≤ η) :
    (gaussDatum Lg R η p g hη).d.m = Lat3.idKernel 1 := rfl

theorem gaussDatum_omega (R : ℕ) (η p g : ℝ) (hη : 0 ≤ η) (c) :
    (gaussDatum Lg R η p g hη).d.ω c = 0 := rfl

/-- (ii) `1 ∈ 𝒟_k(p_k)`: the good set at level `k` is not empty (it holds for every torus). -/
theorem one_mem_good (n : Lat3.Tor) {q g : ℝ} (h : 0 ≤ q * g) :
    (1 : Lat3.Conf n G) ∈ Lat3.Dgood Lg n q g := Lat3.one_mem_Dgood Lg n h

/-- `Approx` is not empty: the measure `e^{-f} η` satisfies it with `ε = 0` on every set. -/
theorem approx_self {X : Type} [MeasurableSpace X] (η : Measure X) (S : Set X) (f : X → ℝ) :
    Approx η (η.withDensity fun x => ENNReal.ofReal (Real.exp (-f x))) S f 0 := by
  intro A hA _
  have : (η.withDensity fun x => ENNReal.ofReal (Real.exp (-f x))) A =
      ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f x)) ∂η := withDensity_apply _ hA
  simp [this]

theorem close_refl {X : Type} [MeasurableSpace X] (ν : Measure X) (S : Set X) : Close ν ν S 0 0 := by
  intro A _ _
  simp

end Main
end Stmt
end UVLean
