/- Job B (reply 13), module 7c: the chain of measures `ν₀ → ν_{1/2} → ν₁ → ν₂ → …` as explicit definitions
   (Theory II: `dec 2N₁`; Theory I: `dec N₁`, then the noise step; both: `dec N` from level 1 on). -/
import LongTable.Chain2

open MeasureTheory Set

namespace UVLean
namespace Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- One block step: restrict to the good fields `𝒟(q)` of the fine torus `n'` (coupling `g`), then push
forward by the decimation `dec N` onto the coarse torus `n` (`n' = N·n`). -/
noncomputable def levelStep {n n' : Lat3.Tor} (N : ℕ) (h : ∀ i, n' i = N * n i) (q g : ℝ)
    (ν : Measure (Lat3.Conf n' G)) : Measure (Lat3.Conf n G) :=
  Measure.map (Lat3.dec N h) (ν.restrict (Lat3.Dgood Lg n' q g))

/-- The noise law: independent heat-kernel variables `η_b` with density `p_{s_μ g²}` (`μ` the direction of `b`). -/
noncomputable def noiseLaw (D : Gauge G) (n : Lat3.Tor) [∀ i, NeZero (n i)] (s : Fin 3 → ℝ) (g : ℝ) : Measure (Lat3.Conf n G) :=
  Measure.pi fun b : Lat3.Link n => (haarP G).withDensity fun z => ENNReal.ofReal (D.p (s b.2 * g ^ 2) z)

/-- The good noise: `|Log η_b| ≤ q g` for every link `b`. -/
def noiseOK (n : Lat3.Tor) [∀ i, NeZero (n i)] (q g : ℝ) : Set (Lat3.Conf n G) :=
  {ζ | ∀ b, ‖Lg.Log (ζ b)‖ ≤ q * g}

/-- The noise step (Theory I): `(W, ζ) ↦ (W_b ζ_b)_b` applied to `(ν|𝒟(q)) × (noise law | good noise)`. -/
noncomputable def noiseStep (D : Gauge G) (n : Lat3.Tor) [∀ i, NeZero (n i)] (s : Fin 3 → ℝ) (q g : ℝ)
    (ν : Measure (Lat3.Conf n G)) : Measure (Lat3.Conf n G) :=
  Measure.map (fun x : Lat3.Conf n G × Lat3.Conf n G => fun b => x.1 b * x.2 b)
    ((ν.restrict (Lat3.Dgood Lg n q g)).prod ((noiseLaw D n s g).restrict (noiseOK Lg n q g)))

/-- The tail of the chain, shared by the two theories: tori `m i` of level `i+1` (`i ≥ 0`) and block sizes
`N i : m i → m (i+1)` (`m i = N i · m (i+1)`). -/
structure Tail where
  m : ℕ → Lat3.Tor
  N : ℕ → ℕ
  h : ∀ i k, m i k = N i * m (i + 1) k
  ne : ∀ i k, NeZero (m i k)

instance (tl : Tail) (i : ℕ) (k : Fin 3) : NeZero (tl.m i k) := tl.ne i k

/-- The head of one theory: the finest torus `(L, L, N_t)` and the first block size `N₀ : (L,L,N_t) → m 0`. -/
structure Head (tl : Tail) where
  L : ℕ
  Nt : ℕ
  N0 : ℕ
  [hL : NeZero L]
  [hNt : NeZero Nt]
  h0 : ∀ k, n3 L Nt k = N0 * tl.m 0 k

attribute [instance] Head.hL Head.hNt

/-- `ν_{i+1}` on the torus `m i` (level `i+1`), from `ν₁` on `m 0`: restrict to `𝒟(q (i+1), g (i+1))`, decimate by
`N i`. -/
noncomputable def chainFrom (tl : Tail) (q g : ℕ → ℝ) (ν₁ : Measure (Lat3.Conf (tl.m 0) G)) :
    (i : ℕ) → Measure (Lat3.Conf (tl.m i) G)
  | 0 => ν₁
  | i + 1 => levelStep Lg (tl.N i) (tl.h i) (q (i + 1)) (g (i + 1)) (chainFrom tl q g ν₁ i)

/-- The first step. Theory II (`θ = true`): `ν₁ = dec(2N₁)(ν₀ | 𝒟₀(q₀))`. Theory I (`θ = false`):
`ν_{1/2} = dec(N₁)(ν₀|𝒟₀(q₀))`, then the noise step with variances `s`, restricted to `𝒟(qh)`/noise `≤ qh g₁`. -/
noncomputable def firstStep (D : Gauge G) (θ : Bool) {tl : Tail} (hd : Head tl) (s : Fin 3 → ℝ)
    (q0 g0 qh g1 : ℝ) (ν₀ : Measure (Lat3.Conf (n3 hd.L hd.Nt) G)) : Measure (Lat3.Conf (tl.m 0) G) :=
  if θ then levelStep Lg hd.N0 hd.h0 q0 g0 ν₀
  else noiseStep Lg D (tl.m 0) s qh g1 (levelStep Lg hd.N0 hd.h0 q0 g0 ν₀)

/-- The whole chain of one theory: `ν_{i+1}` lives on `m i`. -/
noncomputable def theoryChain (D : Gauge G) (θ : Bool) {tl : Tail} (hd : Head tl) (s : Fin 3 → ℝ)
    (q0 g0 qh g1 : ℝ) (q g : ℕ → ℝ) (ν₀ : Measure (Lat3.Conf (n3 hd.L hd.Nt) G)) (i : ℕ) :
    Measure (Lat3.Conf (tl.m i) G) :=
  chainFrom Lg tl q g (firstStep Lg D θ hd s q0 g0 qh g1 ν₀) i

theorem levelStep_univ {n n' : Lat3.Tor} (N : ℕ) (h : ∀ i, n' i = N * n i) (q g : ℝ)
    [∀ i, NeZero (n' i)] [∀ i, NeZero (n i)]
    (ν : Measure (Lat3.Conf n' G)) (hm : MeasurableSet (Lat3.Dgood Lg n' q g)) :
    levelStep Lg N h q g ν Set.univ = ν (Lat3.Dgood Lg n' q g) := by
  unfold levelStep
  rw [Measure.map_apply (Lat3.dec_continuous N h).measurable MeasurableSet.univ]
  simp [Measure.restrict_apply hm]

end
end Chain
end UVLean
