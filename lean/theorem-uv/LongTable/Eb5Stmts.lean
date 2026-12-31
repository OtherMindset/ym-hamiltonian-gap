/- Job Eb5: STATEMENTS ONLY.  Nothing in this file is proved; every statement is a `Prop`. -/
import LongTable.Eb4c
import LongTable.Eb2c
import LongTable.Module8Stmts

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 UVLean.Chain MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
open UVLean.Stmt (IsPolylog)
set_option linter.unusedSectionVars false

/-- the truncation level: `n = mOf a + 1` -/
noncomputable def mOf (a : ℝ) : ℕ := ⌈Real.logb 2 (2 / a)⌉₊

/-- `S − 1`, where `S = Sfun (2K+14) a` -/
noncomputable def jOf (K : ℕ) (a : ℝ) : ℕ := Sfun (2 * K + 14) a - 1

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G)

/-- the data of one time step, on the torus `L × L` -/
structure Step (G : Type) (L : ℕ) where
  U : Link L → G
  U' : Link L → G
  c : ℝ
  τ : ℝ
  j : ℕ
  m : ℕ

namespace Step
variable {L : ℕ} [NeZero L] (s : Step G L)

/-- number of sub-steps `S` -/
def S : ℕ := s.j + 1
/-- `δ = τ/S` -/
noncomputable def δ : ℝ := s.τ / (s.j + 1 : ℕ)
/-- `κ = c²β`, `β = 1/ρ²` -/
noncomputable def κ : ℝ := s.c ^ 2 / Lg.ρ ^ 2
noncomputable def θ : EE L L Lg.𝔤 := thU Lg s.U s.U'
noncomputable def F : FF L L Lg.𝔤 := FU Lg s.U

noncomputable def A (u : Fin s.j → (Link L → G)) (e : Link L) : ℝ :=
  Afac D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.δ s.τ u e

noncomputable def B (u : Fin s.j → (Link L → G)) (p : Sites L) : ℝ :=
  Bfac D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.c s.τ u p

/-- `𝒱_p = (κ/τ) avg′ |(L_U y)_p|²` -/
noncomputable def V (u : Fin s.j → (Link L → G)) (p : Sites L) : ℝ :=
  s.κ Lg / s.τ * (1 / (s.S : ℝ) * Sp s.S fun i => ‖curlU Lg s.U (yF Lg u i) p‖ ^ 2)

/-- `f_p = ℬ_p ∏_{e∈p} 𝒜_e^{1/2} − 1` -/
noncomputable def fp (u : Fin s.j → (Link L → G)) (p : Sites L) : ℝ :=
  s.B D Lg u p * ∏ e ∈ linksOf (a := L) (b := L) p, Real.sqrt (s.A D Lg u e) - 1

/-- `f^U_p = e^{−𝒱_p} − 1` -/
noncomputable def fU (u : Fin s.j → (Link L → G)) (p : Sites L) : ℝ :=
  Real.exp (-s.V Lg u p) - 1

/-- `g` has expectation at most `b` under the bridges (integrability included) -/
def Mom (g : (Fin s.j → (Link L → G)) → ℝ) (b : ℝ) : Prop :=
  Integrable (fun u => g u * dens D s.δ s.τ u) (Measure.pi fun _ : Fin s.j => μL L G) ∧
  ∫ u, g u * dens D s.δ s.τ u ∂(Measure.pi fun _ : Fin s.j => μL L G) ≤ b

/-- (SF) within `R` plaquettes of the links of `p`, with bound `M = p₀√τ`.  The two conditions
`dist1 < 1/4` make sure that `Log` is the inverse of `expo` there. -/
def SF (R : ℕ) (M : ℝ) (p : Sites L) : Prop :=
  ∀ e ∈ linksOf (a := L) (b := L) p, ∀ l ∈ Ball (a := L) (b := L) e R,
    Lg.dist1 ((s.U l)⁻¹ * s.U' l) < 1 / 4 ∧ ‖s.θ Lg l‖ ≤ M ∧
    ∀ q ∈ plaqOf (a := L) (b := L) l, Lg.dist1 (holS s.U q) < 1 / 4 ∧ ‖s.F Lg q‖ ≤ M

/-- `α_i = Log g_i`, `g_i = u_{i+1} u_i⁻¹` -/
noncomputable def α (u : Fin s.j → (Link L → G)) (i : ℕ) (e : Link L) : Lg.𝔤 :=
  Lg.Log (uext u (i + 1) e * (uext u i e)⁻¹)

noncomputable def ξ (i : ℕ) (e : Link L) : Lg.𝔤 :=
  xiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i e

/-- `𝖣ᵒ(α,y) = ½(𝖣(α,y) − 𝖣(−α,y))` -/
noncomputable def Dodd (a y : Lg.𝔤) : Lg.𝔤 := (1 / 2 : ℝ) • (Dg Lg a y - Dg Lg (-a) y)

open Classical in
/-- `M`: the martingale sum over the first half -/
noncomputable def Mf (Λ : ℝ) (u : Fin s.j → (Link L → G)) (e : Link L) : ℝ :=
  1 / s.τ * ∑ i ∈ range (s.S / 2),
    if ‖s.α Lg u i e‖ ≤ Λ * Real.sqrt s.δ ∧ ‖yF Lg u i e‖ ≤ Λ * Real.sqrt s.τ then
      ⟪Dodd Lg (s.α Lg u i e) (yF Lg u i e), s.ξ Lg i e⟫ else 0

open Classical in
/-- `M̃`: the same for the second half, read backwards -/
noncomputable def Mb (Λ : ℝ) (u : Fin s.j → (Link L → G)) (e : Link L) : ℝ :=
  1 / s.τ * ∑ i ∈ Ico (s.S / 2) s.S,
    if ‖s.α Lg u i e‖ ≤ Λ * Real.sqrt s.δ ∧ ‖yF Lg u (i + 1) e‖ ≤ Λ * Real.sqrt s.τ then
      ⟪Dodd Lg (-s.α Lg u i e) (yF Lg u (i + 1) e), s.ξ Lg i e⟫ else 0

/-- the good event of one link; `M = p₀√τ` -/
def Good (Λ M : ℝ) (e : Link L) (u : Fin s.j → (Link L → G)) : Prop :=
  (∀ i < s.S, Lg.dist1 (uext u (i + 1) e * (uext u i e)⁻¹) < 1 / 4 ∧
      ‖s.α Lg u i e‖ ≤ Λ * Real.sqrt s.δ) ∧
  (∀ i ≤ s.S, Lg.dist1 (uext u i e) < 1 / 4 ∧ ‖yF Lg u i e‖ ≤ Λ * Real.sqrt s.τ) ∧
  |s.Mf Lg Λ u e| ≤ Λ ^ 3 * M ∧ |s.Mb Lg Λ u e| ≤ Λ ^ 3 * M

/-- `s` is the step of theory I (`τ = a`) or II (`τ = a/2`) at scale `a`, with exponent `K` -/
def At (K : ℕ) (a : ℝ) : Prop := (s.τ = a ∨ s.τ = a / 2) ∧ s.j = jOf K a ∧ s.m = mOf a

end Step

open Step

/-- `p₀` as in `E4_main` -/
def P0 (p0 : ℝ → ℝ) : Prop := IsPolylog p0 ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), 1 ≤ p0 a

/-! ## the statements -/

/-- **5.0a** `∏𝒜 ∏ℬ = ∏_p (1 + f_p)` -/
def S50a : Prop :=
  ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (s : Step G L), 0 < s.τ → ∀ u : Fin s.j → (Link L → G),
    (∏ e, s.A D Lg u e) * (∏ p, s.B D Lg u p) = ∏ p, (1 + s.fp D Lg u p)

/-- **5.0b** `f_p` and `f^U_p` depend only on the four bridges of `p` -/
def S50b : Prop :=
  ∀ (L : ℕ) [NeZero L] (s : Step G L) (u v : Fin s.j → (Link L → G)) (p : Sites L),
    (∀ i, ∀ e ∈ linksOf (a := L) (b := L) p, u i e = v i e) →
      s.fp D Lg u p = s.fp D Lg v p ∧ s.fU Lg u p = s.fU Lg v p

/-- **5.0c** the bridges of different links are independent; each is the bridge of job Eb2 -/
def S50c : Prop :=
  ∀ (L : ℕ) [NeZero L] (j : ℕ) (δ τ : ℝ), 0 < δ → τ = (j + 1 : ℕ) * δ →
    ∀ h : Link L → (Fin j → G) → ℝ≥0∞, (∀ e, Measurable (h e)) →
      ∫⁻ u, (∏ e, h e (fun i => u i e)) * ENNReal.ofReal (dens D δ τ u)
          ∂(Measure.pi fun _ : Fin j => μL L G)
        = ∏ e, brE D δ j (fun g => h e (Tu g))

/-- **5a** `‖f^U_p‖_{L²} ≤ C₁c²`, with no condition on `U` -/
def S5a : Prop :=
  ∃ C1 : ℝ, 0 < C1 ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L,
    0 < s.c → s.κ Lg ≤ 1 / 16 → 0 < s.τ → s.τ ≤ 1 / 4 → 1 ≤ s.j → ∀ p,
      s.Mom D (fun u => s.fU Lg u p ^ 2) ((C1 * s.c ^ 2) ^ 2)

/-- **5b** the good event fails with probability at most `C·S·e^{−Λ/C}` -/
def S5b : Prop :=
  ∃ C c1 Λ0 : ℝ, 0 < C ∧ 0 < c1 ∧ 1 ≤ Λ0 ∧ ∀ (K : ℕ) (p0 : ℝ → ℝ), P0 p0 →
    ∀ c, 0 < c → c ≤ c1 → ∃ a0 > 0, ∀ a, 0 < a → a < a0 →
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K a →
    ∀ p, s.SF Lg (s.m + 2) (p0 a * Real.sqrt s.τ) p → ∀ e ∈ linksOf (a := L) (b := L) p,
    ∀ Λ, Λ0 ≤ Λ → Λ * Real.sqrt s.τ ≤ 1 / 100 →
      s.Mom D (Set.indicator {u | ¬ s.Good Lg Λ (p0 a * Real.sqrt s.τ) e u} 1)
        (C * s.S * Real.exp (-Λ / C))

/-- **5c** on the good event `|log 𝒜_e| ≤ C Λ³ p₀² √τ` -/
def S5c : Prop :=
  ∃ C c1 : ℝ, 0 < C ∧ 0 < c1 ∧ ∀ (K : ℕ) (p0 : ℝ → ℝ), P0 p0 →
    ∀ c, 0 < c → c ≤ c1 → ∃ a0 > 0, ∀ a, 0 < a → a < a0 →
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K a →
    ∀ p, s.SF Lg (s.m + 2) (p0 a * Real.sqrt s.τ) p → ∀ e ∈ linksOf (a := L) (b := L) p,
    ∀ Λ, 1 ≤ Λ → Λ * Real.sqrt s.τ ≤ 1 / 100 → ∀ u,
      s.Good Lg Λ (p0 a * Real.sqrt s.τ) e u →
        0 < s.A D Lg u e ∧ |Real.log (s.A D Lg u e)| ≤ C * Λ ^ 3 * p0 a ^ 2 * Real.sqrt s.τ

/-- **5d** on the good events of the four links `|log ℬ_p + 𝒱_p| ≤ C Λ³ p₀³ √τ` -/
def S5d : Prop :=
  ∃ C c1 : ℝ, 0 < C ∧ 0 < c1 ∧ ∀ (K : ℕ) (p0 : ℝ → ℝ), P0 p0 →
    ∀ c, 0 < c → c ≤ c1 → ∃ a0 > 0, ∀ a, 0 < a → a < a0 →
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K a →
    ∀ p, s.SF Lg (s.m + 2) (p0 a * Real.sqrt s.τ) p →
    ∀ Λ, 1 ≤ Λ → Λ * Real.sqrt s.τ ≤ 1 / 100 → ∀ u,
      (∀ e ∈ linksOf (a := L) (b := L) p, s.Good Lg Λ (p0 a * Real.sqrt s.τ) e u) →
        0 < s.B D Lg u p ∧
        |Real.log (s.B D Lg u p) + s.V Lg u p| ≤ C * Λ ^ 3 * p0 a ^ 3 * Real.sqrt s.τ

/-- **5e** moments up to order 32 -/
def S5e : Prop :=
  ∃ C c1 : ℝ, 0 < C ∧ 0 < c1 ∧ ∀ (K : ℕ) (p0 : ℝ → ℝ), P0 p0 →
    ∀ c, 0 < c → c ≤ c1 → ∃ a0 > 0, ∀ a, 0 < a → a < a0 →
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K a →
    ∀ p, s.SF Lg (s.m + 2) (p0 a * Real.sqrt s.τ) p → ∀ q : ℝ, 1 ≤ q → q ≤ 32 →
      (∀ e ∈ linksOf (a := L) (b := L) p,
        s.Mom D (fun u => s.A D Lg u e ^ q) (Real.exp (C * p0 a ^ 2))) ∧
      s.Mom D (fun u => s.B D Lg u p ^ q) (Real.exp (C * p0 a ^ 2))

/-- **(6.1), the target of the job** -/
def S61 : Prop :=
  ∃ C1 c1 : ℝ, 0 < C1 ∧ 0 < c1 ∧ ∀ (K : ℕ) (p0 : ℝ → ℝ), P0 p0 → ∃ N : ℕ,
    ∀ c, 0 < c → c ≤ c1 → ∃ a0 > 0, ∀ a, 0 < a → a < a0 →
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K a →
    ∀ p, s.SF Lg (s.m + 2) (p0 a * Real.sqrt s.τ) p →
      s.Mom D (fun u => s.fU Lg u p ^ 2) ((C1 * c ^ 2) ^ 2) ∧
      s.Mom D (fun u => (s.fp D Lg u p - s.fU Lg u p) ^ 2)
        ((Real.log (1 / a) ^ N * Real.sqrt s.τ) ^ 2)

end

/-- everything Eb5 will claim -/
def Eb5_all : Prop :=
  (S50a U1 lieU1 ∧ S50b U1 lieU1 ∧ S50c U1 ∧ S5a U1 lieU1 ∧ S5b U1 lieU1 ∧ S5c U1 lieU1 ∧
    S5d U1 lieU1 ∧ S5e U1 lieU1 ∧ S61 U1 lieU1) ∧
  (S50a SU2 lieSU2 ∧ S50b SU2 lieSU2 ∧ S50c SU2 ∧ S5a SU2 lieSU2 ∧ S5b SU2 lieSU2 ∧
    S5c SU2 lieSU2 ∧ S5d SU2 lieSU2 ∧ S5e SU2 lieSU2 ∧ S61 SU2 lieSU2)

end UVLean.Eb
