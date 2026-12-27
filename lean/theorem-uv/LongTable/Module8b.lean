/- Reply 15, job G: Theorem 8b, the statements. `Lev1Meas` from the first steps.
   All statements are about the chosen data only (`Extra`), not about whole classes. -/
import LongTable.Thm8a

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section M8b
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- The extra choices of the first steps, all made before the torus. `θ = false` is theory I, `true` is II. -/
structure Extra where
  κ0 : ℝ
  R0 : ℝ → ℕ
  /-- level-0 datum and the constant per cell of `ν₀` (per theory) -/
  dat0 : Bool → ℝ → ℕ → Datum Lg
  cvol : Bool → ℝ → ℕ → ℝ
  /-- datum after the first block step (level `1/2` for I, level `1` for II) and its constant -/
  mid : Bool → ℝ → ℕ → Datum Lg
  cmid : Bool → ℝ → ℕ → ℝ
  /-- datum after the noise step (theory I) and its constant -/
  noi : ℝ → ℕ → Datum Lg
  cnoi : ℝ → ℕ → ℝ
  /-- the constant per cell between the output of the step and the level-1 datum `dat1` -/
  e : Bool → ℝ → ℕ → ℝ

/-- The first block size: `N₁` (I) or `2N₁` (II). -/
noncomputable def Nfirst (θ : Bool) (a : ℝ) : ℕ := (if θ then 2 else 1) * Params.N1 a

/-- Torus conditions of the noise step (the torus does not change): at most `a⁻⁴` cells, sides `≥ a^{-26ν}`. -/
def TorusOK1 (a : ℝ) (n : Lat3.Tor) : Prop :=
  ((cells n : ℝ) ≤ a ^ (-4 : ℤ)) ∧ ∀ i, a ^ (-(26 * (nn : ℝ))) ≤ (n i : ℝ)

/-- `E4`. Data (before the torus): `dat0 θ` has `κ₀`, `R₀(a)`, `p₀ = E.p 0 a`, `g = g₀θ(a)`, `η ≤ Q(a) g₀θ(a)`,
and the two theories have the same `m`. Measures (after `L₀, M₀`): `ν₀` is `Approx` the datum on `𝒟(p₀, g₀θ)` of the
finest torus. No tail enters. -/
def E4 (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K : ℕ) (c : ℝ) (ch : Choice2 Lg)
    (ex : Extra Lg) : Prop :=
  (∃ Q : ℝ → ℝ, IsPolylog Q ∧ IsPolylog (fun a => (ex.R0 a : ℝ)) ∧ ∃ a₁ : ℝ, 0 < a₁ ∧
    ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₁ → ∀ θ : Bool,
      (ex.dat0 θ l0 j).κ ≤ ex.κ0 ∧ ((ex.dat0 θ l0 j).R : ℝ) ≤ ex.R0 (tau c l0 j) ∧
      (ex.dat0 θ l0 j).p = ch.E.p 0 (tau c l0 j) ∧ (ex.dat0 θ l0 j).g = g0 θ (tau c l0 j) ∧
      (ex.dat0 θ l0 j).η ≤ Q (tau c l0 j) * g0 θ (tau c l0 j)) ∧
  (∀ l0 j, (ex.dat0 false l0 j).d.m = (ex.dat0 true l0 j).d.m) ∧
  ∀ L₀ M₀ : ℕ, 0 < L₀ → 0 < M₀ → Even L₀ → Even M₀ → ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ → ∀ θ : Bool, ∀ (tl : Chain.Tail) (hd : Chain.Head tl),
      HeadFor c l0 L₀ M₀ j θ hd →
      Approx (Lat3.eta (Chain.n3 hd.L hd.Nt) G) (nuZero D hK hP K L₀ M₀ c l0 j θ hd)
        (Lat3.Dgood Lg (Chain.n3 hd.L hd.Nt) (ch.E.p 0 (tau c l0 j)) (g0 θ (tau c l0 j)))
        (fun U => ex.cvol θ l0 j * cells (Chain.n3 hd.L hd.Nt) + (ex.dat0 θ l0 j).act Lg (Chain.n3 hd.L hd.Nt) U)
        ((tau c l0 j) ^ K)

/-- `S0`: the first block step, block size `N₁` (I) or `2N₁` (II), for the data `dat0 θ` only. The threshold of the
output is `p_{1/2}` (I) or `p₁` (II); its `g` is `g₁`. All tori with `TorusOK`, all finite `ν`. -/
def S0 (K : ℕ) (c : ℝ) (ch : Choice2 Lg) (ex : Extra Lg) : Prop :=
  ∃ Pk PR : ℝ → ℝ, IsPolylog Pk ∧ IsPolylog PR ∧ ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ → ∀ θ : Bool,
      (ex.mid θ l0 j).g = Params.gg (tau c l0 j) 1 ∧
      (ex.mid θ l0 j).p = (if θ then ch.E.p 1 (tau c l0 j) else ch.phalf (tau c l0 j)) ∧
      (ex.mid θ l0 j).η ≤ (Params.N1 (tau c l0 j) : ℝ) ^ 702 * Real.sqrt (tau c l0 j) ∧
      (ex.mid θ l0 j).κ ≤ Pk (tau c l0 j) ∧ ((ex.mid θ l0 j).R : ℝ) ≤ PR (tau c l0 j) ∧
      (HypH Lg (tau c l0 j) (Nfirst θ (tau c l0 j)) (ex.dat0 θ l0 j) →
        ∀ (n' n : Lat3.Tor) [∀ k, NeZero (n' k)] [∀ k, NeZero (n k)]
          (h : ∀ k, n' k = Nfirst θ (tau c l0 j) * n k),
          TorusOK (tau c l0 j) (Nfirst θ (tau c l0 j)) n' n →
          ∀ (ν : Measure (Lat3.Conf n' G)) [IsFiniteMeasure ν] (c_in ε_in : ℝ),
            Approx (Lat3.eta n' G) ν (Lat3.Dgood Lg n' (ch.E.p 0 (tau c l0 j)) (g0 θ (tau c l0 j)))
                (fun U => c_in * cells n' + (ex.dat0 θ l0 j).act Lg n' U) ε_in →
            Approx (Lat3.eta n G)
                (Chain.levelStep Lg (Nfirst θ (tau c l0 j)) h (ch.E.p 0 (tau c l0 j)) (g0 θ (tau c l0 j)) ν)
                (Lat3.Dgood Lg n (if θ then ch.E.p 1 (tau c l0 j) else ch.phalf (tau c l0 j))
                  (Params.gg (tau c l0 j) 1))
                (fun V => (((Nfirst θ (tau c l0 j) : ℕ) : ℝ) ^ 3 * c_in + ex.cmid θ l0 j) * cells n +
                  (ex.mid θ l0 j).act Lg n V) (ε_in + (tau c l0 j) ^ K))

/-- `Na`: the noise step (theory I), torus unchanged, same `g = g₁`, threshold `p_{1/2} → p₁`. -/
def Na (D : Gauge G) (K : ℕ) (c : ℝ) (ch : Choice2 Lg) (ex : Extra Lg) : Prop :=
  ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ →
      (ex.noi l0 j).g = Params.gg (tau c l0 j) 1 ∧ (ex.noi l0 j).p = ch.E.p 1 (tau c l0 j) ∧
      (HypH Lg (tau c l0 j) (Params.N1 (tau c l0 j)) (ex.mid false l0 j) →
        ∀ (n : Lat3.Tor) [∀ k, NeZero (n k)], TorusOK1 (tau c l0 j) n →
          ∀ (ν : Measure (Lat3.Conf n G)) [IsFiniteMeasure ν] (c_in ε_in : ℝ),
            Approx (Lat3.eta n G) ν (Lat3.Dgood Lg n (ch.phalf (tau c l0 j)) (Params.gg (tau c l0 j) 1))
                (fun U => c_in * cells n + (ex.mid false l0 j).act Lg n U) ε_in →
            Approx (Lat3.eta n G)
                (Chain.noiseStep Lg D n (ch.s l0 j) (ch.phalf (tau c l0 j)) (Params.gg (tau c l0 j) 1) ν)
                (Lat3.Dgood Lg n (ch.E.p 1 (tau c l0 j)) (Params.gg (tau c l0 j) 1))
                (fun U => (c_in + ex.cnoi l0 j) * cells n + (ex.noi l0 j).act Lg n U)
                (ε_in + (tau c l0 j) ^ K))

/-- `Rep`: the level-1 datum differs from the output of the step by `e` per cell, as an equality of actions
on the good set `𝒟(p₁, g₁)`. -/
def Rep (c : ℝ) (ch : Choice2 Lg) (ex : Extra Lg) : Prop :=
  ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ →
      ∀ (n : Lat3.Tor) [∀ k, NeZero (n k)], TorusOK1 (tau c l0 j) n →
        ∀ U ∈ Lat3.Dgood Lg n (ch.E.p 1 (tau c l0 j)) (Params.gg (tau c l0 j) 1),
          (ch.dat1 false l0 j).act Lg n U = (ex.noi l0 j).act Lg n U + ex.e false l0 j * cells n ∧
          (ch.dat1 true l0 j).act Lg n U = (ex.mid true l0 j).act Lg n U + ex.e true l0 j * cells n

/-- The constants per level-1 cell: the constants of the steps, minus `e` (from `Rep`: `act dat1 = act step + e·cells`). -/
def C1sum (c : ℝ) (ch : Choice2 Lg) (ex : Extra Lg) : Prop :=
  ∀ l0 j,
    ch.c1 false l0 j = ((Nfirst false (tau c l0 j) : ℕ) : ℝ) ^ 3 * ex.cvol false l0 j + ex.cmid false l0 j +
      ex.cnoi l0 j - ex.e false l0 j ∧
    ch.c1 true l0 j = ((Nfirst true (tau c l0 j) : ℕ) : ℝ) ^ 3 * ex.cvol true l0 j + ex.cmid true l0 j -
      ex.e true l0 j

end M8b
end Stmt2
end UVLean
