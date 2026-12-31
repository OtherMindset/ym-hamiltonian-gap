/- Session C, job C4: the statements (quantifier of `c` as corrected in review).
   `def … : Prop` declares a statement; it asserts nothing. -/
import LongTable.Rp11
import LongTable.Module8Stmts2

open MeasureTheory Set Filter Topology

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- **4a** (one step, all configurations). `dG` is the geodesic distance to `1` (`dist1`, `dist2`).
`τ` is the time step, `j + 1` the number of sub-steps, `λ = c²/τ²`. -/
def Step4a (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (dG : G → ℝ) : Prop :=
  ∃ c0 : ℝ, 0 < c0 ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ c : ℝ, 0 < c → c ≤ c0 → ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 4 → ∀ j : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (ht : 0 < τ / ((j : ℝ) + 1)) (U V : UVLean.Link L → G),
      (kStepSym (L := L) D hK hP (c ^ 2 / τ ^ 2) ht j).ev (U, V) ≤
        (C * D.p τ 1) ^ (2 * L ^ 2) *
          Real.exp (-(1 / (16 * τ)) * ∑ e : UVLean.Link L, dG ((U e)⁻¹ * V e) ^ 2
            - (c ^ 2 / (4 * τ)) * ∑ x : Sites L, (D.f (plaq U x) + D.f (plaq V x)))

/-- The class of `p₀`. -/
def P0OK (p0 : ℝ → ℝ) : Prop :=
  (∀ᶠ a in 𝓝[>] (0 : ℝ), Real.log (1 / a) ≤ p0 a) ∧ IsPolylog p0

/-- **4b** (numerator): the integral of `w₀` over "every cube has a bad face". -/
def Num4b (Lg : Lat3.LieData G) (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) : Prop :=
  ∃ c1 : ℝ, 0 < c1 ∧ ∀ c : ℝ, 0 < c → c ≤ c1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ K : ℕ, ∀ p0 : ℝ → ℝ, P0OK p0 →
    ∀ L₀ M₀ : ℕ, 0 < L₀ → 0 < M₀ → Even L₀ → Even M₀ → ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ → ∀ θ : Bool,
    ∀ (L Nt : ℕ) [NeZero L] [NeZero Nt], L = 2 ^ (j + θ.toNat) * L₀ → Nt = 2 ^ (j + θ.toNat) * M₀ →
    ∀ (m : Fin 3 → ℕ) [∀ i, NeZero (m i)] (hm : ∀ i, 2 * m i = n3 L Nt i)
      (σ : ℝ) (hσ : 0 < σ), σ = tau c l0 (j + θ.toNat) / (Sfun (2 * K + 14) (tau c l0 j) : ℝ) →
      ∫ U in ⋂ b : Cell m, Ev m hm (goodSet Lg (p0 (tau c l0 j) * g0 θ (tau c l0 j))) b,
          w0 (L := L) D hK hP (lam l0 (j + θ.toNat)) hσ (Sfun (2 * K + 14) (tau c l0 j) - 1) U
          ∂(Lat3.eta (n3 L Nt) G)
        ≤ C ^ Fintype.card (Cell m) *
          Real.exp (-(p0 (tau c l0 j)) ^ 2 * (Fintype.card (Cell m) : ℝ) / C)

/-- **4c** (denominator): `ν₀(all) ≥ C^{-#}`. -/
def Den4c (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) : Prop :=
  ∃ c1 : ℝ, 0 < c1 ∧ ∀ c : ℝ, 0 < c → c ≤ c1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ K : ℕ,
    ∀ L₀ M₀ : ℕ, 0 < L₀ → 0 < M₀ → Even L₀ → Even M₀ → ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ → ∀ θ : Bool,
    ∀ (L Nt : ℕ) [NeZero L] [NeZero Nt], L = 2 ^ (j + θ.toNat) * L₀ → Nt = 2 ^ (j + θ.toNat) * M₀ →
    ∀ (m : Fin 3 → ℕ) [∀ i, NeZero (m i)], (∀ i, 2 * m i = n3 L Nt i) →
    ∀ (σ : ℝ) (hσ : 0 < σ), σ = tau c l0 (j + θ.toNat) / (Sfun (2 * K + 14) (tau c l0 j) : ℝ) →
      (C ^ Fintype.card (Cell m))⁻¹ ≤
        ∫ U, w0 (L := L) D hK hP (lam l0 (j + θ.toNat)) hσ (Sfun (2 * K + 14) (tau c l0 j) - 1) U
          ∂(Lat3.eta (n3 L Nt) G)

/-- **Target `Level0`** (4d). -/
def Level0 (Lg : Lat3.LieData G) (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) : Prop :=
  ∃ c1 : ℝ, 0 < c1 ∧
    ∀ c : ℝ, 0 < c → c ≤ c1 → ∀ K : ℕ, ∀ p0 : ℝ → ℝ, P0OK p0 →
    ∀ L₀ M₀ : ℕ, 0 < L₀ → 0 < M₀ → Even L₀ → Even M₀ → ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ → ∀ θ : Bool,
    ∀ (tl : Chain.Tail) (hd : Chain.Head tl), Stmt2.TailFor2 (tau c l0 j) tl →
      HeadFor c l0 L₀ M₀ j θ hd →
      nuZero D hK hP K L₀ M₀ c l0 j θ hd
          (Lat3.Dgood Lg (n3 hd.L hd.Nt) (p0 (tau c l0 j)) (g0 θ (tau c l0 j)))ᶜ
        ≤ ENNReal.ofReal ((tau c l0 j) ^ K) * nuZero D hK hP K L₀ M₀ c l0 j θ hd Set.univ

end UVLean.Rp
