/- Reply 29, `Num`: the real inequalities of `theoremF_final` as one structure.  No `sorry`.
Changes against `theoremF_final` (as asked): `card (Site n')`, `card (Link n')`, `finrank`, `card (CS n' N)` are replaced by
one natural number `A4` that bounds each of them, and the conditions on the sides of the torus are `N (2ϱ+3) ≤ side`. -/
import LongTable.S12s15

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- the numeric content of `NumS` (the kernel data is separate) -/
structure NumSReal (ρ EC κ : ℝ) (W R N : ℕ) (s : ℝ) : Prop where
  hκ : 0 < κ
  hW1 : 1 ≤ W
  hW : 24 * κ ^ 2 * R * Cov.cR R ≤ W
  hs0 : 0 ≤ s
  hsmall : 144 * (8 * Real.pi * ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (EC * (2 * s)) ^ 2 ≤ 1
  hs' : 6 * R * W * EC * s ≤ (8 * κ ^ 2 * Cov.cR R)⁻¹

/-- the coercivity constant as a function of `ρ, κ, N` -/
noncomputable def CzR (ρ κ : ℝ) (N : ℕ) : ℝ :=
  36 * (8 * Real.pi * ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3)

/-- the constant `Cup` of the hessian bound -/
noncomputable def CupR (κ : ℝ) : ℝ := 48 * (κ + 1 / (4 * κ))

/-- the error `ε_F` of Theorem F with the torus bound `A4` in place of the cards -/
noncomputable def epsFA (N r k0 : ℕ) (ρ κ W' M g η₀ Fm T : ℝ) (R A4 : ℕ) : ℝ :=
  epsF N r k0 ((Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) M g Fm)) ^ 2 * (A4 : ℝ))
    (CzR ρ κ N) (delta0C N r κ W' ρ) T ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀))) ((N : ℝ) ^ 24 * (g + η₀)) A4 A4

/-- the quantity `θ` of Theorem F with the torus bound `A4` -/
noncomputable def thetaA (N r : ℕ) (κ g η₀ ebar sC : ℝ) (A4 : ℕ) : ℝ :=
  (Real.exp (2 * ebar) - 1 + ((A4 : ℝ) * Real.exp (2 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))))) *
    (2 * Real.exp (-(sC ^ 2) / (4 * κ)))) * Real.exp (2 * ebar))

/-- **`Num`**: every real inequality that Theorem F needs.  `ρ, EC, dm` are `Lg.ρ`, `Ns.E.C`, `finrank 𝔤`;
`A4` bounds the cards of the torus. -/
structure Num (ρ EC κ M : ℝ) (dm W R N r k0 ϱ A4 : ℕ)
    (g η₀ Fm P s t sB Bh εh W' Wh K T p sC ebar c0 c0' c1 : ℝ) : Prop where
  -- integers
  hN16 : 16 ≤ N
  hR1 : 1 ≤ R
  hRN4 : 4 * R + 4 ≤ N
  hRN : R ^ 4 ≤ N
  hWN : W + R + 1 ≤ N
  hr : 5 ≤ r
  hϱ : k0 * (2 * r + 4) + 3 * r + 12 ≤ ϱ
  hA4 : 1 ≤ A4
  -- the data of `NumS` for `s` and for `4 (2 (2ϱ+1) s)`
  ns : NumSReal ρ EC κ W R N s
  ns0 : NumSReal ρ EC κ W R N (4 * (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s))
  hρ : 1 ≤ ρ
  hEC : 1 ≤ EC
  -- signs
  hM0 : 0 ≤ M
  hg : 0 < g
  hη₀ : 0 ≤ η₀
  hFm0 : 0 ≤ Fm
  hP : g⁻¹ * Fm ≤ P
  ht : 0 ≤ t
  hT : 0 ≤ T
  hp : 0 ≤ p
  hsC0 : 0 ≤ sC
  hW'0 : 0 < W'
  hWh0 : 0 < Wh
  -- the constants `C0, C0', C1` of the three lemmas
  hW'' : c0 * κ ^ 2 * Real.log (2 * N) ≤ W'
  hW''' : c0' * κ ^ 2 * Real.log (2 * N) ≤ W'
  hWC : c1 * κ ^ 2 * Real.log (2 * N) ≤ Wh
  hCN : EC ≤ N
  hκN : κ ≤ N
  hRNr : (R : ℝ) ≤ N
  hg40 : g * (N : ℝ) ^ 40 ≤ 1 / 100
  hφ : g⁻¹ * (Real.pi * ρ / 2 * s) ≤ (N : ℝ) ^ 3
  hsm : TSmall R N κ M t EC ρ
  hδ : Real.sqrt (((Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) M g Fm)) ^ 2 * (A4 : ℝ)) * CzR ρ κ N *
      (1 + delta0C N r κ W' ρ)) / 2 + delta0C N r κ W' ρ / 2 ≤ 1 / 8
  hδ0h : delta0C N r κ W' ρ ≤ 1 / 2
  hη : (Real.sqrt 2) ^ A4 * Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀))) + 1 - T / 8) ≤ 1 / 2
  hδ1 : (N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀)) ≤ 1 / 10
  hb : 3 * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2 ≤ 1 / 4
  hη' : (Real.sqrt 2) ^ A4 * Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + Real.log 2) + 1 - T / 8) ≤ 1 / 2
  hebar : (Real.sqrt (((Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) M g Fm)) ^ 2 * (A4 : ℝ)) *
        CzR ρ κ N * (1 + delta0C N r κ W' ρ)) / 2 + delta0C N r κ W' ρ / 2) * (1 + T) +
      2 * ((Real.sqrt 2) ^ A4 * Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + Real.log 2) + 1 - T / 8)) ≤ ebar
  hsC : (dm : ℝ) * sC ^ 2 ≤ (p / 4) ^ 2
  hsmall' : 2 * (8 * Real.pi * ρ * (N : ℝ) ^ 2) * EC * t ≤ 1 / 2
  hxN : 2 * (8 * Real.pi * ρ * (N : ℝ) ^ 2) * (p / 2 + P) ≤ (N : ℝ) ^ 4
  hS : g * (4 * (N : ℝ) ^ 4 + P) ≤ 1 / 100
  hcurv : EC * g * (4 * (N : ℝ) ^ 4 + P) ^ 2 ≤ p / 2
  -- the data of `Hpt`
  hsB : 2 * (2 * ((r + 8 : ℕ) : ℝ)) * s ≤ sB
  hsB' : sB ≤ 1 / 400
  hB0 : 0 ≤ Bh
  hε0 : 0 ≤ εh
  hεh : g⁻¹ * ((16 * EC + 2 * EC * (Real.pi * ρ / 2)) * sB ^ 2) ≤ εh
  hBh : (g⁻¹ * Fm + g⁻¹ * ((16 * EC + 2 * EC * (Real.pi * ρ / 2) + 2 * EC * (Real.pi * ρ / 2)) * sB ^ 2)) /
      Real.sqrt N ≤ Bh
  hbigW : (2 * (r : ℝ) + 7) ^ 3 * (3 * ((N : ℝ) + 1) ^ 3) *
      (4 * (8 * Real.pi * ρ * (N : ℝ) ^ 2) * (4 * Bh + Real.sqrt N * Bh) + Real.sqrt N * Bh) ^ 2 *
        Real.exp (-(2 * ((r : ℝ) - 1) / Wh)) ≤ Wh ^ 3 * Bh ^ 2
  hK : 1 ≤ K
  hCK : EC ≤ K
  hCzK : CzR ρ κ N ≤ K
  hMK : M ≤ K
  hBxK : ((Cube7.Bx R).card : ℝ) ≤ K
  hRK : (R : ℝ) ≤ K
  hXK : (3 * ((N : ℝ) ^ 3 * (2 * (r : ℝ) + 1) ^ 3)) *
      (CzR ρ κ N * (M * (3 * ((Cube7.Bx R).card : ℝ) *
        (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * Fm)) *
        (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * Fm))))) ≤ K ^ 2
  hAK : (3 * ((N : ℝ) ^ 3 * (2 * ((r + 5 : ℕ) : ℝ) + 1) ^ 3)) * (g⁻¹ * (Real.pi * ρ / 2 * sB)) ≤ K
  hZK : (N : ℝ) ^ 3 * (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 3 ≤ K
  hSK : 3 * ((N : ℝ) ^ 3 * (2 * ((r + 5 : ℕ) : ℝ) + 1) ^ 3) ≤ K
  hPK : 81 * ((N : ℝ) + 1) ^ 3 ≤ K
  hTB : TSmall R N κ M sB EC ρ
  hHB : HptBound N R r κ ρ M g Fm Wh Bh εh K sB (CzR ρ κ N) (CupR κ) dm ≤ (p / 4) ^ 2
  hθ : thetaA N r κ g η₀ ebar sC A4 ≤ 1 / 2

end Blk
end Lat3
end UVLean
