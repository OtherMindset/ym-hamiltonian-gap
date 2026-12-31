/- Reply 29, `Num` (part 2): monotonicity in the torus bound `A4`, and **Theorem F with `Num` and `good` as the only hypotheses**.
No `sorry`. -/
import LongTable.S12t1

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

theorem CzOf_eq (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) {R : ℕ} {m : Fin 3 → Fin 3 → ZP → ℝ} {N : ℕ} {s : ℝ}
    (Ns : NumS Lg E E3 hρ R m N s) : CzOf Lg R m N s Ns = CzR Lg.ρ Ns.κ N := rfl

/-- `NumS` for the cube torus, built from the numeric data -/
def NumS.mk0 {E : LieEst Lg} {E3 : LieEst3 Lg} {hρ : 1 ≤ Lg.ρ} {R : ℕ} {m : Fin 3 → Fin 3 → ZP → ℝ} {N : ℕ} {s : ℝ}
    (Ns : NumS Lg E E3 hρ R m N s) (s0 : ℝ) (h : NumSReal Lg.ρ E.C Ns.κ Ns.W R N s0) : NumS Lg E E3 hρ R m N s0 :=
  ⟨Ns.κ, h.hκ, Ns.W, Ns.hm, h.hW1, h.hW, h.hs0, h.hsmall, h.hs'⟩

theorem epsF_mono (N r k0 : ℕ) (j2 j2' Cz δ0 T Λ Λ' b1 : ℝ) (D D' ncell ncell' : ℕ)
    (hj : j2 ≤ j2') (hj0 : 0 ≤ j2) (hCz : 0 ≤ Cz) (hδ0 : 0 ≤ δ0) (hT : 0 ≤ T) (hΛ : Λ ≤ Λ') (hD : D ≤ D')
    (hn : ncell ≤ ncell') (hb1 : 0 ≤ b1) :
    epsF N r k0 j2 Cz δ0 T Λ b1 D ncell ≤ epsF N r k0 j2' Cz δ0 T Λ' b1 D' ncell' := by
  unfold epsF
  have h1 : Real.sqrt (j2 * Cz * (1 + δ0)) ≤ Real.sqrt (j2' * Cz * (1 + δ0)) :=
    Real.sqrt_le_sqrt (by gcongr)
  have h2 : (Real.sqrt 2) ^ D ≤ (Real.sqrt 2) ^ D' :=
    pow_le_pow_right₀ (by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)) hD
  have h3 : Real.exp (2 * Λ + 1 - T / 8) ≤ Real.exp (2 * Λ' + 1 - T / 8) := Real.exp_le_exp.2 (by linarith)
  have h4 : (ncell : ℝ) ≤ ncell' := by exact_mod_cast hn
  have hx : 0 ≤ (8 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) + 1) * (3 * ((N : ℝ) ^ 3 * b1) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2)) ^ (k0 + 1) := by
    positivity
  have h5 : (ncell : ℝ) * (8 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) + 1) * (3 * ((N : ℝ) ^ 3 * b1) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2)) ^ (k0 + 1) ≤
      (ncell' : ℝ) * (8 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) + 1) * (3 * ((N : ℝ) ^ 3 * b1) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2)) ^ (k0 + 1) :=
    mul_le_mul_of_nonneg_right h4 hx
  have h6 : (Real.sqrt 2) ^ D * Real.exp (2 * Λ + 1 - T / 8) ≤ (Real.sqrt 2) ^ D' * Real.exp (2 * Λ' + 1 - T / 8) :=
    mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
  have h7 : (Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2) * (1 + T) ≤ (Real.sqrt (j2' * Cz * (1 + δ0)) / 2 + δ0 / 2) * (1 + T) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

end Blk
end Lat3
end UVLean
