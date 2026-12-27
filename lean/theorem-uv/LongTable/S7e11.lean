/- Section 7, job E (part 11): plane waves on the torus (step 1 of Lemma 7.2).  No `sorry`. -/
import LongTable.S7e10
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

abbrev TZ (M : ℕ) := Fin 3 → ZMod M

/-- shift of a torus point by an integer vector -/
def shZ {M : ℕ} (d : ZP) (z : TZ M) : TZ M := fun l => z l + ((d l : ℤ) : ZMod M)

/-- the unit vector `e_j` -/
def ev (j : Fin 3) : ZP := Pi.single j 1

/-- the curl of a real field on the torus: `(curl A)_i = D_{i+1}A_{i+2} - D_{i+2}A_{i+1}` -/
def curlM {M : ℕ} (A : TZ M → Fin 3 → ℝ) (z : TZ M) : Fin 3 → ℝ := fun i =>
  (A (shZ (ev (i + 1)) z) (i + 2) - A z (i + 2)) - (A (shZ (ev (i + 2)) z) (i + 1) - A z (i + 1))

/-- the hypothesis of Lemma 7.2: the form `⟨dA, m₀ dA⟩` dominates `K₁⁻¹‖dA‖²` on tori of side `M ≥ M₀` -/
def TorusHyp (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K1 : ℝ) (M₀ : ℕ) : Prop :=
  ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ A : TZ M → Fin 3 → ℝ,
    K1⁻¹ * ∑ z, ∑ I, (curlM A z I) ^ 2 ≤
      ∑ z, ∑ I, ∑ J, ∑ d ∈ Bx R, m₀ I J d * curlM A z I * curlM A (shZ d z) J

/-- plane wave -/
noncomputable def psi (M : ℕ) [NeZero M] (p : Fin 3 → ℤ) (z : TZ M) : ℂ :=
  ZMod.stdAddChar (∑ l, ((p l : ℤ) : ZMod M) * z l)

/-- its momentum -/
noncomputable def kk (M : ℕ) (p : Fin 3 → ℤ) : Fin 3 → ℝ := fun l => 2 * Real.pi * (p l : ℝ) / M

theorem psi_shift (M : ℕ) [NeZero M] (p : Fin 3 → ℤ) (d : ZP) (z : TZ M) :
    psi M p (shZ d z) = psi M p z * ex (ph (kk M p) d) := by
  unfold psi shZ ex ph kk
  have h : ∑ l, ((p l : ℤ) : ZMod M) * (z l + ((d l : ℤ) : ZMod M))
      = ∑ l, ((p l : ℤ) : ZMod M) * z l + ((∑ l, p l * d l : ℤ) : ZMod M) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => by ring)
  rw [h, AddChar.map_add_eq_mul, ZMod.stdAddChar_coe]
  congr 2
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  push_cast
  have : ∑ x : Fin 3, 2 * (Real.pi : ℂ) * (p x : ℂ) / (M : ℂ) * (d x : ℂ)
      = 2 * (Real.pi : ℂ) / (M : ℂ) * ∑ x : Fin 3, (p x : ℂ) * (d x : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [this]; ring

theorem psi_norm (M : ℕ) [NeZero M] (p : Fin 3 → ℤ) (z : TZ M) : ‖psi M p z‖ = 1 := by
  unfold psi
  rw [ZMod.stdAddChar_apply]
  simp

theorem psi_ev (M : ℕ) [NeZero M] (p : Fin 3 → ℤ) (j : Fin 3) (z : TZ M) :
    psi M p (shZ (ev j) z) - psi M p z = dl (kk M p) j * psi M p z := by
  rw [psi_shift]
  have : ph (kk M p) (ev j) = kk M p j := by
    unfold ph ev
    simp [Pi.single_apply]
  rw [this]
  unfold dl
  ring

/-- complex curl of the plane wave field `a ψ` -/
theorem curl_wave (M : ℕ) [NeZero M] (p : Fin 3 → ℤ) (a : V3) (z : TZ M) (i : Fin 3) :
    (a (i + 2) * psi M p (shZ (ev (i + 1)) z) - a (i + 2) * psi M p z)
      - (a (i + 1) * psi M p (shZ (ev (i + 2)) z) - a (i + 1) * psi M p z)
      = cross (dl (kk M p)) a i * psi M p z := by
  have h1 := psi_ev M p (i + 1) z
  have h2 := psi_ev M p (i + 2) z
  unfold cross
  have e1 : a (i + 2) * psi M p (shZ (ev (i + 1)) z) - a (i + 2) * psi M p z
      = a (i + 2) * (psi M p (shZ (ev (i + 1)) z) - psi M p z) := by ring
  have e2 : a (i + 1) * psi M p (shZ (ev (i + 2)) z) - a (i + 1) * psi M p z
      = a (i + 1) * (psi M p (shZ (ev (i + 2)) z) - psi M p z) := by ring
  rw [e1, e2, h1, h2]; ring

end SymE
end Lat3
end UVLean
