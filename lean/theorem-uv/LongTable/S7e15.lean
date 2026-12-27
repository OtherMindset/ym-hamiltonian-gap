/- Section 7, job E (part 15): character orthogonality and the bilinear Parseval identity on `(ℤ/M)³`.  No `sorry`. -/
import LongTable.S7e14

open Finset UVLean.Lat3.Cube7 ComplexConjugate Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

/-- an integer lift of a torus momentum -/
def lift {M : ℕ} (p : TZ M) : Fin 3 → ℤ := fun l => (((p l).val : ℕ) : ℤ)

theorem psi_lift (M : ℕ) [NeZero M] (p z : TZ M) :
    psi M (lift p) z = ZMod.stdAddChar (∑ l, p l * z l) := by
  unfold psi lift
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp

theorem addchar_sum {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ) {ι : Type*} (s : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem sum_mulShift_std (M : ℕ) [NeZero M] (b : ZMod M) :
    ∑ x : ZMod M, ZMod.stdAddChar (x * b) = if b = 0 then (M : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod M) ℂ)) b
    (ZMod.isPrimitive_stdAddChar M)
  rw [this]
  simp [ZMod.card]

theorem orth (M : ℕ) [NeZero M] (c : TZ M) :
    ∑ p : TZ M, ZMod.stdAddChar (∑ l, p l * c l) = if c = 0 then (M : ℂ) ^ 3 else 0 := by
  have h1 : ∀ p : TZ M, ZMod.stdAddChar (∑ l, p l * c l) = ∏ l, ZMod.stdAddChar (p l * c l) := by
    intro p; exact addchar_sum _ _ _
  simp only [h1]
  have h2 : ∑ p : TZ M, ∏ l, ZMod.stdAddChar (p l * c l) = ∏ l, ∑ x : ZMod M, ZMod.stdAddChar (x * c l) := by
    rw [Finset.prod_univ_sum]
    simp
  rw [h2]
  simp only [sum_mulShift_std]
  by_cases hc : c = 0
  · subst hc; simp
  · have : ∃ l, c l ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hc (funext hcon)
    obtain ⟨l, hl⟩ := this
    rw [if_neg hc]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

theorem orth_psi (M : ℕ) [NeZero M] (z y : TZ M) :
    ∑ p : TZ M, psi M (lift p) z * conj (psi M (lift p) y)
      = if z = y then (M : ℂ) ^ 3 else 0 := by
  have : ∀ p : TZ M, psi M (lift p) z * conj (psi M (lift p) y)
      = ZMod.stdAddChar (∑ l, p l * (z - y) l) := by
    intro p
    rw [psi_lift, psi_lift, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => by simp [mul_sub]; ring)
  simp only [this]
  rw [orth]
  simp [sub_eq_zero]

end SymE
end Lat3
end UVLean
