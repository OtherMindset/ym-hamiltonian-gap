/- Cyclic products and sums over `Fin (n+1)` slabs. -/
import LongTable.Slab

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {A V : Type*} [TopologicalSpace A] [TopologicalSpace V]

/-- `∏_s f (w s, π (w (s+1)))` with cyclic addition in `Fin (n+1)`. -/
def cprod (f : A × V → ℝ) (π : A → V) (n : ℕ) (w : Fin (n + 1) → A) : ℝ :=
  ∏ s : Fin (n + 1), f (w s, π (w (s + 1)))

/-- `∑_s f (w s, π (w (s+1)))`. -/
def csum (f : A × V → ℝ) (π : A → V) (n : ℕ) (w : Fin (n + 1) → A) : ℝ :=
  ∑ s : Fin (n + 1), f (w s, π (w (s + 1)))

theorem castSucc_add_one' (n : ℕ) (i : Fin n) : i.castSucc + 1 = i.succ := Fin.coeSucc_eq_succ

theorem last_add_one' (n : ℕ) : Fin.last n + 1 = 0 := by simp

theorem rho_eq_cprod (R : A × V → ℝ) (π : A → V) (n : ℕ) (w : Fin (n + 1) → A) :
    rho R π n w = cprod R π n w := by
  unfold rho cprod
  rw [Fin.prod_univ_castSucc]
  simp only [castSucc_add_one', last_add_one']

theorem cprod_mul (f g : A × V → ℝ) (π : A → V) (n : ℕ) (w : Fin (n + 1) → A) :
    cprod (fun p => f p * g p) π n w = cprod f π n w * cprod g π n w := by
  unfold cprod; rw [Finset.prod_mul_distrib]

theorem cprod_le {f g : A × V → ℝ} (hf : ∀ p, 0 ≤ f p) (hfg : ∀ p, f p ≤ g p) (π : A → V) (n : ℕ)
    (w : Fin (n + 1) → A) : cprod f π n w ≤ cprod g π n w :=
  Finset.prod_le_prod₀ (fun s _ => hf _) (fun s _ => hfg _)

theorem cprod_nonneg {f : A × V → ℝ} (hf : ∀ p, 0 ≤ f p) (π : A → V) (n : ℕ) (w : Fin (n + 1) → A) :
    0 ≤ cprod f π n w := Finset.prod_nonneg fun s _ => hf _

theorem cprod_const_mul (c : ℝ) (f : A × V → ℝ) (π : A → V) (n : ℕ) (w : Fin (n + 1) → A) :
    cprod (fun p => c * f p) π n w = c ^ (n + 1) * cprod f π n w := by
  unfold cprod; rw [Finset.prod_mul_distrib]; simp

theorem cprod_exp (x : A × V → ℝ) (π : A → V) (n : ℕ) (w : Fin (n + 1) → A) :
    cprod (fun p => Real.exp (x p)) π n w = Real.exp (csum x π n w) := by
  unfold cprod csum; rw [Real.exp_sum]

theorem cont_cprod {f : A × V → ℝ} (hf : Continuous f) {π : A → V} (hπ : Continuous π) (n : ℕ) :
    Continuous (cprod f π n) := by
  unfold cprod
  refine continuous_finsetProd _ fun s _ => hf.comp ?_
  exact (continuous_apply s).prodMk (hπ.comp (continuous_apply (s + 1)))

theorem cont_csum {f : A × V → ℝ} (hf : Continuous f) {π : A → V} (hπ : Continuous π) (n : ℕ) :
    Continuous (csum f π n) := by
  unfold csum
  refine continuous_finsetSum _ fun s _ => hf.comp ?_
  exact (continuous_apply s).prodMk (hπ.comp (continuous_apply (s + 1)))

end
end UVLean
