/- Section 7, job F (part 25): symmetrisation of the kernel.  No `sorry`. -/
import LongTable.S7f24

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem sp_negarg {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) : Sp R (fun d => f (-d)) := by
  intro x hx
  apply hf
  intro h
  apply hx
  rw [mem_Bx] at h ⊢
  intro k; have := h k; simp only [Pi.neg_apply] at this; omega

theorem bd_negarg {B : ℝ} {f : ZP → ℝ} (hf : Bd B f) : Bd B (fun d => f (-d)) :=
  fun x => hf (-x)

/-- the swap of the two fields -/
def swapE : ZP × ZP ≃ ZP × ZP where
  toFun p := (p.1 + p.2, -p.2)
  invFun q := (q.1 + q.2, -q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

theorem bf_swap (f φ ψ : ZP → ℝ) : bf f φ ψ = bf (fun d => f (-d)) ψ φ := by
  unfold bf
  rw [← finsum_comp_equiv swapE (f := fun q : ZP × ZP => f (-q.2) * ψ q.1 * φ (q.1 + q.2))]
  congr 1; funext p
  simp only [swapE, Equiv.coe_fn_mk, neg_neg, add_neg_cancel_right]
  ring

theorem form_swap (n : Fin 3 → Fin 3 → ZP → ℝ) (φ : Fin 3 → ZP → ℝ) :
    form (fun i j d => n j i (-d)) φ φ = form n φ φ := by
  unfold form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  exact (bf_swap (n i j) (φ i) (φ j)).symm

/-- the symmetrised kernel -/
noncomputable def nsym (n : Fin 3 → Fin 3 → ZP → ℝ) : Fin 3 → Fin 3 → ZP → ℝ :=
  fun i j d => (n i j d + n j i (-d)) / 2

theorem nsym_symm (n : Fin 3 → Fin 3 → ZP → ℝ) (i j : Fin 3) (d : ZP) :
    nsym n i j d = nsym n j i (-d) := by
  unfold nsym; rw [neg_neg]; ring

theorem nsym_sp {R : ℕ} {n : Fin 3 → Fin 3 → ZP → ℝ} (hn : ∀ i j, Sp R (n i j)) (i j : Fin 3) :
    Sp R (nsym n i j) := by
  have : nsym n i j = (1 / 2 : ℝ) • (n i j + fun d => n j i (-d)) := by
    funext d; simp only [nsym, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [this]
  exact sp_smul _ (sp_add (hn i j) (sp_negarg (hn j i)))

theorem nsym_bd {R : ℕ} {B : ℝ} {n : Fin 3 → Fin 3 → ZP → ℝ} (hb : ∀ i j, Bd B (n i j)) (i j : Fin 3) :
    Bd B (nsym n i j) := by
  intro d
  have h1 := hb i j d
  have h2 := hb j i (-d)
  unfold nsym
  rw [abs_div]
  have := abs_add_le (n i j d) (n j i (-d))
  have h3 : |(2 : ℝ)| = 2 := by norm_num
  rw [h3, div_le_iff₀ (by norm_num)]
  linarith

theorem form_nsym {R : ℕ} {S : ℕ} {n : Fin 3 → Fin 3 → ZP → ℝ} (hn : ∀ i j, Sp R (n i j))
    {φ : Fin 3 → ZP → ℝ} (hφ : ∀ k, Sp S (φ k)) :
    form (nsym n) φ φ = form n φ φ := by
  have hn' : ∀ i j, Sp R (fun d => n j i (-d)) := fun i j => sp_negarg (hn j i)
  have e : ∀ i j, bf (nsym n i j) (φ i) (φ j) =
      (1 / 2 : ℝ) * (bf (n i j) (φ i) (φ j) + bf (fun d => n j i (-d)) (φ i) (φ j)) := by
    intro i j
    have : nsym n i j = (1 / 2 : ℝ) • (n i j + fun d => n j i (-d)) := by
      funext d; simp only [nsym, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [this, bf_smul_ker (sp_add (hn i j) (hn' i j)) (hφ i), bf_add_ker (hn i j) (hn' i j) (hφ i)]
  have h2 := form_swap n φ
  unfold form at h2 ⊢
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [h2]; ring

end SymF
end Lat3
end UVLean
