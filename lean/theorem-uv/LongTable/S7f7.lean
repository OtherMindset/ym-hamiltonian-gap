/- Section 7, job F (part 7): the pairing `bf` through a kernel and the transport rules.
   No `sorry`. -/
import LongTable.S7f6

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `∑_z ∑_d f(d) φ(z) ψ(z+d)` as one sum over `ℤ³ × ℤ³` -/
noncomputable def bf (f φ ψ : ZP → ℝ) : ℝ := ∑ᶠ p : ZP × ZP, f p.2 * φ p.1 * ψ (p.1 + p.2)

theorem mem_Bx_of_ne {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) {x : ZP} (h : f x ≠ 0) : x ∈ Bx R := by
  by_contra hx; exact h (hf x hx)

theorem bf_fin {R S : ℕ} {f φ : ZP → ℝ} (hf : Sp R f) (hφ : Sp S φ) (ψ : ZP → ℝ) :
    (Function.support fun p : ZP × ZP => f p.2 * φ p.1 * ψ (p.1 + p.2)).Finite := by
  apply ((Bx S) ×ˢ (Bx R)).finite_toSet.subset
  intro p hp
  simp only [Function.mem_support] at hp
  have h1 : f p.2 ≠ 0 := fun h => hp (by simp [h])
  have h2 : φ p.1 ≠ 0 := fun h => hp (by simp [h])
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
  exact ⟨mem_Bx_of_ne hφ h2, mem_Bx_of_ne hf h1⟩

theorem bf_add_ker {R S : ℕ} {f g φ : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) (hφ : Sp S φ)
    (ψ : ZP → ℝ) : bf (f + g) φ ψ = bf f φ ψ + bf g φ ψ := by
  unfold bf
  rw [← finsum_add_distrib (bf_fin hf hφ ψ) (bf_fin hg hφ ψ)]
  congr 1; funext p; simp only [Pi.add_apply]; ring

theorem bf_sub_ker {R S : ℕ} {f g φ : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) (hφ : Sp S φ)
    (ψ : ZP → ℝ) : bf (f - g) φ ψ = bf f φ ψ - bf g φ ψ := by
  unfold bf
  rw [← finsum_sub_distrib (bf_fin hf hφ ψ) (bf_fin hg hφ ψ)]
  congr 1; funext p; simp only [Pi.sub_apply]; ring

theorem bf_smul_ker {R S : ℕ} {f φ : ZP → ℝ} (hf : Sp R f) (hφ : Sp S φ) (c : ℝ)
    (ψ : ZP → ℝ) : bf (c • f) φ ψ = c * bf f φ ψ := by
  unfold bf
  rw [mul_finsum' _ c (bf_fin hf hφ ψ)]
  congr 1; funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem bf_add_left {R S : ℕ} {f φ φ' : ZP → ℝ} (hf : Sp R f) (hφ : Sp S φ) (hφ' : Sp S φ')
    (ψ : ZP → ℝ) : bf f (φ + φ') ψ = bf f φ ψ + bf f φ' ψ := by
  unfold bf
  rw [← finsum_add_distrib (bf_fin hf hφ ψ) (bf_fin hf hφ' ψ)]
  congr 1; funext p; simp only [Pi.add_apply]; ring

theorem bf_sub_left {R S : ℕ} {f φ φ' : ZP → ℝ} (hf : Sp R f) (hφ : Sp S φ) (hφ' : Sp S φ')
    (ψ : ZP → ℝ) : bf f (φ - φ') ψ = bf f φ ψ - bf f φ' ψ := by
  unfold bf
  rw [← finsum_sub_distrib (bf_fin hf hφ ψ) (bf_fin hf hφ' ψ)]
  congr 1; funext p; simp only [Pi.sub_apply]; ring

theorem bf_sub_right {R S : ℕ} {f φ : ZP → ℝ} (hf : Sp R f) (hφ : Sp S φ) (ψ ψ' : ZP → ℝ) :
    bf f φ (ψ - ψ') = bf f φ ψ - bf f φ ψ' := by
  unfold bf
  rw [← finsum_sub_distrib (bf_fin hf hφ ψ) (bf_fin hf hφ ψ')]
  congr 1; funext p; simp only [Pi.sub_apply]; ring

theorem bf_add_right {R S : ℕ} {f φ : ZP → ℝ} (hf : Sp R f) (hφ : Sp S φ) (ψ ψ' : ZP → ℝ) :
    bf f φ (ψ + ψ') = bf f φ ψ + bf f φ ψ' := by
  unfold bf
  rw [← finsum_add_distrib (bf_fin hf hφ ψ) (bf_fin hf hφ ψ')]
  congr 1; funext p; simp only [Pi.add_apply]; ring

theorem sp_shift {R : ℕ} {u : ZP} (hu : supNorm u ≤ 1) {f : ZP → ℝ} (hf : Sp R f) :
    Sp (R + 1) (fun x => f (x + u)) := by
  intro x hx
  apply hf
  intro h
  apply hx
  rw [mem_Bx] at h ⊢
  intro k
  have hk : |u k| ≤ 1 := by
    have : (u k).natAbs ≤ supNorm u := by
      unfold supNorm
      exact Finset.le_sup (f := fun i => (u i).natAbs) (Finset.mem_univ k)
    have h2 : (u k).natAbs ≤ 1 := this.trans hu
    rcases abs_cases (u k) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
  have := h k
  simp only [Pi.add_apply] at this
  rw [abs_le] at hk
  constructor <;> push_cast <;> omega

/-- transport of a difference on the left field onto the kernel -/
theorem bf_dl_left {R S : ℕ} {f φ : ZP → ℝ} (hf : Sp R f) (hφ : Sp S φ) (e : ZP)
    (he : supNorm e ≤ 1) (he' : supNorm (-e) ≤ 1) (ψ : ZP → ℝ) :
    bf f (dl e φ) ψ = bf (dl e f) φ ψ := by
  have hφs : Sp (S + 1) (fun x => φ (x + e)) := sp_shift he hφ
  have hfs : Sp (R + 1) (fun x => f (x + e)) := sp_shift he hf
  have h1 : bf f (dl e φ) ψ = bf f (fun x => φ (x + e)) ψ - bf f φ ψ := by
    rw [show dl e φ = (fun x => φ (x + e)) - φ from rfl]
    exact bf_sub_left hf hφs (sp_mono (Nat.le_succ S) hφ) ψ
  have h2 : bf (dl e f) φ ψ = bf (fun x => f (x + e)) φ ψ - bf f φ ψ := by
    rw [show dl e f = (fun x => f (x + e)) - f from rfl]
    exact bf_sub_ker hfs (sp_mono (Nat.le_succ R) hf) hφ ψ
  rw [h1, h2]
  congr 1
  unfold bf
  let T : ZP × ZP ≃ ZP × ZP :=
    { toFun := fun p => (p.1 + e, p.2 - e)
      invFun := fun p => (p.1 - e, p.2 + e)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have := finsum_comp_equiv T (f := fun p : ZP × ZP => f (p.2 + e) * φ p.1 * ψ (p.1 + p.2))
  rw [← this]
  congr 1; funext p
  simp only [T, Equiv.coe_fn_mk]
  rw [sub_add_cancel]
  congr 2
  abel

/-- transport of a difference on the right field onto the kernel -/
theorem bf_dl_right {R S : ℕ} {f φ : ZP → ℝ} (hf : Sp R f) (hφ : Sp S φ) (e : ZP)
    (he : supNorm e ≤ 1) (he' : supNorm (-e) ≤ 1) (ψ : ZP → ℝ) :
    bf f φ (dl e ψ) = bf (dl (-e) f) φ ψ := by
  have hfs : Sp (R + 1) (fun x => f (x + -e)) := sp_shift he' hf
  have h1 : bf f φ (dl e ψ) = bf f φ (fun x => ψ (x + e)) - bf f φ ψ := by
    rw [show dl e ψ = (fun x => ψ (x + e)) - ψ from rfl]
    exact bf_sub_right hf hφ _ _
  have h2 : bf (dl (-e) f) φ ψ = bf (fun x => f (x + -e)) φ ψ - bf f φ ψ := by
    rw [show dl (-e) f = (fun x => f (x + -e)) - f from rfl]
    exact bf_sub_ker hfs (sp_mono (Nat.le_succ R) hf) hφ ψ
  rw [h1, h2]
  congr 1
  unfold bf
  let T : ZP × ZP ≃ ZP × ZP :=
    { toFun := fun p => (p.1, p.2 + e)
      invFun := fun p => (p.1, p.2 - e)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have := finsum_comp_equiv T (f := fun p : ZP × ZP => f (p.2 + -e) * φ p.1 * ψ (p.1 + p.2))
  rw [← this]
  congr 1; funext p
  simp only [T, Equiv.coe_fn_mk]
  rw [show p.2 + e + -e = p.2 by abel]
  congr 2
  abel

end SymF
end Lat3
end UVLean
