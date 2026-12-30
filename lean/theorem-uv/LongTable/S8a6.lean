/- Reply 21, job A (part 6): gauge invariance of the quadratic form gives `H D = 0` (kernel form).
   No `sorry`. -/
import LongTable.S8a5

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem form_add_both {R S : ℕ} {n : Fin 3 → Fin 3 → ZP → ℝ} (hn : ∀ i j, Sp R (n i j))
    {φ φ' ψ ψ' : Fin 3 → ZP → ℝ} (hφ : ∀ k, Sp S (φ k)) (hφ' : ∀ k, Sp S (φ' k)) :
    form n (fun k => φ k + φ' k) (fun k => ψ k + ψ' k) =
      form n φ ψ + form n φ ψ' + form n φ' ψ + form n φ' ψ' := by
  unfold form
  have key : ∀ i j, bf (n i j) (φ i + φ' i) (ψ j + ψ' j) =
      bf (n i j) (φ i) (ψ j) + bf (n i j) (φ i) (ψ' j) + bf (n i j) (φ' i) (ψ j) + bf (n i j) (φ' i) (ψ' j) := by
    intro i j
    rw [bf_add_left (hn i j) (hφ i) (hφ' i), bf_add_right (hn i j) (hφ i), bf_add_right (hn i j) (hφ' i)]
    ring
  calc _ = ∑ i, ∑ j, (bf (n i j) (φ i) (ψ j) + bf (n i j) (φ i) (ψ' j) + bf (n i j) (φ' i) (ψ j)
        + bf (n i j) (φ' i) (ψ' j)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => key i j))
    _ = _ := by simp only [Finset.sum_add_distrib]

theorem bf_neg_right (f φ ψ : ZP → ℝ) : bf f φ (fun x => -ψ x) = -bf f φ ψ := by
  unfold bf
  rw [← finsum_neg_distrib]
  refine finsum_congr (fun p => ?_)
  ring

theorem bf_neg_left (f φ ψ : ZP → ℝ) : bf f (fun x => -φ x) ψ = -bf f φ ψ := by
  unfold bf
  rw [← finsum_neg_distrib]
  refine finsum_congr (fun p => ?_)
  ring

theorem form_neg_right (n : Fin 3 → Fin 3 → ZP → ℝ) (φ ψ : Fin 3 → ZP → ℝ) :
    form n φ (fun k x => -ψ k x) = -form n φ ψ := by
  unfold form
  simp only [bf_neg_right, Finset.sum_neg_distrib]

theorem form_neg_left (n : Fin 3 → Fin 3 → ZP → ℝ) (φ ψ : Fin 3 → ZP → ℝ) :
    form n (fun k x => -φ k x) ψ = -form n φ ψ := by
  unfold form
  simp only [bf_neg_left, Finset.sum_neg_distrib]

theorem form_comm {n : Fin 3 → Fin 3 → ZP → ℝ} (hsym : ∀ i j d, n i j d = n j i (-d))
    (φ ψ : Fin 3 → ZP → ℝ) : form n φ ψ = form n ψ φ := by
  unfold form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [bf_swap]
  congr 1
  funext d
  rw [hsym j i (-d)]; simp

theorem hHD_of_inv {R : ℕ} {H : Fin 3 → Fin 3 → ZP → ℝ} (hH : ∀ i j, Sp R (H i j))
    (hsym : ∀ i j d, H i j d = H j i (-d))
    (hinv : ∀ (S : ℕ) (A : Fin 3 → ZP → ℝ) (ψ : ZP → ℝ), (∀ k, Sp S (A k)) → Sp S ψ →
        form H (fun k => A k + dl (eZ k) ψ) (fun k => A k + dl (eZ k) ψ) = form H A A) :
    ∀ i, dl (-eZ 0) (H i 0) + dl (-eZ 1) (H i 1) + dl (-eZ 2) (H i 2) = 0 := by
  intro i
  funext x
  set S := supNorm x with hS
  have h0 : (0 : ZP) ∈ Bx S := SymE.zero_mem_Bx _
  have hx : x ∈ Bx S := mem_Bx_supNorm x
  set A : Fin 3 → ZP → ℝ := vf i 0 with hA
  have hAs : ∀ k, Sp S (A k) := fun k => sp_vf h0 i k
  have hAs' : ∀ k, Sp (S + 1) (A k) := fun k => sp_mono (Nat.le_succ S) (hAs k)
  set D : Fin 3 → ZP → ℝ := fun k => dl (eZ k) (ind x) with hD
  have hDs : ∀ k, Sp (S + 1) (D k) := fun k => sp_dlE (sp_ind hx) k
  have hDn : ∀ k, dl (eZ k) (fun y => -ind x y) = fun y => -D k y := by
    intro k; funext y; simp [hD, dl]; ring
  have e1 := hinv (S + 1) A (ind x) hAs' (sp_mono (Nat.le_succ S) (sp_ind hx))
  have e2 := hinv (S + 1) A (fun y => -ind x y) hAs'
    (sp_mono (Nat.le_succ S) (by exact sp_neg (sp_ind hx)))
  simp only [hDn] at e2
  rw [form_add_both hH hAs' hDs] at e1
  have hnegs : ∀ k, Sp (S + 1) (fun y => -D k y) := fun k => by exact sp_neg (hDs k)
  rw [form_add_both hH hAs' hnegs] at e2
  rw [form_neg_right, form_neg_left, form_neg_left, form_neg_right] at e2
  have hc := form_comm hsym D A
  have hFAD : form H A D = 0 := by linarith
  -- evaluate `form H A D`
  have hev : form H A D = ∑ l, (H i l (x + -eZ l) - H i l x) := by
    unfold form
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      have hDl : D l = ind (x + -eZ l) - ind x := by
        funext y
        simp only [hD, dl, ind, Pi.sub_apply]
        have : (y + eZ l = x) ↔ (y = x + -eZ l) := by
          constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel
        simp only [this]
      have hAi : A i = ind 0 := by simp [hA, vf]
      rw [hDl, hAi, bf_sub_right (hH i l) (sp_ind h0), bf_ind, bf_ind]
      simp
    · intro k _ hk
      refine Finset.sum_eq_zero (fun l _ => ?_)
      have : A k = fun _ => 0 := by simp [hA, vf, hk]
      rw [this]; exact bf_zero_left _ _
    · simp
  rw [hev] at hFAD
  simp only [Pi.add_apply, Pi.zero_apply, dl, Fin.sum_univ_three] at hFAD ⊢
  linarith

end SymF
end Lat3
end UVLean
