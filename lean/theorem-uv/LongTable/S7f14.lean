/- Section 7, job F (part 14): first moment in direction 2; total of `K2a`.  No `sorry`. -/
import LongTable.S7f13

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- the first moment in direction `2` -/
noncomputable def mom2 (f : ZP → ℝ) : ℝ := ∑ᶠ d, (d 2 : ℝ) * f d

theorem mom2_dl {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (u : ZP) :
    mom2 (dl u f) = -(u 2 : ℝ) * tot f := by
  unfold mom2 dl tot
  have h1 : (fun d : ZP => (d 2 : ℝ) * (f (d + u) - f d)) =
      fun d => (d 2 : ℝ) * f (d + u) - (d 2 : ℝ) * f d := by funext d; ring
  have hs : ∀ g : ZP → ℝ, Sp R g → (Function.support fun d : ZP => (d 2 : ℝ) * g d).Finite :=
    fun g hg => (sp_fin hg).subset (by
      intro d hd; simp only [Function.mem_support] at hd ⊢; intro h; apply hd; rw [h]; ring)
  have hs' : (Function.support fun d : ZP => (d 2 : ℝ) * f (d + u)).Finite :=
    (sp_fin_shift hf u).subset (by
      intro d hd; simp only [Function.mem_support] at hd ⊢; intro h; apply hd; rw [h]; ring)
  rw [h1, finsum_sub_distrib hs' (hs f hf)]
  have h2 := finsum_comp_equiv (Equiv.addRight u) (f := fun d : ZP => ((d 2 : ℤ) - u 2 : ℝ) * f d)
  simp only [Equiv.coe_addRight] at h2
  have h3 : (∑ᶠ d : ZP, (d 2 : ℝ) * f (d + u)) = ∑ᶠ d : ZP, ((d 2 : ℤ) - u 2 : ℝ) * f d := by
    rw [← h2]; congr 1; funext d; simp
  rw [h3]
  have h4 : (fun d : ZP => (((d 2 : ℤ) : ℝ) - (u 2 : ℤ)) * f d) =
      fun d => (d 2 : ℝ) * f d - (u 2 : ℝ) * f d := by funext d; ring
  rw [h4, finsum_sub_distrib (hs f hf)]
  · rw [← mul_finsum' _ (u 2 : ℝ) (sp_fin hf)]; ring
  · exact (sp_fin hf).subset (by
      intro d hd; simp only [Function.mem_support] at hd ⊢; intro h; apply hd; rw [h]; ring)


theorem mom2_sub {R : ℕ} {f g : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) :
    mom2 (f - g) = mom2 f - mom2 g := by
  unfold mom2
  have hs : ∀ g : ZP → ℝ, Sp R g → (Function.support fun d : ZP => (d 2 : ℝ) * g d).Finite :=
    fun g hg => (sp_fin hg).subset (by
      intro d hd; simp only [Function.mem_support] at hd ⊢; intro h; apply hd; rw [h]; ring)
  rw [← finsum_sub_distrib (hs f hf) (hs g hg)]
  congr 1; funext d; simp only [Pi.sub_apply]; ring

theorem mom2_Ei {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) : mom2 (Ei 0 f) = mom2 f := by
  have hz := Ei_proj_zero hf 0
  have hsp : Sp R (f - Ei 0 f) := sp_sub hf (Ei_sp hf 0)
  have h1 := dl_iv hsp 0 1 (Or.inl rfl)
  have hs : Sp R (iv 0 1 (f - Ei 0 f)) :=
    iv_sp hsp 0 1 (Or.inl rfl) (lsum_zero_of_Ei hz)
  have h2 : mom2 (f - Ei 0 f) = 0 := by
    rw [← h1, one_smul, mom2_dl hs]
    simp [eZ]
  rw [mom2_sub hf (Ei_sp hf 0)] at h2
  linarith

/-- the total of `K2a` is the first moment of the field -/
theorem tot_K2a {R : ℕ} {r : ZP → ℝ} (hr : Sp R r) (hs : Sp R (K2a (-1) r)) :
    tot (K2a (-1) r) = mom2 r := by
  have h1 := dl_iv (Ei_sp hr 0) 2 (-1) (Or.inr rfl)
  have h2 : mom2 (Ei 0 r) = tot (K2a (-1) r) := by
    rw [← h1]
    show mom2 (dl _ (K2a (-1) r)) = _
    rw [mom2_dl hs]
    simp [eZ]
  rw [← h2, mom2_Ei hr]

theorem mom2_eq_sum {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) :
    mom2 f = ∑ d ∈ Bx R, (d 2 : ℝ) * f d := by
  unfold mom2
  apply finsum_eq_sum_of_support_subset
  intro d hd
  simp only [Function.mem_support] at hd
  by_contra h
  apply hd
  rw [hf d (by simpa using h)]; ring

end SymF
end Lat3
end UVLean
