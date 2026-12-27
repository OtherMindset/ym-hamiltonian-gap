/- Section 7, job F (part 11): total sums, first moments, and the decomposition `ϱ = ∑ δ_i t_i`.
   No `sorry`. -/
import LongTable.S7f10

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem sp_fin {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) : (Function.support f).Finite := by
  apply (Bx R).finite_toSet.subset
  intro x hx
  by_contra h
  exact hx (hf x h)

theorem sp_fin_shift {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (u : ZP) :
    (Function.support fun d => f (d + u)).Finite := by
  have := (sp_fin hf).preimage (f := fun d : ZP => d + u) (add_left_injective u).injOn
  convert this using 1
  ext d; simp [Function.mem_support]

/-- the total sum -/
noncomputable def tot (f : ZP → ℝ) : ℝ := ∑ᶠ d, f d

/-- the first moment in direction `0` -/
noncomputable def mom0 (f : ZP → ℝ) : ℝ := ∑ᶠ d, (d 0 : ℝ) * f d

theorem tot_shift {R : ℕ} {f : ZP → ℝ} (u : ZP) : ∑ᶠ d, f (d + u) = ∑ᶠ d, f d :=
  finsum_comp_equiv (Equiv.addRight u) (f := f)

theorem tot_dl {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (u : ZP) : tot (dl u f) = 0 := by
  unfold tot dl
  rw [finsum_sub_distrib (sp_fin_shift hf u) (sp_fin hf)]
  rw [tot_shift (R := R)]; ring

theorem tot_sub {R : ℕ} {f g : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) :
    tot (f - g) = tot f - tot g := by
  unfold tot
  rw [← finsum_sub_distrib (sp_fin hf) (sp_fin hg)]
  rfl

theorem tot_add {R : ℕ} {f g : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) :
    tot (f + g) = tot f + tot g := by
  unfold tot
  rw [← finsum_add_distrib (sp_fin hf) (sp_fin hg)]
  rfl

theorem mom0_dl {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (u : ZP) :
    mom0 (dl u f) = -(u 0 : ℝ) * tot f := by
  unfold mom0 dl tot
  have h1 : (fun d : ZP => (d 0 : ℝ) * (f (d + u) - f d)) =
      fun d => (d 0 : ℝ) * f (d + u) - (d 0 : ℝ) * f d := by funext d; ring
  have hs : ∀ g : ZP → ℝ, Sp R g → (Function.support fun d : ZP => (d 0 : ℝ) * g d).Finite :=
    fun g hg => (sp_fin hg).subset (by
      intro d hd; simp only [Function.mem_support] at hd ⊢; intro h; apply hd; rw [h]; ring)
  have hs' : (Function.support fun d : ZP => (d 0 : ℝ) * f (d + u)).Finite :=
    (sp_fin_shift hf u).subset (by
      intro d hd; simp only [Function.mem_support] at hd ⊢; intro h; apply hd; rw [h]; ring)
  rw [h1, finsum_sub_distrib hs' (hs f hf)]
  have h2 := finsum_comp_equiv (Equiv.addRight u) (f := fun d : ZP => ((d 0 : ℤ) - u 0 : ℝ) * f d)
  simp only [Equiv.coe_addRight] at h2
  have h3 : (∑ᶠ d : ZP, (d 0 : ℝ) * f (d + u)) = ∑ᶠ d : ZP, ((d 0 : ℤ) - u 0 : ℝ) * f d := by
    rw [← h2]; congr 1; funext d; simp
  rw [h3]
  have h4 : (fun d : ZP => (((d 0 : ℤ) : ℝ) - (u 0 : ℤ)) * f d) =
      fun d => (d 0 : ℝ) * f d - (u 0 : ℝ) * f d := by funext d; ring
  rw [h4, finsum_sub_distrib (hs f hf)]
  · rw [← mul_finsum' _ (u 0 : ℝ) (sp_fin hf)]; ring
  · exact (sp_fin hf).subset (by
      intro d hd; simp only [Function.mem_support] at hd ⊢; intro h; apply hd; rw [h]; ring)

theorem mom0_add {R : ℕ} {f g : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) :
    mom0 (f + g) = mom0 f + mom0 g := by
  unfold mom0
  have hs : ∀ g : ZP → ℝ, Sp R g → (Function.support fun d : ZP => (d 0 : ℝ) * g d).Finite :=
    fun g hg => (sp_fin hg).subset (by
      intro d hd; simp only [Function.mem_support] at hd ⊢; intro h; apply hd; rw [h]; ring)
  rw [← finsum_add_distrib (hs f hf) (hs g hg)]
  congr 1; funext d; simp only [Pi.add_apply]; ring

theorem tot_Ei {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i : Fin 3) : tot (Ei i f) = tot f := by
  have hz := Ei_proj_zero hf i
  have hsp : Sp R (f - Ei i f) := sp_sub hf (Ei_sp hf i)
  have h1 := dl_iv hsp i 1 (Or.inl rfl)
  have hs : Sp R (iv i 1 (f - Ei i f)) :=
    iv_sp hsp i 1 (Or.inl rfl) (lsum_zero_of_Ei hz)
  have h2 : tot (f - Ei i f) = 0 := by
    rw [← h1, one_smul]
    exact tot_dl hs _
  rw [tot_sub hf (Ei_sp hf i)] at h2
  linarith

theorem Ei_vanish {i j : Fin 3} (hij : i ≠ j) {g : ZP → ℝ} (hg : ∀ x : ZP, x i ≠ 0 → g x = 0)
    (x : ZP) (hx : x i ≠ 0) : Ei j g x = 0 := by
  unfold Ei
  split_ifs with h
  · unfold lsum
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    apply hg
    rw [coord]
    simp [hij, hx]
  · rfl

theorem Ei_vanish_self (j : Fin 3) (g : ZP → ℝ) (x : ZP) (hx : x j ≠ 0) : Ei j g x = 0 := by
  unfold Ei; rw [if_neg hx]

theorem chain_zero {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (htot : tot f = 0) :
    Ei 2 (Ei 1 (Ei 0 f)) = 0 := by
  set g := Ei 2 (Ei 1 (Ei 0 f)) with hg
  have hs : Sp R g := Ei_sp (Ei_sp (Ei_sp hf 0) 1) 2
  have hv : ∀ x : ZP, x ≠ 0 → g x = 0 := by
    intro x hx
    have h0 : ∀ y : ZP, y 0 ≠ 0 → Ei 0 f y = 0 := fun y hy => Ei_vanish_self 0 f y hy
    have h1 : ∀ y : ZP, y 1 ≠ 0 → Ei 1 (Ei 0 f) y = 0 := fun y hy => Ei_vanish_self 1 _ y hy
    have h1' : ∀ y : ZP, y 0 ≠ 0 → Ei 1 (Ei 0 f) y = 0 :=
      fun y hy => Ei_vanish (by decide) h0 y hy
    by_cases c2 : x 2 ≠ 0
    · exact Ei_vanish_self 2 _ x c2
    · by_cases c1 : x 1 ≠ 0
      · exact Ei_vanish (by decide) h1 x c1
      · have c0 : x 0 ≠ 0 := by
          intro h0'
          apply hx
          funext k
          fin_cases k
          · exact h0'
          · by_contra h; exact c1 h
          · by_contra h; exact c2 h
        exact Ei_vanish (by decide) h1' x c0
  have ht : tot g = tot f := by
    rw [hg, tot_Ei (Ei_sp (Ei_sp hf 0) 1) 2, tot_Ei (Ei_sp hf 0) 1, tot_Ei hf 0]
  have h0 : g 0 = 0 := by
    have : tot g = g 0 := by
      unfold tot
      rw [finsum_eq_single _ (0 : ZP)]
      intro x hx; exact hv x hx
    rw [← this, ht, htot]
  funext x
  by_cases hx : x = 0
  · subst hx; exact h0
  · exact hv x hx

end SymF
end Lat3
end UVLean
