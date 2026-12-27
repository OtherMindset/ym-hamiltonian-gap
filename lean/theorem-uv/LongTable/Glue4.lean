/- Reply 17, D4 (part 2): neighbour cells and the face identity.  No `sorry`. -/
import LongTable.Glue3

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section
attribute [local instance] Classical.propDecidable

theorem zmod_mulN {n N M : ℕ} (hn : n = N * M) (x y : ℤ)
    (h : ((x : ℤ) : ZMod M) = ((y : ℤ) : ZMod M)) :
    (((N : ℤ) * x : ℤ) : ZMod n) = (((N : ℤ) * y : ℤ) : ZMod n) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  subst hn
  push_cast
  have : (N : ℤ) * y - N * x = N * (y - x) := by ring
  rw [this]
  exact mul_dvd_mul_left _ h

theorem iota_nbP {n : Lat3.Tor} {N : ℕ} (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) {y : Site} {α : Fin 3} (hy : y α = N) :
    iota N c y = iota N (nbP c α) (Function.update y α 0) := by
  funext j
  by_cases hj : j = α
  · subst hj
    have : NeZero (n j / N) := ⟨by have := hge j; omega⟩
    have hn : n j = N * (n j / N) := (Nat.mul_div_cancel' (hd j)).symm
    simp only [iota, nbP, Function.update_self, hy]
    have h1 : ((((N * (c j).val : ℕ) : ℤ) + (N : ℤ) : ℤ) : ZMod (n j)) =
        (((N : ℤ) * (((c j).val : ℤ) + 1) : ℤ) : ZMod (n j)) := by congr 1
    have h2 : ((((N * (c j + 1).val : ℕ) : ℤ) + 0 : ℤ) : ZMod (n j)) =
        (((N : ℤ) * (((c j + 1).val : ℕ) : ℤ) : ℤ) : ZMod (n j)) := by congr 1
    rw [h1, h2]
    apply zmod_mulN hn
    push_cast
    simp
  · simp only [iota, nbP, Function.update_of_ne hj]

theorem iota_nbM {n : Lat3.Tor} {N : ℕ} (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) {y : Site} {α : Fin 3} (hy : y α = 0) :
    iota N c y = iota N (nbM c α) (Function.update y α (N : ℤ)) := by
  have h := iota_nbP hd hge (nbM c α) (y := Function.update y α (N : ℤ)) (α := α) (by simp)
  rw [nbP_nbM, Function.update_idem, ← hy, Function.update_eq_self] at h
  exact h.symm

theorem Xc_nbP {n : Lat3.Tor} {N : ℕ} (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) (X : Lat3.Link n → ℝ) {y : Site} (hy : y ∈ Vf N) {α γ : Fin 3} (hα : y α = N)
    (hγ : γ ≠ α) :
    Xc N c X γ y = Xc N (nbP c α) X γ (Function.update y α 0) := by
  have hv : Function.update y α 0 ∈ Vf N := update_mem_vf hy α ⟨le_refl _, by positivity⟩
  have hg : (Function.update y α 0) γ = y γ := Function.update_of_ne hγ _ _
  simp only [Xc, hg, hv, hy, true_and, iota_nbP hd hge c hα]

theorem Xc_nbM {n : Lat3.Tor} {N : ℕ} (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) (X : Lat3.Link n → ℝ) {y : Site} (hy : y ∈ Vf N) {α γ : Fin 3} (hα : y α = 0)
    (hγ : γ ≠ α) :
    Xc N c X γ y = Xc N (nbM c α) X γ (Function.update y α (N : ℤ)) := by
  have hv : Function.update y α (N : ℤ) ∈ Vf N := update_mem_vf hy α ⟨by positivity, le_refl _⟩
  have hg : (Function.update y α (N : ℤ)) γ = y γ := Function.update_of_ne hγ _ _
  simp only [Xc, hg, hv, hy, true_and, iota_nbM hd hge c hα]

theorem face_top {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (CS n N)) (pr : CS n N → ℕ) (χc : CS n N → Site → ℝ)
    (hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0) (X' : Lat3.Link n → ℝ) {c : CS n N} (hc : c ∈ Y)
    {y : Site} (hy : y ∈ Vf N) {α γ : Fin 3} (hα : y α = N) (hγ : γ ≠ α) :
    Dw N γ (dltc N Y pr χc c) y =
      if nbP c α ∈ Y ∧ pr (nbP c α) < pr c then
        addG N (Xc N (nbP c α) X') (χc (nbP c α)) γ (Function.update y α 0)
          - addG N (Xc N c X') (χc c) γ y else 0 := by
  have hx := Xc_nbP hd hge c X' hy hα hγ
  have hg : (Function.update y α 0) γ = y γ := Function.update_of_ne hγ _ _
  by_cases w : 0 ≤ y γ ∧ y γ < N
  · have hy2 : y + e γ ∈ Vf N := vf_add_e hy w.2
    have hα2 : (y + e γ) α = N := by rw [e_ne (Ne.symm hγ)]; exact hα
    have hup : Function.update (y + e γ) α 0 = Function.update y α 0 + e γ := update_add_e (Ne.symm hγ) y 0
    simp only [Dw, if_pos w]
    rw [dltc_face_top hN Y pr χc hS hc hy2 hα2, dltc_face_top hN Y pr χc hS hc hy hα, hup]
    by_cases hf : nbP c α ∈ Y ∧ pr (nbP c α) < pr c
    · simp only [if_pos hf, addG, Dw, hg, if_pos w, hx]
      ring
    · simp only [if_neg hf]; ring
  · simp only [Dw, if_neg w]
    by_cases hf : nbP c α ∈ Y ∧ pr (nbP c α) < pr c
    · simp only [if_pos hf, addG, Dw, hg, if_neg w, hx]; ring
    · simp only [if_neg hf]

theorem face_bot {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (CS n N)) (pr : CS n N → ℕ) (χc : CS n N → Site → ℝ)
    (hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0) (X' : Lat3.Link n → ℝ) {c : CS n N} (hc : c ∈ Y)
    {y : Site} (hy : y ∈ Vf N) {α γ : Fin 3} (hα : y α = 0) (hγ : γ ≠ α) :
    Dw N γ (dltc N Y pr χc c) y =
      if nbM c α ∈ Y ∧ pr (nbM c α) < pr c then
        addG N (Xc N (nbM c α) X') (χc (nbM c α)) γ (Function.update y α (N : ℤ))
          - addG N (Xc N c X') (χc c) γ y else 0 := by
  have hx := Xc_nbM hd hge c X' hy hα hγ
  have hg : (Function.update y α (N : ℤ)) γ = y γ := Function.update_of_ne hγ _ _
  by_cases w : 0 ≤ y γ ∧ y γ < N
  · have hy2 : y + e γ ∈ Vf N := vf_add_e hy w.2
    have hα2 : (y + e γ) α = 0 := by rw [e_ne (Ne.symm hγ)]; exact hα
    have hup : Function.update (y + e γ) α (N : ℤ) = Function.update y α (N : ℤ) + e γ :=
      update_add_e (Ne.symm hγ) y _
    simp only [Dw, if_pos w]
    rw [dltc_face_bot hN Y pr χc hS hc hy2 hα2, dltc_face_bot hN Y pr χc hS hc hy hα, hup]
    by_cases hf : nbM c α ∈ Y ∧ pr (nbM c α) < pr c
    · simp only [if_pos hf, addG, Dw, hg, if_pos w, hx]
      ring
    · simp only [if_neg hf]; ring
  · simp only [Dw, if_neg w]
    by_cases hf : nbM c α ∈ Y ∧ pr (nbM c α) < pr c
    · simp only [if_pos hf, addG, Dw, hg, if_neg w, hx]; ring
    · simp only [if_neg hf]

end
end Cube
end UVLean
