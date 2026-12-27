/- Reply 17, D4 (part 3): norm bookkeeping on one cell.  No `sorry`. -/
import LongTable.Glue4

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section
attribute [local instance] Classical.propDecidable

theorem faceV_eq_faceF {N : ℕ} {X : Fld} (hX : SupL N X) (α : Fin 3) (σ : Bool) :
    faceV N X α σ = faceF N X α σ := by
  unfold faceV faceF
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  by_cases h : γ ≠ α
  · rw [if_pos h, if_pos h]
    rw [finsum_eq_sum_of_support_subset _ (s := Vf N) (fun s hs => by
      have : (if s α = crn N σ then X γ s ^ 2 else 0) ≠ 0 := by simpa using hs
      by_cases h0 : s α = crn N σ
      · rw [if_pos h0] at this
        have : X γ s ≠ 0 := fun h => this (by rw [h]; ring)
        exact (hX γ s this).1
      · rw [if_neg h0] at this; exact absurd rfl this)]
    unfold Fc
    rw [Finset.sum_filter]
  · rw [if_neg h, if_neg h]

theorem nsq_add_le' {N : ℕ} {f g : Site → ℝ} (hf : ∀ s, f s ≠ 0 → s ∈ Vf N)
    (hg : ∀ s, g s ≠ 0 → s ∈ Vf N) :
    nsq (fun s => f s + g s) ≤ 2 * nsq f + 2 * nsq g := by
  have hfg : ∀ s, f s + g s ≠ 0 → s ∈ Vf N := by
    intro s hs
    by_contra hc
    apply hs
    have h1 : f s = 0 := by by_contra h; exact hc (hf s h)
    have h2 : g s = 0 := by by_contra h; exact hc (hg s h)
    rw [h1, h2]; ring
  rw [nsq_vf hfg, nsq_vf hf, nsq_vf hg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun s _ => ?_)
  nlinarith [sq_nonneg (f s - g s)]

theorem sum_update_le {N : ℕ} (α : Fin 3) (σ σ' : Bool) {g : Site → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ∑ y ∈ Fc N α σ, g (Function.update y α (crn N σ')) ≤ ∑ y ∈ Fc N α σ', g y := by
  rw [← Finset.sum_image (f := g) (g := fun y => Function.update y α (crn N σ'))]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun _ _ _ => hg _)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hyV, _⟩ := mem_Fc.mp hy
    exact mem_Fc.mpr ⟨update_mem_vf hyV α (crn_range N σ'), by simp⟩
  · intro y hy z hz hyz
    have hy' := (mem_Fc.mp hy).2
    have hz' := (mem_Fc.mp hz).2
    funext j
    by_cases hj : j = α
    · subst hj; rw [hy', hz']
    · have := congrFun hyz j
      simpa [Function.update_of_ne hj] using this

/-- the glued-and-corrected field `X_c = X'^c + dχ_c` of the cell `c` -/
def Xf {n : Lat3.Tor} (N : ℕ) (X' : Lat3.Link n → ℝ) (χc : CS n N → Site → ℝ) (c : CS n N) : Fld :=
  addG N (Xc N c X') (χc c)

theorem crn_true (N : ℕ) : crn N true = (N : ℤ) := by simp [crn]
theorem crn_false (N : ℕ) : crn N false = 0 := by simp [crn]

theorem faceV_dlt_top {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (CS n N)) (pr : CS n N → ℕ) (χc : CS n N → Site → ℝ)
    (hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0) (X' : Lat3.Link n → ℝ) {c : CS n N} (hc : c ∈ Y)
    (α : Fin 3) :
    faceV N (fun γ => Dw N γ (dltc N Y pr χc c)) α true ≤
      if nbP c α ∈ Y ∧ pr (nbP c α) < pr c then
        2 * faceV N (Xf N X' χc (nbP c α)) α false + 2 * faceV N (Xf N X' χc c) α true else 0 := by
  have key : ∀ γ, γ ≠ α → ∀ y ∈ Fc N α true,
      Dw N γ (dltc N Y pr χc c) y =
      if nbP c α ∈ Y ∧ pr (nbP c α) < pr c then
        Xf N X' χc (nbP c α) γ (Function.update y α 0) - Xf N X' χc c γ y else 0 := by
    intro γ hγ y hy
    obtain ⟨hyV, hyα⟩ := mem_Fc.mp hy
    exact face_top hN hd hge Y pr χc hS X' hc hyV (by rw [hyα, crn_true]) hγ
  by_cases hf : nbP c α ∈ Y ∧ pr (nbP c α) < pr c
  · rw [if_pos hf]
    unfold faceV
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun γ _ => ?_)
    by_cases hγ : γ ≠ α
    · simp only [if_pos hγ]
      calc ∑ y ∈ Fc N α true, (Dw N γ (dltc N Y pr χc c) y) ^ 2
          ≤ ∑ y ∈ Fc N α true, (2 * (Xf N X' χc (nbP c α) γ (Function.update y α (crn N false))) ^ 2
              + 2 * (Xf N X' χc c γ y) ^ 2) := by
            refine Finset.sum_le_sum (fun y hy => ?_)
            rw [key γ hγ y hy, if_pos hf, crn_false]
            nlinarith [sq_nonneg (Xf N X' χc (nbP c α) γ (Function.update y α 0) + Xf N X' χc c γ y)]
        _ = 2 * ∑ y ∈ Fc N α true, (Xf N X' χc (nbP c α) γ (Function.update y α (crn N false))) ^ 2
              + 2 * ∑ y ∈ Fc N α true, (Xf N X' χc c γ y) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ _ := by
            have := sum_update_le (N := N) α true false
              (g := fun y' => (Xf N X' χc (nbP c α) γ y') ^ 2) (fun y => sq_nonneg _)
            linarith
    · simp only [if_neg hγ]; norm_num
  · rw [if_neg hf]
    unfold faceV
    refine le_of_eq (Finset.sum_eq_zero (fun γ _ => ?_))
    by_cases hγ : γ ≠ α
    · rw [if_pos hγ]
      refine Finset.sum_eq_zero (fun y hy => ?_)
      show (Dw N γ (dltc N Y pr χc c) y) ^ 2 = 0
      rw [key γ hγ y hy, if_neg hf]; norm_num
    · rw [if_neg hγ]

theorem faceV_dlt_bot {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (CS n N)) (pr : CS n N → ℕ) (χc : CS n N → Site → ℝ)
    (hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0) (X' : Lat3.Link n → ℝ) {c : CS n N} (hc : c ∈ Y)
    (α : Fin 3) :
    faceV N (fun γ => Dw N γ (dltc N Y pr χc c)) α false ≤
      if nbM c α ∈ Y ∧ pr (nbM c α) < pr c then
        2 * faceV N (Xf N X' χc (nbM c α)) α true + 2 * faceV N (Xf N X' χc c) α false else 0 := by
  have key : ∀ γ, γ ≠ α → ∀ y ∈ Fc N α false,
      Dw N γ (dltc N Y pr χc c) y =
      if nbM c α ∈ Y ∧ pr (nbM c α) < pr c then
        Xf N X' χc (nbM c α) γ (Function.update y α (N : ℤ)) - Xf N X' χc c γ y else 0 := by
    intro γ hγ y hy
    obtain ⟨hyV, hyα⟩ := mem_Fc.mp hy
    exact face_bot hN hd hge Y pr χc hS X' hc hyV (by rw [hyα, crn_false]) hγ
  by_cases hf : nbM c α ∈ Y ∧ pr (nbM c α) < pr c
  · rw [if_pos hf]
    unfold faceV
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun γ _ => ?_)
    by_cases hγ : γ ≠ α
    · simp only [if_pos hγ]
      calc ∑ y ∈ Fc N α false, (Dw N γ (dltc N Y pr χc c) y) ^ 2
          ≤ ∑ y ∈ Fc N α false, (2 * (Xf N X' χc (nbM c α) γ (Function.update y α (crn N true))) ^ 2
              + 2 * (Xf N X' χc c γ y) ^ 2) := by
            refine Finset.sum_le_sum (fun y hy => ?_)
            rw [key γ hγ y hy, if_pos hf, crn_true]
            nlinarith [sq_nonneg (Xf N X' χc (nbM c α) γ (Function.update y α (N : ℤ)) + Xf N X' χc c γ y)]
        _ = 2 * ∑ y ∈ Fc N α false, (Xf N X' χc (nbM c α) γ (Function.update y α (crn N true))) ^ 2
              + 2 * ∑ y ∈ Fc N α false, (Xf N X' χc c γ y) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ _ := by
            have := sum_update_le (N := N) α false true
              (g := fun y' => (Xf N X' χc (nbM c α) γ y') ^ 2) (fun y => sq_nonneg _)
            linarith
    · simp only [if_neg hγ]; norm_num
  · rw [if_neg hf]
    unfold faceV
    refine le_of_eq (Finset.sum_eq_zero (fun γ _ => ?_))
    by_cases hγ : γ ≠ α
    · rw [if_pos hγ]
      refine Finset.sum_eq_zero (fun y hy => ?_)
      show (Dw N γ (dltc N Y pr χc c) y) ^ 2 = 0
      rw [key γ hγ y hy, if_neg hf]; norm_num
    · rw [if_neg hγ]

def Touch {n : Lat3.Tor} {N : ℕ} (c c' : CS n N) : Prop :=
  ∀ j, c' j = c j ∨ c' j = c j + 1 ∨ c' j = c j - 1

/-- `S_c`: the sum of `‖dX‖²` over the cells of `Y` touching `c` -/
def Ssum {n : Lat3.Tor} {N : ℕ} (Y : Finset (CS n N)) (X' : Lat3.Link n → ℝ) (c : CS n N) : ℝ :=
  ∑ c' ∈ Y.filter (fun c' => Touch c c'), Ener N (Xc N c' X')

theorem Ssum_nonneg {n : Lat3.Tor} {N : ℕ} (Y : Finset (CS n N)) (X' : Lat3.Link n → ℝ) (c : CS n N) :
    0 ≤ Ssum Y X' c := Finset.sum_nonneg (fun _ _ => Ener_nonneg _ _)

theorem Ener_le_Ssum {n : Lat3.Tor} {N : ℕ} {Y : Finset (CS n N)} (X' : Lat3.Link n → ℝ) {c c' : CS n N}
    (h : c' ∈ Y) (ht : Touch c c') : Ener N (Xc N c' X') ≤ Ssum Y X' c :=
  Finset.single_le_sum (f := fun c' => Ener N (Xc N c' X')) (fun _ _ => Ener_nonneg _ _)
    (Finset.mem_filter.mpr ⟨h, ht⟩)

theorem touch_refl {n : Lat3.Tor} {N : ℕ} (c : CS n N) : Touch c c := fun j => Or.inl rfl

theorem touch_nbP {n : Lat3.Tor} {N : ℕ} (c : CS n N) (α : Fin 3) : Touch c (nbP c α) := by
  intro j
  by_cases hj : j = α
  · subst hj; right; left; simp [nbP]
  · left; simp [nbP, Function.update_of_ne hj]

theorem touch_nbM {n : Lat3.Tor} {N : ℕ} (c : CS n N) (α : Fin 3) : Touch c (nbM c α) := by
  intro j
  by_cases hj : j = α
  · subst hj; right; right; simp [nbM]
  · left; simp [nbM, Function.update_of_ne hj]

end
end Cube
end UVLean
