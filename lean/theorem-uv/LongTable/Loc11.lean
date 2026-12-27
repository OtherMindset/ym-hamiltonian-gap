/- Lemma 6.8 (ii): boxes of cells on the torus.  No `sorry`. -/
import LongTable.Loc10

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

def cellAt {n : Lat3.Tor} {N : ℕ} (c : CS n N) (x : Fin 3 → ℤ) : CS n N :=
  fun j => c j + ((x j : ℤ) : ZMod (n j / N))

def tri (x₁ x₂ x₃ : ℤ) : Fin 3 → ℤ := ![x₁, x₂, x₃]

theorem cellAt_cellAt {n : Lat3.Tor} {N : ℕ} (c : CS n N) (x x' : Fin 3 → ℤ) :
    cellAt (cellAt c x) x' = cellAt c (fun j => x j + x' j) := by
  funext j; simp only [cellAt]; push_cast; ring

theorem cellAt_zero {n : Lat3.Tor} {N : ℕ} (c : CS n N) : cellAt c (fun _ => 0) = c := by
  funext j; simp [cellAt]

theorem cellAt_inj {n : Lat3.Tor} {N : ℕ} {c : CS n N} {x x' : Fin 3 → ℤ}
    (h : cellAt c x = cellAt c x') (hs : ∀ j, |x j - x' j| < (n j / N : ℕ)) : x = x' := by
  funext j
  have h1 := congrFun h j
  simp only [cellAt, add_right_inj] at h1
  have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub (x' j) (x j) (n j / N)).mp h1.symm
  have : x j - x' j = 0 := by
    have h3 : (n j / N : ℤ) ∣ x j - x' j := by simpa using h2
    exact Int.eq_zero_of_abs_lt_dvd h3 (by exact_mod_cast hs j)
  linarith

def Bx {n : Lat3.Tor} {N : ℕ} (c : CS n N) (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) : Finset (CS n N) :=
  (range (a₁ + b₁ + 1) ×ˢ range (a₂ + b₂ + 1) ×ˢ range (a₃ + b₃ + 1)).image
    (fun i => cellAt c (tri ((i.1 : ℤ) - a₁) ((i.2.1 : ℤ) - a₂) ((i.2.2 : ℤ) - a₃)))

def Bs {n : Lat3.Tor} {N : ℕ} (y : CS n N) (M s₁ s₂ s₃ : ℕ) : Finset (CS n N) :=
  (Ico s₁ M ×ˢ Ico s₂ M ×ˢ Ico s₃ M).image (fun i => cellAt y (tri (i.1 : ℤ) (i.2.1 : ℤ) (i.2.2 : ℤ)))

theorem tri_zero (x₁ x₂ x₃ : ℤ) : tri x₁ x₂ x₃ 0 = x₁ := rfl
theorem tri_one (x₁ x₂ x₃ : ℤ) : tri x₁ x₂ x₃ 1 = x₂ := rfl
theorem tri_two (x₁ x₂ x₃ : ℤ) : tri x₁ x₂ x₃ 2 = x₃ := rfl

theorem tri_eta (x : Fin 3 → ℤ) : tri (x 0) (x 1) (x 2) = x := by
  funext j; fin_cases j <;> rfl

theorem mem_Bx {n : Lat3.Tor} {N : ℕ} {c c' : CS n N} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} :
    c' ∈ Bx c a₁ b₁ a₂ b₂ a₃ b₃ ↔ ∃ x : Fin 3 → ℤ, (-(a₁ : ℤ) ≤ x 0 ∧ x 0 ≤ b₁) ∧ (-(a₂ : ℤ) ≤ x 1 ∧ x 1 ≤ b₂) ∧
      (-(a₃ : ℤ) ≤ x 2 ∧ x 2 ≤ b₃) ∧ cellAt c x = c' := by
  unfold Bx
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i₁, i₂, i₃, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨tri ((i₁ : ℤ) - a₁) ((i₂ : ℤ) - a₂) ((i₃ : ℤ) - a₃), ?_, ?_, ?_, rfl⟩ <;>
      simp only [tri_zero, tri_one, tri_two] <;> omega
  · rintro ⟨x, ⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, rfl⟩
    refine ⟨(x 0 + a₁).toNat, (x 1 + a₂).toNat, (x 2 + a₃).toNat, ⟨by omega, by omega, by omega⟩, ?_⟩
    congr 1
    rw [← tri_eta x]
    congr 1 <;> simp only [tri_zero, tri_one, tri_two, tri_eta] <;> omega

theorem mem_Bs {n : Lat3.Tor} {N : ℕ} {y c' : CS n N} {M s₁ s₂ s₃ : ℕ} :
    c' ∈ Bs y M s₁ s₂ s₃ ↔ ∃ x : Fin 3 → ℤ, ((s₁ : ℤ) ≤ x 0 ∧ x 0 < M) ∧ ((s₂ : ℤ) ≤ x 1 ∧ x 1 < M) ∧
      ((s₃ : ℤ) ≤ x 2 ∧ x 2 < M) ∧ cellAt y x = c' := by
  unfold Bs
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Prod.exists]
  constructor
  · rintro ⟨i₁, i₂, i₃, ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩⟩, rfl⟩
    refine ⟨tri i₁ i₂ i₃, ?_, ?_, ?_, rfl⟩ <;> simp only [tri_zero, tri_one, tri_two] <;> omega
  · rintro ⟨x, ⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, rfl⟩
    refine ⟨(x 0).toNat, (x 1).toNat, (x 2).toNat, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    congr 1
    rw [← tri_eta x]
    congr 1 <;> simp only [tri_zero, tri_one, tri_two, tri_eta] <;> omega

theorem self_mem_Bx {n : Lat3.Tor} {N : ℕ} (c : CS n N) (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) : c ∈ Bx c a₁ b₁ a₂ b₂ a₃ b₃ := by
  rw [mem_Bx]
  refine ⟨fun _ => 0, ?_, ?_, ?_, cellAt_zero c⟩ <;> simp

/-- the box of `Bs` around `y = c - i` is the box `Bx` around `c` -/
theorem Bs_eq_Bx {n : Lat3.Tor} {N : ℕ} (c : CS n N) {M s₁ s₂ s₃ i₁ i₂ i₃ : ℕ}
    (h1 : s₁ ≤ i₁) (h1' : i₁ < M) (h2 : s₂ ≤ i₂) (h2' : i₂ < M) (h3 : s₃ ≤ i₃) (h3' : i₃ < M) :
    Bs (cellAt c (tri (-(i₁ : ℤ)) (-(i₂ : ℤ)) (-(i₃ : ℤ)))) M s₁ s₂ s₃ =
      Bx c (i₁ - s₁) (M - 1 - i₁) (i₂ - s₂) (M - 1 - i₂) (i₃ - s₃) (M - 1 - i₃) := by
  ext c'
  rw [mem_Bs, mem_Bx]
  constructor
  · rintro ⟨x, ⟨a1, a1'⟩, ⟨a2, a2'⟩, ⟨a3, a3'⟩, rfl⟩
    refine ⟨fun j => x j - tri i₁ i₂ i₃ j, ?_, ?_, ?_, ?_⟩
    · simp only [tri_zero]; push_cast [Nat.cast_sub (by omega : s₁ ≤ i₁), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : i₁ ≤ M - 1)]; omega
    · simp only [tri_one]; push_cast [Nat.cast_sub (by omega : s₂ ≤ i₂), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : i₂ ≤ M - 1)]; omega
    · simp only [tri_two]; push_cast [Nat.cast_sub (by omega : s₃ ≤ i₃), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : i₃ ≤ M - 1)]; omega
    · rw [cellAt_cellAt]
      congr 1
      funext j; fin_cases j <;> simp [tri] <;> ring
  · rintro ⟨x, ⟨a1, a1'⟩, ⟨a2, a2'⟩, ⟨a3, a3'⟩, rfl⟩
    refine ⟨fun j => x j + tri i₁ i₂ i₃ j, ?_, ?_, ?_, ?_⟩
    · simp only [tri_zero]; push_cast [Nat.cast_sub (by omega : s₁ ≤ i₁), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : i₁ ≤ M - 1)] at a1 a1'; omega
    · simp only [tri_one]; push_cast [Nat.cast_sub (by omega : s₂ ≤ i₂), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : i₂ ≤ M - 1)] at a2 a2'; omega
    · simp only [tri_two]; push_cast [Nat.cast_sub (by omega : s₃ ≤ i₃), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : i₃ ≤ M - 1)] at a3 a3'; omega
    · rw [cellAt_cellAt]
      congr 1
      funext j; fin_cases j <;> simp [tri] <;> ring

end
end Cube
end UVLean
