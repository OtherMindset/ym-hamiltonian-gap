/- Lemma 6.8 (ii): distances and boxes, and the sum over the positions of a box.  No `sorry`. -/
import LongTable.Loc11

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem vec_of_cdc {n : Lat3.Tor} {N : ℕ} [∀ j, NeZero (n j / N)] {c c' : CS n N} {r : ℕ} (h : cdc c c' ≤ r) :
    ∃ x : Fin 3 → ℤ, cellAt c x = c' ∧ ∀ j, |x j| ≤ r := by
  refine ⟨fun j => (c' j - c j).valMinAbs, ?_, ?_⟩
  · funext j; simp only [cellAt]; rw [ZMod.coe_valMinAbs]; ring
  · intro j
    have h1 : cd (n j / N) (c j - c' j) ≤ cdc c c' :=
      Finset.le_sup (f := fun j => cd (n j / N) (c j - c' j)) (Finset.mem_univ j)
    have h2 : cd (n j / N) (c j - c' j) = ((c' j - c j).valMinAbs).natAbs := by
      rw [← neg_sub, cd_neg]; rfl
    have : ((c' j - c j).valMinAbs).natAbs ≤ r := by omega
    show |(c' j - c j).valMinAbs| ≤ r
    rw [Int.abs_eq_natAbs]; exact_mod_cast this

theorem cdc_ge_vec {n : Lat3.Tor} {N : ℕ} [∀ j, NeZero (n j / N)] {c c' : CS n N} {x : Fin 3 → ℤ}
    (hx : cellAt c x = c') (hs : ∀ j, 2 * (x j).natAbs ≤ n j / N) (j : Fin 3) : (x j).natAbs ≤ cdc c c' := by
  have h1 : cd (n j / N) (c j - c' j) ≤ cdc c c' :=
    Finset.le_sup (f := fun j => cd (n j / N) (c j - c' j)) (Finset.mem_univ j)
  have h2 : c j - c' j = -((x j : ℤ) : ZMod (n j / N)) := by
    rw [← hx]; simp only [cellAt]; ring
  have h3 : cd (n j / N) (c j - c' j) = cd (n j / N) ((x j : ℤ) : ZMod (n j / N)) := by
    rw [h2, cd_neg]
  have h4 := cd_ge_of_int (n j / N) (x j) (x j).natAbs le_rfl (by have := hs j; omega)
  omega

theorem near_mem_Bx {n : Lat3.Tor} {N : ℕ} [∀ j, NeZero (n j / N)] {c c' : CS n N} {r : ℕ} (h : cdc c c' ≤ r) :
    c' ∈ Bx c r r r r r r := by
  obtain ⟨x, hx, hb⟩ := vec_of_cdc h
  rw [mem_Bx]
  refine ⟨x, ?_, ?_, ?_, hx⟩ <;> (have := hb 0; have := hb 1; have := hb 2; simp only [abs_le] at *; omega)

theorem agree_Bx {n : Lat3.Tor} {N : ℕ} [∀ j, NeZero (n j / N)] {M r : ℕ} (hM : ∀ j, 2 * M ≤ n j / N)
    (c : CS n N) {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} (ha₁ : a₁ < M) (hb₁ : b₁ < M) (ha₂ : a₂ < M) (hb₂ : b₂ < M)
    (ha₃ : a₃ < M) (hb₃ : b₃ < M) (c' : CS n N) (hc : cdc c c' ≤ r) :
    c' ∈ Bx c a₁ b₁ a₂ b₂ a₃ b₃ ↔
      c' ∈ Bx c (min a₁ r) (min b₁ r) (min a₂ r) (min b₂ r) (min a₃ r) (min b₃ r) := by
  rw [mem_Bx, mem_Bx]
  constructor
  · rintro ⟨x, ⟨p1, p1'⟩, ⟨p2, p2'⟩, ⟨p3, p3'⟩, hx⟩
    have h0 : 2 * (x 0).natAbs ≤ n 0 / N := by have := hM 0; omega
    have h1 : 2 * (x 1).natAbs ≤ n 1 / N := by have := hM 1; omega
    have h2 : 2 * (x 2).natAbs ≤ n 2 / N := by have := hM 2; omega
    have hs : ∀ j, 2 * (x j).natAbs ≤ n j / N := by
      intro j; fin_cases j
      · exact h0
      · exact h1
      · exact h2
    have q0 := cdc_ge_vec hx hs 0
    have q1 := cdc_ge_vec hx hs 1
    have q2 := cdc_ge_vec hx hs 2
    refine ⟨x, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hx⟩ <;> omega
  · rintro ⟨x, ⟨p1, p1'⟩, ⟨p2, p2'⟩, ⟨p3, p3'⟩, hx⟩
    refine ⟨x, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hx⟩ <;> omega

theorem sum_y_box {n : Lat3.Tor} {N : ℕ} [∀ j, NeZero (n j / N)] (c : CS n N) (M s₁ s₂ s₃ : ℕ)
    (hM : ∀ j, M ≤ n j / N) (F : CS n N → ℝ) :
    ∑ y : CS n N, (if c ∈ Bs y M s₁ s₂ s₃ then F y else 0) =
      ∑ i ∈ Ico s₁ M ×ˢ Ico s₂ M ×ˢ Ico s₃ M,
        F (cellAt c (tri (-(i.1 : ℤ)) (-(i.2.1 : ℤ)) (-(i.2.2 : ℤ)))) := by
  rw [← Finset.sum_filter]
  set g : ℕ × ℕ × ℕ → CS n N := fun i => cellAt c (tri (-(i.1 : ℤ)) (-(i.2.1 : ℤ)) (-(i.2.2 : ℤ))) with hg
  have hset : Finset.univ.filter (fun y : CS n N => c ∈ Bs y M s₁ s₂ s₃) =
      (Ico s₁ M ×ˢ Ico s₂ M ×ˢ Ico s₃ M).image g := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product, Finset.mem_Ico,
      Prod.exists, mem_Bs]
    constructor
    · rintro ⟨x, ⟨p1, p1'⟩, ⟨p2, p2'⟩, ⟨p3, p3'⟩, hx⟩
      refine ⟨(x 0).toNat, (x 1).toNat, (x 2).toNat, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      have : y = cellAt (cellAt y x) (fun j => -(x j)) := by
        rw [cellAt_cellAt]; conv_lhs => rw [← cellAt_zero y]
        congr 1; funext j; ring
      rw [hx] at this
      rw [this, hg]; simp only
      congr 1
      funext j; fin_cases j <;> simp [tri] <;> omega
    · rintro ⟨i₁, i₂, i₃, ⟨⟨p1, p1'⟩, ⟨p2, p2'⟩, ⟨p3, p3'⟩⟩, rfl⟩
      refine ⟨tri i₁ i₂ i₃, ?_, ?_, ?_, ?_⟩
      · simp only [tri_zero]; omega
      · simp only [tri_one]; omega
      · simp only [tri_two]; omega
      · simp only [hg]; rw [cellAt_cellAt]
        conv_rhs => rw [← cellAt_zero c]
        congr 1; funext j; fin_cases j <;> simp [tri]
  rw [hset, Finset.sum_image]
  intro i hi i' hi' h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at hi hi'
  obtain ⟨a1, a2, a3⟩ := i
  obtain ⟨b1, b2, b3⟩ := i'
  simp only [hg] at h
  dsimp only at hi hi'
  have hM0 := hM 0
  have hM1 := hM 1
  have hM2 := hM 2
  have k0 : |(-(a1 : ℤ)) - (-(b1 : ℤ))| < ((n 0 / N : ℕ) : ℤ) := by rw [abs_lt]; constructor <;> omega
  have k1 : |(-(a2 : ℤ)) - (-(b2 : ℤ))| < ((n 1 / N : ℕ) : ℤ) := by rw [abs_lt]; constructor <;> omega
  have k2 : |(-(a3 : ℤ)) - (-(b3 : ℤ))| < ((n 2 / N : ℕ) : ℤ) := by rw [abs_lt]; constructor <;> omega
  have key : ∀ j : Fin 3, |tri (-(a1 : ℤ)) (-(a2 : ℤ)) (-(a3 : ℤ)) j - tri (-(b1 : ℤ)) (-(b2 : ℤ)) (-(b3 : ℤ)) j| <
      ((n j / N : ℕ) : ℤ) := by
    intro j; fin_cases j
    · exact k0
    · exact k1
    · exact k2
  have := cellAt_inj h key
  have e0 := congrFun this 0
  have e1 := congrFun this 1
  have e2 := congrFun this 2
  simp only [tri_zero, tri_one, tri_two] at e0 e1 e2
  simp only [Prod.mk.injEq]
  omega

end
end Cube
end UVLean
