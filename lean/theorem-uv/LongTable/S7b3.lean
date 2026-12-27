/- Section 7, job B (part 3): the matrix `m = Radᵀ Q Rad`.  No `sorry`. -/
import LongTable.S7b2

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

noncomputable section
attribute [local instance] Classical.propDecidable

/-- the unit plaquette field at `u` -/
def dl (u : Pos × Fin 3) : RF := fun a b c I => if ((a, b, c), I) = u then 1 else 0

theorem Rad_lin {ι : Type*} (s : Finset ι) (f : ι → ℝ) (G : ι → RF) (a b c : ℕ) (μ : Fin 3) :
    Rad (fun a b c I => ∑ u ∈ s, f u * G u a b c I) a b c μ = ∑ u ∈ s, f u * Rad (G u) a b c μ := by
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp
  rcases hμ with rfl | rfl | rfl
  · have e1 : ∑ j ∈ range c, ∑ u ∈ s, f u * G u a b j 1 = ∑ u ∈ s, ∑ j ∈ range c, f u * G u a b j 1 :=
      Finset.sum_comm
    have e2 : ∑ j ∈ range b, ∑ u ∈ s, f u * G u a j 0 0 = ∑ u ∈ s, ∑ j ∈ range b, f u * G u a j 0 0 :=
      Finset.sum_comm
    simp only [Rad, mul_sub, mul_neg, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [e1, e2]
    simp only [Finset.mul_sum]
  · have e1 : ∑ j ∈ range c, ∑ u ∈ s, f u * G u a b j 2 = ∑ u ∈ s, ∑ j ∈ range c, f u * G u a b j 2 :=
      Finset.sum_comm
    simp only [Rad, mul_neg, Finset.sum_neg_distrib]
    rw [e1]
    simp only [Finset.mul_sum]
  · simp [Rad]

theorem mem_CL {W : ℕ} {a b c : ℕ} {μ : Fin 3} (h : okLink W (a, b, c) μ) : ((a, b, c), μ) ∈ CL W := by
  simp only [CL, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  refine ⟨?_, h⟩
  unfold okLink at h
  fin_cases μ <;> simp only [stp] at h <;> omega

theorem mem_CP0 {W a b c : ℕ} (h1 : a + 1 ≤ W) (h2 : b + 1 ≤ W) (h3 : c ≤ W) : ((a, b, c), (0 : Fin 3)) ∈ CP W := by
  simp only [CP, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  exact ⟨⟨by omega, by omega, by omega⟩, h1, h2, h3⟩

theorem mem_CP1 {W a b c : ℕ} (h1 : a + 1 ≤ W) (h2 : b ≤ W) (h3 : c + 1 ≤ W) : ((a, b, c), (1 : Fin 3)) ∈ CP W := by
  simp only [CP, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  exact ⟨⟨by omega, by omega, by omega⟩, h1, h2, h3⟩

theorem mem_CP2 {W a b c : ℕ} (h1 : a ≤ W) (h2 : b + 1 ≤ W) (h3 : c + 1 ≤ W) : ((a, b, c), (2 : Fin 3)) ∈ CP W := by
  simp only [CP, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  exact ⟨⟨by omega, by omega, by omega⟩, h1, h2, h3⟩

theorem Rad_support (W : ℕ) (F F' : RF) (hF : ∀ u ∈ CP W, ev F u = ev F' u) :
    ∀ e ∈ CL W, ev (Rad F) e = ev (Rad F') e := by
  rintro ⟨⟨a, b, c⟩, μ⟩ he
  have hok : okLink W (a, b, c) μ := by
    simp only [CL, Finset.mem_filter] at he; exact he.2
  unfold okLink at hok
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp
  rcases hμ with rfl | rfl | rfl
  · simp only [stp] at hok
    obtain ⟨ha, hb, hc⟩ := hok
    unfold ev; simp only [Rad]
    have h1 : ∀ j ∈ range c, F a b j 1 = F' a b j 1 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have := hF ((a, b, j), 1) (mem_CP1 (by omega) (by omega) (by omega))
      exact this
    have h2 : ∀ j ∈ range b, F a j 0 0 = F' a j 0 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have := hF ((a, j, 0), 0) (mem_CP0 (by omega) (by omega) (by omega))
      exact this
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  · simp only [stp] at hok
    obtain ⟨ha, hb, hc⟩ := hok
    unfold ev; simp only [Rad]
    have h1 : ∀ j ∈ range c, F a b j 2 = F' a b j 2 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have := hF ((a, b, j), 2) (mem_CP2 (by omega) (by omega) (by omega))
      exact this
    rw [Finset.sum_congr rfl h1]
  · simp [ev, Rad]

end
end Cube7
end Lat3
end UVLean
