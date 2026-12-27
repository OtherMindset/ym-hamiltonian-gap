/- Section 7, job D (part 6): averaging over all translates of the cube.  No `sorry`. -/
import LongTable.S7d5

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cov

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem swap5 {n : Tor} [∀ i, NeZero (n i)] (B : Finset ZP) (F : Site n → Site n → Fin 3 → Fin 3 → ZP → ℝ) :
    ∑ x : Site n, ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ B, F x z I J d =
      ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ B, ∑ x : Site n, F x z I J d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [Finset.sum_comm]

theorem sum_sq_restr (n : Tor) [∀ i, NeZero (n i)] (W : ℕ) (hn : ∀ i, W ≤ n i)
    (φ : Site n → Fin 3 → V) :
    ∑ x : Site n, sq (restr n W x φ) = (W : ℝ) ^ 3 * sq φ := by
  classical
  have e : ∀ x : Site n, sq (restr n W x φ) =
      ∑ z : Site n, (if inQ n W x z then ∑ I : Fin 3, ‖φ z I‖ ^ 2 else 0) := by
    intro x
    unfold sq
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases h : inQ n W x z
    · rw [if_pos h]; simp [restr_pos n W x φ z _ h]
    · rw [if_neg h]; simp [restr_zero n W x φ z _ h]
  simp only [e]
  rw [Finset.sum_comm]
  unfold sq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have := sum_Qx n W hn z (fun _ => ∑ I : Fin 3, ‖φ z I‖ ^ 2)
  have h2 : ∑ x : Site n, (if inQ n W x z then ∑ I : Fin 3, ‖φ z I‖ ^ 2 else 0) =
      ∑ x : Site n, (if inQ n W x z then (fun _ : Site n => ∑ I : Fin 3, ‖φ z I‖ ^ 2) x else 0) := rfl
  rw [h2, this]
  simp [Finset.sum_const, card_Bw]

theorem sum_qT_restr (n : Tor) [∀ i, NeZero (n i)] (R W : ℕ) (hn : ∀ i, W + R + 1 ≤ n i)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (T : Site n → ZP → V ≃ₗᵢ[ℝ] V) (φ : Site n → Fin 3 → V) :
    ∑ x : Site n, qT R m T (restr n W x φ) =
      ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
        m I J d * inner ℝ (φ z I) (T z d (φ (z + dsp n d) J)) *
          (((Bw W).filter fun y => y + d ∈ Bw W).card : ℝ) := by
  classical
  unfold qT
  have e : ∀ x z I J d, m I J d * inner ℝ (restr n W x φ z I) (T z d (restr n W x φ (z + dsp n d) J)) =
      m I J d * inner ℝ (φ z I) (T z d (φ (z + dsp n d) J)) *
        (if inQ n W x z ∧ inQ n W x (z + dsp n d) then (1 : ℝ) else 0) := by
    intro x z I J d
    by_cases h1 : inQ n W x z
    · by_cases h2 : inQ n W x (z + dsp n d)
      · rw [restr_pos n W x φ z I h1, restr_pos n W x φ _ J h2, if_pos ⟨h1, h2⟩, mul_one]
      · rw [restr_zero n W x φ _ J h2, if_neg (fun h => h2 h.2)]; simp
    · rw [restr_zero n W x φ z I h1, if_neg (fun h => h1 h.1)]; simp
  simp only [e]
  rw [swap5]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl
    (fun J _ => Finset.sum_congr rfl (fun d hd => ?_))))
  rw [← Finset.mul_sum, count_pair n W R hn z d hd]

end Cov
end Lat3
end UVLean
