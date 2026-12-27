/- Section 7, job F (part 22): the single-link bound `|H_{ij}(d)| ≤ 32 ε`.  No `sorry`. -/
import LongTable.S7f21

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- the bilinear form on the torus -/
noncomputable def Fm {M : ℕ} [NeZero M] (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ)
    (x y : SymE.TZ M → Fin 3 → ℝ) : ℝ :=
  ∑ z, ∑ I, ∑ J, ∑ d ∈ Bx R, H I J d * x z I * y (SymE.shZ d z) J

theorem Fm_add_left {M : ℕ} [NeZero M] (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (x x' y : SymE.TZ M → Fin 3 → ℝ) :
    Fm H R (x + x') y = Fm H R x y + Fm H R x' y := by
  unfold Fm
  simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem Fm_add_right {M : ℕ} [NeZero M] (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (x y y' : SymE.TZ M → Fin 3 → ℝ) :
    Fm H R x (y + y') = Fm H R x y + Fm H R x y' := by
  unfold Fm
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem Fm_smul_left {M : ℕ} [NeZero M] (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (c : ℝ) (x y : SymE.TZ M → Fin 3 → ℝ) :
    Fm H R (c • x) y = c * Fm H R x y := by
  unfold Fm
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun I _ =>
    Finset.sum_congr rfl (fun J _ => Finset.sum_congr rfl (fun d _ => ?_))))
  ring

theorem Fm_smul_right {M : ℕ} [NeZero M] (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (c : ℝ) (x y : SymE.TZ M → Fin 3 → ℝ) :
    Fm H R x (c • y) = c * Fm H R x y := by
  unfold Fm
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun I _ =>
    Finset.sum_congr rfl (fun J _ => Finset.sum_congr rfl (fun d _ => ?_))))
  ring

/-- a single link -/
def e1 {M : ℕ} (u : SymE.TZ M) (i : Fin 3) : SymE.TZ M → Fin 3 → ℝ :=
  fun z J => if z = u ∧ J = i then 1 else 0

theorem e1_sq_sum {M : ℕ} [NeZero M] (u : SymE.TZ M) (i : Fin 3) :
    ∑ z, ∑ J, (e1 u i z J) ^ 2 = 1 := by
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single i]
    · simp [e1]
    · intro J _ hJ; simp [e1, hJ]
    · simp
  · intro z _ hz; apply Finset.sum_eq_zero; intro J _; simp [e1, hz]
  · simp

theorem Fm_pair {M : ℕ} [NeZero M] (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (u v : SymE.TZ M)
    (i j : Fin 3) (d0 : ZP) (hd0 : d0 ∈ Bx R) (hv : SymE.shZ d0 u = v)
    (hinj : ∀ d ∈ Bx R, SymE.shZ d u = v → d = d0) :
    Fm H R (e1 u i) (e1 v j) = H i j d0 := by
  unfold Fm
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single d0 _ (fun h => absurd hd0 h)]
        · simp [e1, hv]
        · intro d hd hne
          have : ¬ SymE.shZ d u = v := fun h => hne (hinj d hd h)
          simp [e1, this]
      · intro J _ hJ; apply Finset.sum_eq_zero; intro d _; simp [e1, hJ]
      · simp
    · intro I _ hI; apply Finset.sum_eq_zero; intro J _; apply Finset.sum_eq_zero; intro d _
      simp [e1, hI]
    · simp
  · intro z _ hz
    apply Finset.sum_eq_zero; intro I _; apply Finset.sum_eq_zero; intro J _
    apply Finset.sum_eq_zero; intro d _; simp [e1, hz]
  · simp

end SymF
end Lat3
end UVLean
