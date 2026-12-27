/- Section 7, job F (part 17): the first moment of `H_01` vanishes.  No `sorry`. -/
import LongTable.S7f16

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem ph_p (M : ℕ) (d : ZP) :
    SymE.ph (SymE.kk M ![0, 0, 1]) d = (2 * Real.pi / M) * (d 2 : ℝ) := by
  simp [SymE.ph, SymE.kk, Fin.sum_univ_three]

/-- one torus: `|Σ H_01(d) sin(s d_2)| ≤ ε s²` -/
theorem S_bound (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (M₀ : ℕ)
    (hsym : ∀ i j d, H i j d = H j i (-d)) (hyp : TorusB H R ε M₀) (M : ℕ) [NeZero M]
    (hM : M₀ ≤ M) :
    |∑ d ∈ Bx R, H 0 1 d * Real.sin ((2 * Real.pi / M) * (d 2 : ℝ))| ≤ ε * (2 * Real.pi / M) ^ 2 := by
  set s : ℝ := 2 * Real.pi / M with hs
  have hp := fun σ (hσ : σ ^ 2 = 1) => planewave_abs H R ε M₀ hyp M hM ![0, 0, 1] (apol σ)
  have h1 := hp 1 (by norm_num)
  have h2 := hp (-1) (by norm_num)
  rw [bil_apol_re _ 1 (by norm_num), cross_apol_nsq M 1 (by norm_num)] at h1
  rw [bil_apol_re _ (-1) (by norm_num), cross_apol_nsq M (-1) (by norm_num)] at h2
  have hδ : ‖SymE.ex s - 1‖ ≤ s := by
    have := SymE.ex_sub_ex s 0
    have e0 : SymE.ex 0 = 1 := by unfold SymE.ex; simp
    rw [e0] at this
    have hs0 : 0 ≤ s := by
      rw [hs]; have := Real.pi_pos; positivity
    simpa [abs_of_nonneg hs0] using this
  have hδ2 : ‖SymE.ex s - 1‖ ^ 2 ≤ s ^ 2 := by
    have := norm_nonneg (SymE.ex s - 1)
    nlinarith
  set S := ∑ d ∈ Bx R, H 0 1 d * Real.sin (s * (d 2 : ℝ)) with hS
  have i01 : (SymE.mhat H R (SymE.kk M ![0, 0, 1]) 0 1).im = S := by
    rw [mhat_im]; refine Finset.sum_congr rfl (fun d _ => ?_); rw [ph_p]
  have i10 : (SymE.mhat H R (SymE.kk M ![0, 0, 1]) 1 0).im = -S := by
    rw [mhat_im, hS]
    have := SymE.sum_Bx_neg R (fun d => H 0 1 d * Real.sin (s * (d 2 : ℝ)))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [ph_p, hsym 1 0 d]
    simp [Real.sin_neg, hs]
  rw [i01, i10] at h1 h2
  have e1 := abs_le.mp h1
  have e2 := abs_le.mp h2
  rw [abs_le]
  have hεs : ε * (2 * ‖SymE.ex s - 1‖ ^ 2) ≤ ε * (2 * s ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hε; linarith
  constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, hεs]

theorem cube_bound (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (s : ℝ) :
    |∑ d ∈ Bx R, H 0 1 d * Real.sin (s * (d 2 : ℝ)) - s * ∑ d ∈ Bx R, (d 2 : ℝ) * H 0 1 d| ≤
      |s| ^ 3 * ((∑ d ∈ Bx R, |H 0 1 d|) * (R : ℝ) ^ 3 / 6) := by
  have e : ∑ d ∈ Bx R, H 0 1 d * Real.sin (s * (d 2 : ℝ)) - s * ∑ d ∈ Bx R, (d 2 : ℝ) * H 0 1 d
      = ∑ d ∈ Bx R, H 0 1 d * (Real.sin (s * (d 2 : ℝ)) - s * (d 2 : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_); ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : |s| ^ 3 * ((∑ d ∈ Bx R, |H 0 1 d|) * (R : ℝ) ^ 3 / 6)
      = ∑ d ∈ Bx R, |H 0 1 d| * (|s| ^ 3 * (R : ℝ) ^ 3 / 6) := by
    rw [← Finset.sum_mul]; ring
  rw [this]
  refine Finset.sum_le_sum (fun d hd => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h1 := SymE.abs_sin_sub_le (s * (d 2 : ℝ))
  have hd2 : |(d 2 : ℝ)| ≤ R := by
    have := (mem_Bx R d).mp hd 2
    rw [abs_le]
    obtain ⟨a1, a2⟩ := this
    constructor
    · exact_mod_cast a1
    · exact_mod_cast a2
  have h3 : |s * (d 2 : ℝ)| ^ 3 ≤ |s| ^ 3 * (R : ℝ) ^ 3 := by
    rw [abs_mul, mul_pow]
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd2 3) (by positivity)
  linarith

end SymF
end Lat3
end UVLean
