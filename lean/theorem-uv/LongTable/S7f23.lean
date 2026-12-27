/- Section 7, job F (part 23): `|H_{ij}(d)| ≤ 32 ε`.  No `sorry`. -/
import LongTable.S7f22

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem H_bound (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (M₀ : ℕ)
    (hsym : ∀ i j d, H i j d = H j i (-d)) (hyp : TorusB H R ε M₀) (i j : Fin 3) (d : ZP)
    (hd : d ∈ Bx R) : |H i j d| ≤ 32 * ε := by
  set M : ℕ := max M₀ (2 * R + 1) with hMdef
  haveI : NeZero M := ⟨by omega⟩
  have hM0 : M₀ ≤ M := le_max_left _ _
  have hM1 : 2 * R + 1 ≤ M := le_max_right _ _
  have hnd : -d ∈ Bx R := by
    rw [mem_Bx] at hd ⊢; intro k; have := hd k; simp only [Pi.neg_apply]; omega
  set u : SymE.TZ M := 0 with hu
  set v : SymE.TZ M := SymE.shZ d 0 with hv
  have hinj1 : ∀ d' ∈ Bx R, SymE.shZ d' u = v → d' = d :=
    fun d' hd' h => shZ_inj_aux M R hM1 d d' hd hd' h
  have hv0 : SymE.shZ (-d) v = u := by
    rw [hv, shZ_add]; funext l; simp [SymE.shZ, hu]
  have hinj2 : ∀ d' ∈ Bx R, SymE.shZ d' v = u → d' = -d := by
    intro d' hd' h
    have h' : SymE.shZ d' (0 : SymE.TZ M) = SymE.shZ (-d) 0 := by
      funext l
      have := congrFun h l
      simp only [hv, SymE.shZ, hu, Pi.zero_apply, zero_add] at this ⊢
      simp only [Pi.neg_apply]
      push_cast
      linear_combination this
    exact shZ_inj_aux M R hM1 (-d) d' hnd hd' h'
  set a := e1 u i with ha
  set b := e1 v j with hb
  have Fab : Fm H R a b = H i j d := Fm_pair H R u v i j d hd rfl hinj1
  have Fba : Fm H R b a = H j i (-d) := Fm_pair H R v u j i (-d) hnd hv0 hinj2
  have hf : ∀ σ : ℝ, Fm H R (a + σ • b) (a + σ • b) =
      Fm H R a a + σ * Fm H R a b + σ * Fm H R b a + σ ^ 2 * Fm H R b b := by
    intro σ
    simp only [Fm_add_left, Fm_add_right, Fm_smul_left, Fm_smul_right]
    ring
  have hnorm : ∀ σ : ℝ, σ ^ 2 = 1 → ∑ z, ∑ J, ((a + σ • b) z J) ^ 2 ≤ 4 := by
    intro σ hσ
    have h1 : ∀ z J, ((a + σ • b) z J) ^ 2 ≤ 2 * (a z J) ^ 2 + 2 * (b z J) ^ 2 := by
      intro z J
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (a z J - σ * b z J), hσ, sq_nonneg (b z J)]
    calc ∑ z, ∑ J, ((a + σ • b) z J) ^ 2 ≤ ∑ z, ∑ J, (2 * (a z J) ^ 2 + 2 * (b z J) ^ 2) :=
          Finset.sum_le_sum (fun z _ => Finset.sum_le_sum (fun J _ => h1 z J))
      _ = 2 * ∑ z, ∑ J, (a z J) ^ 2 + 2 * ∑ z, ∑ J, (b z J) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 := by rw [ha, hb, e1_sq_sum, e1_sq_sum]; norm_num
  have hbd : ∀ σ : ℝ, σ ^ 2 = 1 → |Fm H R (a + σ • b) (a + σ • b)| ≤ 64 * ε := by
    intro σ hσ
    have h1 := hyp M hM0 (a + σ • b)
    have h2 := curl_sq_le (a + σ • b)
    have h3 := hnorm σ hσ
    calc |Fm H R (a + σ • b) (a + σ • b)| ≤ ε * ∑ z, ∑ I, (SymE.curlM (a + σ • b) z I) ^ 2 := h1
      _ ≤ ε * (16 * ∑ z, ∑ J, ((a + σ • b) z J) ^ 2) := mul_le_mul_of_nonneg_left h2 hε
      _ ≤ ε * (16 * 4) := mul_le_mul_of_nonneg_left (by linarith) hε
      _ = 64 * ε := by ring
  have e1' := hbd 1 (by norm_num)
  have e2' := hbd (-1) (by norm_num)
  rw [hf, Fab, Fba, ← hsym i j d] at e1' e2'
  have := abs_le.mp e1'
  have := abs_le.mp e2'
  rw [abs_le]
  constructor <;> nlinarith

end SymF
end Lat3
end UVLean
