/- Section 7, job E (part 22): Lemma 7.2.  No `sorry`. -/
import LongTable.S7e21
import LongTable.S7d2

open Finset UVLean.Lat3.Cube7 ComplexConjugate Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

theorem ddk_zero_of_not_mem (R : ℕ) (hR : 1 ≤ R) (I J : Fin 3) (d : ZP) (hd : d ∉ Bx R) : ddk I J d = 0 := by
  by_contra h
  rcases ddk_support I J d h with h | h | h | h
  · exact hd (h ▸ diff_ev_mem_Bx R hR I J)
  · exact hd (h ▸ neg_ev_mem_Bx R hR I)
  · exact hd (h ▸ ev_mem_Bx R hR J)
  · exact hd (h ▸ zero_mem_Bx R)

theorem mt_zero (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (C : ℝ)
    (hr : ∀ I J d, d ∉ Bx R → m₀ I J d = 0) (I J : Fin 3) (d : ZP) (hd : d ∉ Bx (R + 1)) :
    mt m₀ C I J d = 0 := by
  have hsub : Bx R ⊆ Bx (R + 1) := by
    intro d hd
    rw [mem_Bx] at *
    intro k; have := hd k; push_cast; omega
  unfold mt
  rw [hr I J d (fun h => hd (hsub h)), ddk_zero_of_not_mem (R + 1) (by omega) I J d hd]
  ring

/-- **Lemma 7.2.** -/
theorem lemma72 (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K1 K' : ℝ) (h1 : 1 ≤ K1) (h2 : 1 ≤ K')
    (hsymm : ∀ I J d, m₀ I J d = m₀ J I (-d))
    (hK : ∀ I, ∑ J, ∑ d ∈ Bx R, (1 + (n1 d : ℝ)) * |m₀ I J d| ≤ K')
    (hr : ∀ I J d, R < supNorm d → m₀ I J d = 0)
    (M₀ : ℕ) (hyp : TorusHyp m₀ R K1 M₀) :
    (∀ φ : ZP × Fin 3 →₀ ℝ,
      (2 * K1)⁻¹ * sqNorm φ ≤ kernelForm (mt m₀ (Cp K1 K')) φ ∧
      kernelForm (mt m₀ (Cp K1 K')) φ ≤ (K' + 12 * Cp K1 K') * sqNorm φ) ∧
    KernelOK (max (2 * K1) (K' + 12 * Cp K1 K')) (R + 1) (mt m₀ (Cp K1 K')) := by
  have hr' : ∀ I J d, d ∉ Bx R → m₀ I J d = 0 := by
    intro I J d hd
    exact hr I J d (by
      by_contra hcon
      exact hd (Cov.bx_of_supNorm R d (not_lt.1 hcon)))
  have hrt : ∀ I J d, d ∉ Bx (R + 1) → mt m₀ (Cp K1 K') I J d = 0 :=
    fun I J d hd => mt_zero m₀ R _ hr' I J d hd
  have hT0 := hT0_of_hyp m₀ R K1 M₀ hyp
  have hCp : 0 ≤ Cp K1 K' := by unfold Cp; positivity
  have hmain : ∀ φ : ZP × Fin 3 →₀ ℝ,
      (2 * K1)⁻¹ * sqNorm φ ≤ kernelForm (mt m₀ (Cp K1 K')) φ ∧
      kernelForm (mt m₀ (Cp K1 K')) φ ≤ (K' + 12 * Cp K1 K') * sqNorm φ := by
    intro φ
    set B : ℕ := φ.support.sup (fun u => supNorm u.1) with hBdef
    have hB : ∀ u ∈ φ.support, u.1 ∈ Bx B := by
      intro u hu
      exact Cov.bx_of_supNorm B u.1 (Finset.le_sup (f := fun u : ZP × Fin 3 => supNorm u.1) hu)
    set M : ℕ := 2 * B + (R + 1) + 1 with hMdef
    haveI : NeZero M := ⟨by omega⟩
    have hM : 2 * B + (R + 1) < M := by omega
    have hM0 : 2 * B + 0 < M := by omega
    have hbd := torus_bounds m₀ R K1 K' h1 h2 hsymm hK hr' hT0 M (fM M B φ)
    have hTF := TF_fM M B (R + 1) hM (mt m₀ (Cp K1 K')) φ hB
    have hkf := kernelForm_box (mt m₀ (Cp K1 K')) (R + 1) B hrt φ hB
    have hsq := sq_torus M B φ hB hM0
    rw [hTF, ← hkf, hsq] at hbd
    refine ⟨?_, hbd.2⟩
    rw [inv_mul_eq_div]
    exact hbd.1
  refine ⟨hmain, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by linarith) (le_max_left _ _)
  · refine Set.Finite.subset (s := ((Finset.univ ×ˢ Finset.univ ×ˢ Bx (R + 1) : Finset (Fin 3 × Fin 3 × ZP)) :
      Set (Fin 3 × Fin 3 × ZP))) (Finset.finite_toSet _) ?_
    intro x hx
    simp only [Function.mem_support] at hx
    simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and, Finset.mem_coe]
    by_contra hnot
    exact hx (hrt _ _ _ hnot)
  · intro I J d hd
    apply hrt
    intro hmem
    have := Cov.supNorm_of_bx _ _ hmem
    omega
  · intro I J d
    unfold mt
    rw [hsymm I J d, ddk_symm I J d]
  · intro φ
    obtain ⟨hl, hu⟩ := hmain φ
    have hsq0 : 0 ≤ sqNorm φ := Finsupp.sum_nonneg (fun _ _ => sq_nonneg _) |> fun h => h
    constructor
    · refine le_trans ?_ hl
      refine mul_le_mul_of_nonneg_right ?_ hsq0
      refine inv_anti₀ (by linarith) (le_max_left _ _)
    · refine hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsq0)

end SymE
end Lat3
end UVLean
