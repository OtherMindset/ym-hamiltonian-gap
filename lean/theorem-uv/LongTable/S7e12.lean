/- Section 7, job E (part 12): the symbol inequality from the torus hypothesis, for all real `k`.  No `sorry`. -/
import LongTable.S7e11

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

theorem curlM_re (M : ℕ) [NeZero M] (p : Fin 3 → ℤ) (a : V3) (z : TZ M) (i : Fin 3) :
    curlM (fun z j => (a j * psi M p z).re) z i
      = (cross (dl (kk M p)) a i * psi M p z).re := by
  have := congrArg Complex.re (curl_wave M p a z i)
  rw [← this]
  simp [curlM, Complex.sub_re]

theorem curlM_im (M : ℕ) [NeZero M] (p : Fin 3 → ℤ) (a : V3) (z : TZ M) (i : Fin 3) :
    curlM (fun z j => (a j * psi M p z).im) z i
      = (cross (dl (kk M p)) a i * psi M p z).im := by
  have := congrArg Complex.im (curl_wave M p a z i)
  rw [← this]
  simp [curlM, Complex.sub_im]

theorem re_mul_add_im_mul (x y : ℂ) : x.re * y.re + x.im * y.im = (conj x * y).re := by
  simp [Complex.mul_re]

theorem planewave_ineq (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K1 : ℝ) (M₀ : ℕ)
    (hyp : TorusHyp m₀ R K1 M₀) (M : ℕ) [NeZero M] (hM : M₀ ≤ M) (p : Fin 3 → ℤ) (a : V3) :
    nsq (cross (dl (kk M p)) a) / K1 ≤
      (bil (mhat m₀ R (kk M p)) (cross (dl (kk M p)) a) (cross (dl (kk M p)) a)).re := by
  set W := cross (dl (kk M p)) a with hW
  have h1 := hyp M hM (fun z j => (a j * psi M p z).re)
  have h2 := hyp M hM (fun z j => (a j * psi M p z).im)
  simp only [curlM_re, curlM_im, ← hW] at h1 h2
  set c : ℝ := (Fintype.card (TZ M) : ℝ) with hc
  have hcpos : 0 < c := by
    rw [hc]; exact_mod_cast Fintype.card_pos
  -- left side
  have hL : ∀ z : TZ M, ∑ I, ((W I * psi M p z).re) ^ 2 + ∑ I, ((W I * psi M p z).im) ^ 2 = nsq W := by
    intro z
    rw [← Finset.sum_add_distrib]
    unfold nsq
    refine Finset.sum_congr rfl (fun I _ => ?_)
    have := Complex.sq_norm (W I * psi M p z)
    rw [norm_mul, psi_norm, mul_one, Complex.normSq_apply] at this
    nlinarith [this]
  have hR : ∀ z : TZ M, ∑ I, ∑ J, ∑ d ∈ Bx R, m₀ I J d * ((W I * psi M p z).re) * ((W J * psi M p (shZ d z)).re)
      + ∑ I, ∑ J, ∑ d ∈ Bx R, m₀ I J d * ((W I * psi M p z).im) * ((W J * psi M p (shZ d z)).im)
      = (bil (mhat m₀ R (kk M p)) W W).re := by
    intro z
    rw [← Finset.sum_add_distrib]
    have e : (bil (mhat m₀ R (kk M p)) W W).re
        = ∑ I, ∑ J, ∑ d ∈ Bx R, m₀ I J d * (conj (W I) * ex (ph (kk M p) d) * W J).re := by
      unfold bil mhat
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      have : conj (W I) * (↑(m₀ I J d) * ex (ph (kk M p) d)) * W J
          = ((m₀ I J d : ℝ) : ℂ) * (conj (W I) * ex (ph (kk M p) d) * W J) := by ring
      rw [this, Complex.re_ofReal_mul]
    rw [e]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hpsi : conj (psi M p z) * psi M p z = 1 := by
      rw [Complex.conj_mul', psi_norm]; simp
    have key : ((W I * psi M p z).re) * ((W J * psi M p (shZ d z)).re)
        + ((W I * psi M p z).im) * ((W J * psi M p (shZ d z)).im)
        = (conj (W I) * ex (ph (kk M p) d) * W J).re := by
      rw [re_mul_add_im_mul, psi_shift, map_mul]
      congr 1
      have : conj (W I) * (conj (psi M p z)) * (W J * (psi M p z * ex (ph (kk M p) d)))
          = conj (W I) * ex (ph (kk M p) d) * W J * (conj (psi M p z) * psi M p z) := by ring
      rw [this, hpsi, mul_one]
    calc m₀ I J d * (W I * psi M p z).re * (W J * psi M p (shZ d z)).re
          + m₀ I J d * (W I * psi M p z).im * (W J * psi M p (shZ d z)).im
        = m₀ I J d * (((W I * psi M p z).re) * ((W J * psi M p (shZ d z)).re)
        + ((W I * psi M p z).im) * ((W J * psi M p (shZ d z)).im)) := by ring
      _ = _ := by rw [key]
  have hsum1 : ∑ z : TZ M, ∑ I, ∑ J, ∑ d ∈ Bx R, m₀ I J d * ((W I * psi M p z).re) * ((W J * psi M p (shZ d z)).re)
      + ∑ z : TZ M, ∑ I, ∑ J, ∑ d ∈ Bx R, m₀ I J d * ((W I * psi M p z).im) * ((W J * psi M p (shZ d z)).im)
      = c * (bil (mhat m₀ R (kk M p)) W W).re := by
    rw [← Finset.sum_add_distrib]
    simp only [hR]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hc]
  have hsum2 : ∑ z : TZ M, ∑ I, ((W I * psi M p z).re) ^ 2 + ∑ z : TZ M, ∑ I, ((W I * psi M p z).im) ^ 2
      = c * nsq W := by
    rw [← Finset.sum_add_distrib]
    simp only [hL]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hc]
  have hfin : K1⁻¹ * (c * nsq W) ≤ c * (bil (mhat m₀ R (kk M p)) W W).re := by
    rw [← hsum1, ← hsum2, mul_add]
    exact add_le_add h1 h2
  have : c * (nsq W / K1) ≤ c * (bil (mhat m₀ R (kk M p)) W W).re := by
    calc c * (nsq W / K1) = K1⁻¹ * (c * nsq W) := by ring
      _ ≤ _ := hfin
  exact le_of_mul_le_mul_left this hcpos

end SymE
end Lat3
end UVLean
