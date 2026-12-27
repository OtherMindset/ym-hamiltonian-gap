/- Section 7, job F (part 15): the plane-wave bound from the absolute-value torus hypothesis.
   No `sorry`. -/
import LongTable.S7f14
import LongTable.S7e12

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- the hypothesis of Lemma 7.3 (b) on tori -/
def TorusB (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (ε : ℝ) (M₀ : ℕ) : Prop :=
  ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ A : SymE.TZ M → Fin 3 → ℝ,
    |∑ z, ∑ I, ∑ J, ∑ d ∈ Bx R, H I J d * A z I * A (SymE.shZ d z) J| ≤
      ε * ∑ z, ∑ I, (SymE.curlM A z I) ^ 2

theorem planewave_abs (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (ε : ℝ) (M₀ : ℕ)
    (hyp : TorusB H R ε M₀) (M : ℕ) [NeZero M] (hM : M₀ ≤ M) (p : Fin 3 → ℤ) (a : SymE.V3) :
    |(SymE.bil (SymE.mhat H R (SymE.kk M p)) a a).re| ≤
      ε * SymE.nsq (SymE.cross (SymE.dl (SymE.kk M p)) a) := by
  set W := SymE.cross (SymE.dl (SymE.kk M p)) a with hW
  have h1 := hyp M hM (fun z j => (a j * SymE.psi M p z).re)
  have h2 := hyp M hM (fun z j => (a j * SymE.psi M p z).im)
  simp only [SymE.curlM_re, SymE.curlM_im, ← hW] at h1 h2
  set c : ℝ := (Fintype.card (SymE.TZ M) : ℝ) with hc
  have hL : ∀ z : SymE.TZ M, ∑ I, ((W I * SymE.psi M p z).re) ^ 2
      + ∑ I, ((W I * SymE.psi M p z).im) ^ 2 = SymE.nsq W := by
    intro z
    rw [← Finset.sum_add_distrib]
    unfold SymE.nsq
    refine Finset.sum_congr rfl (fun I _ => ?_)
    have := Complex.sq_norm (W I * SymE.psi M p z)
    rw [norm_mul, SymE.psi_norm, mul_one, Complex.normSq_apply] at this
    nlinarith [this]
  have hR : ∀ z : SymE.TZ M, ∑ I, ∑ J, ∑ d ∈ Bx R, H I J d * ((a I * SymE.psi M p z).re)
        * ((a J * SymE.psi M p (SymE.shZ d z)).re)
      + ∑ I, ∑ J, ∑ d ∈ Bx R, H I J d * ((a I * SymE.psi M p z).im)
        * ((a J * SymE.psi M p (SymE.shZ d z)).im)
      = (SymE.bil (SymE.mhat H R (SymE.kk M p)) a a).re := by
    intro z
    rw [← Finset.sum_add_distrib]
    have e : (SymE.bil (SymE.mhat H R (SymE.kk M p)) a a).re
        = ∑ I, ∑ J, ∑ d ∈ Bx R, H I J d * (conj (a I) * SymE.ex (SymE.ph (SymE.kk M p) d) * a J).re := by
      unfold SymE.bil SymE.mhat
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      have : conj (a I) * (↑(H I J d) * SymE.ex (SymE.ph (SymE.kk M p) d)) * a J
          = ((H I J d : ℝ) : ℂ) * (conj (a I) * SymE.ex (SymE.ph (SymE.kk M p) d) * a J) := by ring
      rw [this, Complex.re_ofReal_mul]
    rw [e]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hpsi : conj (SymE.psi M p z) * SymE.psi M p z = 1 := by
      rw [Complex.conj_mul', SymE.psi_norm]; simp
    have key : ((a I * SymE.psi M p z).re) * ((a J * SymE.psi M p (SymE.shZ d z)).re)
        + ((a I * SymE.psi M p z).im) * ((a J * SymE.psi M p (SymE.shZ d z)).im)
        = (conj (a I) * SymE.ex (SymE.ph (SymE.kk M p) d) * a J).re := by
      rw [SymE.re_mul_add_im_mul, SymE.psi_shift, map_mul]
      congr 1
      have : conj (a I) * (conj (SymE.psi M p z)) * (a J * (SymE.psi M p z
            * SymE.ex (SymE.ph (SymE.kk M p) d)))
          = conj (a I) * SymE.ex (SymE.ph (SymE.kk M p) d) * a J
            * (conj (SymE.psi M p z) * SymE.psi M p z) := by ring
      rw [this, hpsi, mul_one]
    calc H I J d * (a I * SymE.psi M p z).re * (a J * SymE.psi M p (SymE.shZ d z)).re
          + H I J d * (a I * SymE.psi M p z).im * (a J * SymE.psi M p (SymE.shZ d z)).im
        = H I J d * (((a I * SymE.psi M p z).re) * ((a J * SymE.psi M p (SymE.shZ d z)).re)
        + ((a I * SymE.psi M p z).im) * ((a J * SymE.psi M p (SymE.shZ d z)).im)) := by ring
      _ = _ := by rw [key]
  have hsum1 : ∑ z : SymE.TZ M, ∑ I, ∑ J, ∑ d ∈ Bx R, H I J d * ((a I * SymE.psi M p z).re)
        * ((a J * SymE.psi M p (SymE.shZ d z)).re)
      + ∑ z : SymE.TZ M, ∑ I, ∑ J, ∑ d ∈ Bx R, H I J d * ((a I * SymE.psi M p z).im)
        * ((a J * SymE.psi M p (SymE.shZ d z)).im)
      = c * (SymE.bil (SymE.mhat H R (SymE.kk M p)) a a).re := by
    rw [← Finset.sum_add_distrib]
    simp only [hR]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hc]
  have hsum2 : ∑ z : SymE.TZ M, ∑ I, ((W I * SymE.psi M p z).re) ^ 2
      + ∑ z : SymE.TZ M, ∑ I, ((W I * SymE.psi M p z).im) ^ 2 = c * SymE.nsq W := by
    rw [← Finset.sum_add_distrib]
    simp only [hL]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hc]
  have hcpos : 0 < c := by
    rw [hc]; exact_mod_cast Fintype.card_pos
  have h12 : |c * (SymE.bil (SymE.mhat H R (SymE.kk M p)) a a).re| ≤ ε * (c * SymE.nsq W) := by
    rw [← hsum1, ← hsum2, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [abs_mul, abs_of_pos hcpos] at h12
  have : c * |(SymE.bil (SymE.mhat H R (SymE.kk M p)) a a).re| ≤ c * (ε * SymE.nsq W) := by
    calc _ ≤ _ := h12
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hcpos

end SymF
end Lat3
end UVLean
