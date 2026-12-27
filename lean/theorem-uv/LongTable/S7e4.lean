/- Section 7, job E (part 4): the transverse/longitudinal split on `ℂ³` and the high-frequency inequality.  No `sorry`. -/
import LongTable.S7e3

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

theorem real_ineq (K1 K' a b : ℝ) (h1 : 1 ≤ K1) (h2 : 1 ≤ K') (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ 2 + b ^ 2) / (2 * K1) ≤ a ^ 2 / K1 - 2 * K' * (a * b) - K' * b ^ 2 + 7 * K1 * K' ^ 2 * b ^ 2 := by
  have hK : 0 < K1 := by linarith
  set u := K1⁻¹ with hu
  have hku : K1 * u = 1 := mul_inv_cancel₀ hK.ne'
  have hu0 : 0 < u := inv_pos.2 hK
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ h1
  have e1 : a ^ 2 / K1 = a ^ 2 * u := by rw [hu]; ring
  have e2 : (a ^ 2 + b ^ 2) / (2 * K1) = (a ^ 2 + b ^ 2) * u / 2 := by rw [hu]; field_simp
  rw [e1, e2]
  have key : 0 ≤ K1 * (a * u - 2 * K' * b) ^ 2 := mul_nonneg hK.le (sq_nonneg _)
  have key2 : K1 * (a * u - 2 * K' * b) ^ 2 = a ^ 2 * u - 4 * K' * (a * b) + 4 * K1 * K' ^ 2 * b ^ 2 := by
    have : K1 * (a * u - 2 * K' * b) ^ 2 = a ^ 2 * u * (K1 * u) - 4 * K' * (a * b) * (K1 * u) + 4 * K1 * K' ^ 2 * b ^ 2 := by ring
    rw [this, hku]; ring
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have h3 : K' ≤ K1 * K' ^ 2 := by nlinarith
  have h4 : u ≤ K1 * K' ^ 2 := by nlinarith
  nlinarith [mul_nonneg hb2 (sub_nonneg.2 h3), mul_nonneg hb2 (sub_nonneg.2 h4), mul_nonneg hb2 hK.le]

/-- `Σ δ_i v_i` (no conjugation) -/
def dotv (δ v : V3) : ℂ := ∑ i, δ i * v i

/-- the longitudinal part -/
noncomputable def vL (δ v : V3) : V3 := fun i => (dotv δ v / (nsq δ : ℂ)) * conj (δ i)

theorem sum_delta_conj (δ : V3) : ∑ i, δ i * conj (δ i) = (nsq δ : ℂ) := by
  unfold nsq; push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.mul_conj']

theorem dotv_vL (δ v : V3) (hs : 0 < nsq δ) : dotv δ (vL δ v) = dotv δ v := by
  unfold dotv vL
  have : ∑ i, δ i * (dotv δ v / (nsq δ : ℂ) * conj (δ i)) = dotv δ v / (nsq δ : ℂ) * ∑ i, δ i * conj (δ i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
  unfold dotv at this ⊢
  rw [this, sum_delta_conj]
  have : (nsq δ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

theorem dotv_sub (δ x y : V3) : dotv δ (x - y) = dotv δ x - dotv δ y := by
  unfold dotv; simp [mul_sub, Finset.sum_sub_distrib]

theorem nsq_vL (δ v : V3) (hs : 0 < nsq δ) : nsq (vL δ v) = ‖dotv δ v‖ ^ 2 / nsq δ := by
  unfold nsq vL
  have : ∀ i, ‖dotv δ v / (nsq δ : ℂ) * conj (δ i)‖ ^ 2 = ‖dotv δ v‖ ^ 2 / (nsq δ) ^ 2 * ‖δ i‖ ^ 2 := by
    intro i
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by exact hs), Complex.norm_conj]
    ring
  simp only [this]
  rw [← Finset.mul_sum]
  have h : ∑ i, ‖δ i‖ ^ 2 = nsq δ := rfl
  rw [h]; field_simp

theorem nsq_split (δ v : V3) (hs : 0 < nsq δ) :
    nsq v = nsq (v - vL δ v) + nsq (vL δ v) := by
  set x := v - vL δ v with hx
  set y := vL δ v with hy
  have hv : v = x + y := by rw [hx]; abel
  have hxy : dotv δ x = 0 := by rw [hx, dotv_sub, dotv_vL δ v hs]; ring
  have hcross : ∑ i, conj (x i) * y i = 0 := by
    have h0 : ∑ i, conj (δ i) * conj (x i) = 0 := by
      have : conj (dotv δ x) = ∑ i, conj (δ i) * conj (x i) := by simp [dotv, map_sum]
      rw [← this, hxy]; simp
    have : ∑ i, conj (x i) * y i = (dotv δ v / (nsq δ : ℂ)) * ∑ i, conj (δ i) * conj (x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hy]; unfold vL; ring
    rw [this, h0]; simp
  have hn : ∀ i, ‖x i + y i‖ ^ 2 = ‖x i‖ ^ 2 + ‖y i‖ ^ 2 + 2 * (conj (x i) * y i).re := by
    intro i
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add]
    simp [mul_comm]
  have : nsq v = ∑ i, ‖x i + y i‖ ^ 2 := by rw [hv]; rfl
  rw [this]
  simp only [hn, Finset.sum_add_distrib]
  have h0 : ∑ i, 2 * (conj (x i) * y i).re = 0 := by
    rw [← Finset.mul_sum, ← Complex.re_sum, hcross]; simp
  rw [h0]; unfold nsq; ring

theorem bil_add_self (A : Fin 3 → Fin 3 → ℂ) (x y : V3) :
    bil A (x + y) (x + y) = bil A x x + bil A x y + bil A y x + bil A y y := by
  unfold bil
  simp only [Pi.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- the high-frequency inequality -/
theorem high_ineq (A : Fin 3 → Fin 3 → ℂ) (K1 K' C : ℝ) (h1 : 1 ≤ K1) (h2 : 1 ≤ K') (δ : V3)
    (hs : 0 < nsq δ) (hC : 7 * K1 * K' ^ 2 ≤ C * nsq δ)
    (hT : ∀ w, dotv δ w = 0 → nsq w / K1 ≤ (bil A w w).re)
    (hB : ∀ x y, ‖bil A x y‖ ≤ K' * Real.sqrt (nsq x) * Real.sqrt (nsq y)) (v : V3) :
    nsq v / (2 * K1) ≤ (bil A v v).re + C * ‖dotv δ v‖ ^ 2 := by
  set x := v - vL δ v with hx
  set y := vL δ v with hy
  have hv : v = x + y := by rw [hx]; abel
  have hxy : dotv δ x = 0 := by rw [hx, dotv_sub, dotv_vL δ v hs]; ring
  have hsplit := nsq_split δ v hs
  rw [← hx, ← hy] at hsplit
  set a := Real.sqrt (nsq x) with ha
  set b := Real.sqrt (nsq y) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg _)
  have hb2 : b ^ 2 = nsq y := Real.sq_sqrt (nsq_nonneg _)
  have hxx := hT x hxy
  have e1 := hB x y
  have e2 := hB y x
  have e3 := hB y y
  have hre : (bil A v v).re ≥ (bil A x x).re - ‖bil A x y‖ - ‖bil A y x‖ - ‖bil A y y‖ := by
    rw [hv, bil_add_self]
    simp only [Complex.add_re]
    have := Complex.abs_re_le_norm (bil A x y)
    have := Complex.abs_re_le_norm (bil A y x)
    have := Complex.abs_re_le_norm (bil A y y)
    have := neg_abs_le (bil A x y).re
    have := neg_abs_le (bil A y x).re
    have := neg_abs_le (bil A y y).re
    linarith
  have hdot : ‖dotv δ v‖ ^ 2 = nsq δ * b ^ 2 := by
    rw [hb2, hy, nsq_vL δ v hs]; field_simp
  have hCb : 7 * K1 * K' ^ 2 * b ^ 2 ≤ C * ‖dotv δ v‖ ^ 2 := by
    rw [hdot]
    have := mul_le_mul_of_nonneg_right hC (sq_nonneg b)
    linarith
  have hr := real_ineq K1 K' a b h1 h2 ha0 hb0
  rw [hsplit, ← ha2, ← hb2]
  rw [← ha2] at hxx
  have hK' : 0 ≤ K' := by linarith
  nlinarith [mul_nonneg hK' (mul_nonneg ha0 hb0), mul_nonneg hK' (mul_nonneg hb0 hb0)]

end SymE
end Lat3
end UVLean
