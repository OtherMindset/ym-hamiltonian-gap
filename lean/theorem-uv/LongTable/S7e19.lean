/- Section 7, job E (part 19): the kernel `m = m₀ + C' D*D` on the torus: lower and upper bounds.  No `sorry`. -/
import LongTable.S7e18

open Finset UVLean.Lat3.Cube7 ComplexConjugate Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

/-- the kernel `m₀ + C · D*D` -/
noncomputable def mt (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (C : ℝ) : Fin 3 → Fin 3 → ZP → ℝ :=
  fun I J d => m₀ I J d + C * ddk I J d

theorem mhat_mt (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (C : ℝ)
    (hr : ∀ I J d, d ∉ Bx R → m₀ I J d = 0) (k : Fin 3 → ℝ) (I J : Fin 3) :
    mhat (mt m₀ C) (R + 1) k I J = mhat m₀ R k I J + rk1 C (dl k) I J := by
  have h1 : mhat (mt m₀ C) (R + 1) k I J
      = mhat m₀ (R + 1) k I J + (C : ℂ) * mhat (fun I J d => ddk I J d) (R + 1) k I J := by
    unfold mhat mt
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    push_cast; ring
  have hsub : Bx R ⊆ Bx (R + 1) := by
    intro d hd
    rw [mem_Bx] at *
    intro k; have := hd k; push_cast; omega
  have h2 : mhat m₀ (R + 1) k I J = mhat m₀ R k I J := by
    unfold mhat
    symm
    refine Finset.sum_subset hsub (fun d _ hd => ?_)
    rw [hr I J d hd]; simp
  rw [h1, h2, mhat_ddk (R + 1) (by omega)]
  unfold rk1
  ring

theorem sum_sq_le (δ v : V3) : ‖dotv δ v‖ ^ 2 ≤ nsq δ * nsq v := by
  unfold dotv nsq
  calc ‖∑ i, δ i * v i‖ ^ 2 ≤ (∑ i, ‖δ i‖ * ‖v i‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
        rw [norm_mul]
    _ ≤ (∑ i, ‖δ i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem nsq_dl_le (k : Fin 3 → ℝ) : nsq (dl k) ≤ 12 := by
  unfold nsq dl
  have : ∀ l, ‖ex (k l) - 1‖ ^ 2 ≤ 4 := by
    intro l
    have h : ‖ex (k l) - 1‖ ≤ 2 := by
      calc ‖ex (k l) - 1‖ ≤ ‖ex (k l)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [ex_norm]; norm_num
    nlinarith [norm_nonneg (ex (k l) - 1)]
  calc ∑ l, ‖ex (k l) - 1‖ ^ 2 ≤ ∑ l : Fin 3, (4 : ℝ) := Finset.sum_le_sum (fun l _ => this l)
    _ = 12 := by simp; norm_num

theorem torus_bounds (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K1 K' : ℝ) (h1 : 1 ≤ K1) (h2 : 1 ≤ K')
    (hsymm : ∀ I J d, m₀ I J d = m₀ J I (-d))
    (hK : ∀ I, ∑ J, ∑ d ∈ Bx R, (1 + (n1 d : ℝ)) * |m₀ I J d| ≤ K')
    (hr : ∀ I J d, d ∉ Bx R → m₀ I J d = 0)
    (hT0 : ∀ (k : Fin 3 → ℝ) (w : V3), 0 < nsq (dl k) → dotv (dl k) w = 0 →
      nsq w / K1 ≤ (bil (mhat m₀ R k) w w).re)
    (M : ℕ) [NeZero M] (F : TZ M → Fin 3 → ℝ) :
    (∑ z, ∑ I, (F z I) ^ 2) / (2 * K1) ≤ TF (mt m₀ (Cp K1 K')) (R + 1) F ∧
      TF (mt m₀ (Cp K1 K')) (R + 1) F ≤ (K' + 12 * Cp K1 K') * ∑ z, ∑ I, (F z I) ^ 2 := by
  have hM : (0 : ℝ) < (M : ℝ) ^ 3 := by
    have : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    positivity
  have hpl := plancherel M (mt m₀ (Cp K1 K')) (R + 1) F
  have hpa := parseval M F
  have hform : ∀ p : TZ M, ∀ v : V3,
      (bil (mhat (mt m₀ (Cp K1 K')) (R + 1) (kk M (lift p))) v v).re
        = (bil (fun I J => mhat m₀ R (kk M (lift p)) I J + rk1 (Cp K1 K') (dl (kk M (lift p))) I J) v v).re := by
    intro p v
    congr 2
    funext I J
    exact mhat_mt m₀ R _ hr _ I J
  have hCp : 0 ≤ Cp K1 K' := by unfold Cp; positivity
  have hB : ∀ (k : Fin 3 → ℝ) (x y : V3),
      ‖bil (mhat m₀ R k) x y‖ ≤ K' * Real.sqrt (nsq x) * Real.sqrt (nsq y) :=
    fun k x y => mhat_bil m₀ R K' hsymm hK k x y
  constructor
  · have : ∑ p : TZ M, nsq (Fv M F p) / (2 * K1) ≤
        ∑ p : TZ M, (bil (mhat (mt m₀ (Cp K1 K')) (R + 1) (kk M (lift p))) (Fv M F p) (Fv M F p)).re := by
      refine Finset.sum_le_sum (fun p _ => ?_)
      rw [hform]
      exact symbol_ineq_all m₀ R K1 K' h1 h2 hsymm hK hT0 _ _
    rw [← Finset.sum_div, ← hpa, ← hpl] at this
    have h : (M : ℝ) ^ 3 * ((∑ z, ∑ I, (F z I) ^ 2) / (2 * K1)) ≤ (M : ℝ) ^ 3 * TF (mt m₀ (Cp K1 K')) (R + 1) F := by
      rw [← mul_div_assoc]; exact this
    exact le_of_mul_le_mul_left h hM
  · have hup : ∀ p : TZ M, (bil (mhat (mt m₀ (Cp K1 K')) (R + 1) (kk M (lift p))) (Fv M F p) (Fv M F p)).re
        ≤ (K' + 12 * Cp K1 K') * nsq (Fv M F p) := by
      intro p
      set v := Fv M F p
      set k := kk M (lift p)
      rw [hform, bil_add, bil_rk1]
      simp only [Complex.add_re, Complex.ofReal_re]
      have hn := nsq_nonneg v
      have e1 : (bil (mhat m₀ R k) v v).re ≤ K' * nsq v := by
        have := hB k v v
        have hs : Real.sqrt (nsq v) * Real.sqrt (nsq v) = nsq v := Real.mul_self_sqrt hn
        calc _ ≤ ‖bil (mhat m₀ R k) v v‖ := Complex.re_le_norm _
          _ ≤ K' * Real.sqrt (nsq v) * Real.sqrt (nsq v) := this
          _ = K' * nsq v := by rw [mul_assoc, hs]
      have e2 : ‖dotv (dl k) v‖ ^ 2 ≤ 12 * nsq v :=
        (sum_sq_le _ _).trans (mul_le_mul_of_nonneg_right (nsq_dl_le k) hn)
      have e3 := mul_le_mul_of_nonneg_left e2 hCp
      nlinarith
    have : ∑ p : TZ M, (bil (mhat (mt m₀ (Cp K1 K')) (R + 1) (kk M (lift p))) (Fv M F p) (Fv M F p)).re
        ≤ ∑ p : TZ M, (K' + 12 * Cp K1 K') * nsq (Fv M F p) := Finset.sum_le_sum (fun p _ => hup p)
    rw [← Finset.mul_sum, ← hpa, ← hpl] at this
    have h : (M : ℝ) ^ 3 * TF (mt m₀ (Cp K1 K')) (R + 1) F ≤ (M : ℝ) ^ 3 * ((K' + 12 * Cp K1 K') * ∑ z, ∑ I, (F z I) ^ 2) := by
      calc _ ≤ _ := this
        _ = _ := by ring
    exact le_of_mul_le_mul_left h hM

end SymE
end Lat3
end UVLean
