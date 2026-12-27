/- Section 7, job E (part 9): periodicity of the symbol, the symbol inequality for all real `k`.  No `sorry`. -/
import LongTable.S7e8

open Finset UVLean.Lat3.Cube7 ComplexConjugate

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

theorem ex_sub_two_pi (θ : ℝ) (N : ℤ) : ex (θ - 2 * Real.pi * N) = ex θ := by
  unfold ex
  have : Complex.I * ((θ - 2 * Real.pi * N : ℝ) : ℂ)
      = Complex.I * (θ : ℂ) - (N : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I]; simp

/-- reduction of a real vector modulo `2π` -/
noncomputable def red (k : Fin 3 → ℝ) : Fin 3 → ℝ := fun l => k l - 2 * Real.pi * (round (k l / (2 * Real.pi)) : ℤ)

theorem red_bound (k : Fin 3 → ℝ) (l : Fin 3) : |red k l| ≤ Real.pi := by
  unfold red
  have hp := Real.pi_pos
  have h := abs_sub_round (k l / (2 * Real.pi))
  have e : k l - 2 * Real.pi * (round (k l / (2 * Real.pi)) : ℤ)
      = (2 * Real.pi) * (k l / (2 * Real.pi) - (round (k l / (2 * Real.pi)) : ℝ)) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  nlinarith

theorem ph_red (k : Fin 3 → ℝ) (d : ZP) :
    ph (red k) d = ph k d - 2 * Real.pi * ((∑ l, (round (k l / (2 * Real.pi)) : ℤ) * d l : ℤ) : ℝ) := by
  unfold ph red
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => by ring)

theorem mhat_red (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (k : Fin 3 → ℝ) :
    mhat m₀ R (red k) = mhat m₀ R k := by
  funext I J
  unfold mhat
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [ph_red, ex_sub_two_pi]

theorem dl_red (k : Fin 3 → ℝ) : dl (red k) = dl k := by
  funext l
  unfold dl red
  have := ex_sub_two_pi (k l) (round (k l / (2 * Real.pi)))
  rw [this]

theorem symbol_ineq_all (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K1 K' : ℝ) (h1 : 1 ≤ K1) (h2 : 1 ≤ K')
    (hsymm : ∀ I J d, m₀ I J d = m₀ J I (-d))
    (hK : ∀ I, ∑ J, ∑ d ∈ Bx R, (1 + (n1 d : ℝ)) * |m₀ I J d| ≤ K')
    (hT0 : ∀ (k : Fin 3 → ℝ) (w : V3), 0 < nsq (dl k) → dotv (dl k) w = 0 →
      nsq w / K1 ≤ (bil (mhat m₀ R k) w w).re)
    (k : Fin 3 → ℝ) (v : V3) :
    nsq v / (2 * K1) ≤
      (bil (fun I J => mhat m₀ R k I J + rk1 (Cp K1 K') (dl k) I J) v v).re := by
  have := symbol_ineq m₀ R K1 K' h1 h2 hsymm hK hT0 (red k) (red_bound k) v
  rw [mhat_red, dl_red] at this
  exact this

end SymE
end Lat3
end UVLean
