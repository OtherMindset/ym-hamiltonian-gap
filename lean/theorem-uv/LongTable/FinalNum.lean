/- Theorem 8a: the numerics of the last step (cells of the last torus, the error terms). -/
import LongTable.NuZeroFacts

open Set Filter Topology UVLean.Poly

namespace UVLean
namespace Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem two_pow_e_ge {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    a ^ (-(1 - (eps : ℝ)) + nn) / 2 ≤ (2 : ℝ) ^ (r1 a + (kk a - 1) * rr a) := by
  obtain ⟨⟨hk1, hk2⟩, _⟩ := kk_spec ha ha1
  have hNN := NN_le ha ha1
  have e1 : (1 - (eps : ℝ)) * ell a ≤ ((r1 a + (kk a - 1) * rr a : ℕ) : ℝ) + rr a := by
    have : ((r1 a + (kk a - 1) * rr a : ℕ) : ℝ) + rr a = r1 a + kk a * rr a := by
      obtain ⟨m, hm⟩ : ∃ m, kk a = m + 1 := ⟨kk a - 1, by omega⟩
      rw [hm]; push_cast; ring_nf
    rw [this]; exact hk2
  have h2 : (2 : ℝ) ^ ((1 - (eps : ℝ)) * ell a) ≤ (2 : ℝ) ^ (r1 a + (kk a - 1) * rr a) * (NN a : ℝ) := by
    calc (2 : ℝ) ^ ((1 - (eps : ℝ)) * ell a) ≤ (2 : ℝ) ^ (((r1 a + (kk a - 1) * rr a : ℕ) : ℝ) + rr a) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) e1
      _ = (2 : ℝ) ^ (r1 a + (kk a - 1) * rr a) * (NN a : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast]; unfold NN; push_cast; rfl
  rw [rpow_two_ell ha] at h2
  have hpos : 0 < a ^ (-(nn : ℝ)) := Real.rpow_pos_of_pos ha _
  have e2 : a ^ (-(1 - (eps : ℝ)) + nn) = a ^ (-(1 - (eps : ℝ))) * a ^ (-(-(nn : ℝ))) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  have hnn : a ^ (-(-(nn : ℝ))) = (a ^ (-(nn : ℝ)))⁻¹ := by rw [Real.rpow_neg ha.le, Real.rpow_neg ha.le, inv_inv]
  rw [e2, hnn, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  have h3 : a ^ (-(1 - (eps : ℝ))) ≤ (2 : ℝ) ^ (r1 a + (kk a - 1) * rr a) * (2 * a ^ (-(nn : ℝ))) :=
    h2.trans (mul_le_mul_of_nonneg_left hNN (by positivity))
  rw [← div_le_iff₀ (by positivity : (0:ℝ) < 2 * a ^ (-(nn : ℝ)))] at h3
  calc a ^ (-(1 - (eps : ℝ))) * (a ^ (-(nn : ℝ)))⁻¹ = (a ^ (-(1 - (eps : ℝ)))) / (a ^ (-(nn : ℝ))) := by
        rw [div_eq_mul_inv]
    _ = 2 * (a ^ (-(1 - (eps : ℝ))) / (2 * a ^ (-(nn : ℝ)))) := by field_simp
    _ ≤ 2 * (2 : ℝ) ^ (r1 a + (kk a - 1) * rr a) := by linarith
    _ = _ := by ring

end Params

namespace Stmt2
open UVLean.Stmt
theorem cells_real_le {c l0 : ℝ} {L₀ M₀ j : ℕ} {θ : Bool} {tl : Chain.Tail} (hd : Chain.Head tl)
    (hT : TailFor2 (tau c l0 j) tl) (hH : HeadFor c l0 L₀ M₀ j θ hd) (hc : 0 < c) (hl : 1 ≤ l0)
    (ha0 : 0 < tau c l0 j) (ha1 : tau c l0 j < 1) :
    (cells (tl.m (Params.kk (tau c l0 j) - 1)) : ℝ) ≤
      ((L₀ : ℝ) ^ 2 * M₀) * (2 * c * (tau c l0 j) ^ (-((eps : ℝ) + nn))) ^ 3 := by
  set a := tau c l0 j with hadef
  have hk1 : 1 ≤ Params.kk a := (Params.kk_spec ha0 ha1).1.1
  have hcf := cells_final hd hT hH hk1
  set e := Params.r1 a + (Params.kk a - 1) * Params.rr a with he
  have hcf' : (cells (tl.m (Params.kk a - 1)) : ℝ) * ((2 : ℝ) ^ e) ^ 3 = ((2 : ℝ) ^ j) ^ 3 * ((L₀ : ℝ) ^ 2 * M₀) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hcf
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    rw [← pow_mul, ← pow_mul, mul_comm e 3, mul_comm j 3]
    simpa using this
  have hX := Params.two_pow_e_ge ha0 ha1
  have hs1 : 1 ≤ Real.sqrt l0 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hl
  have hY : (2 : ℝ) ^ j ≤ c / a := by
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have : a * 2 ^ j = c / Real.sqrt l0 := by
      rw [hadef]; unfold tau; field_simp
    rw [le_div_iff₀ ha0]
    calc (2 : ℝ) ^ j * a = c / Real.sqrt l0 := by rw [mul_comm]; exact this
      _ ≤ c := div_le_self hc.le hs1
  set B : ℝ := 2 * c * a ^ (-((eps : ℝ) + nn)) with hB
  have hB0 : 0 < B := by positivity
  have hBX : c / a ≤ B * (2 : ℝ) ^ e := by
    have e1 : B * (a ^ (-(1 - (eps : ℝ)) + nn) / 2) = c / a := by
      rw [hB]
      have : a ^ (-((eps : ℝ) + nn)) * a ^ (-(1 - (eps : ℝ)) + nn) = a ^ (-1 : ℝ) := by
        rw [← Real.rpow_add ha0]; congr 1; ring
      calc 2 * c * a ^ (-((eps : ℝ) + nn)) * (a ^ (-(1 - (eps : ℝ)) + nn) / 2)
          = c * (a ^ (-((eps : ℝ) + nn)) * a ^ (-(1 - (eps : ℝ)) + nn)) := by ring
        _ = c / a := by rw [this, Real.rpow_neg_one]; ring
    rw [← e1]; exact mul_le_mul_of_nonneg_left hX hB0.le
  have hYB : (2 : ℝ) ^ j ≤ B * (2 : ℝ) ^ e := hY.trans hBX
  have hY3 : ((2 : ℝ) ^ j) ^ 3 ≤ (B * (2 : ℝ) ^ e) ^ 3 := pow_le_pow_left₀ (by positivity) hYB 3
  have hX3 : 0 < ((2 : ℝ) ^ e) ^ 3 := by positivity
  have hW : 0 ≤ (L₀ : ℝ) ^ 2 * M₀ := by positivity
  have : (cells (tl.m (Params.kk a - 1)) : ℝ) * ((2 : ℝ) ^ e) ^ 3 ≤
      (((L₀ : ℝ) ^ 2 * M₀) * B ^ 3) * ((2 : ℝ) ^ e) ^ 3 := by
    rw [hcf']
    calc ((2 : ℝ) ^ j) ^ 3 * ((L₀ : ℝ) ^ 2 * M₀) ≤ (B * (2 : ℝ) ^ e) ^ 3 * ((L₀ : ℝ) ^ 2 * M₀) :=
          mul_le_mul_of_nonneg_right hY3 hW
      _ = (((L₀ : ℝ) ^ 2 * M₀) * B ^ 3) * ((2 : ℝ) ^ e) ^ 3 := by ring
  exact le_of_mul_le_mul_right this hX3

end Stmt2
end UVLean
