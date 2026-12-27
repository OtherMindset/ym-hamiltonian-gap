/- Theorem 8a: the number of cells of the last torus of the tail, and ζ propagation. -/
import LongTable.HypChain

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem tail_m_zero (tl : Chain.Tail) (a : ℝ) (hT : TailFor2 a tl) :
    ∀ i, i + 1 ≤ Params.kk a → ∀ μ, tl.m 0 μ = Params.NN a ^ i * tl.m i μ := by
  intro i
  induction i with
  | zero => intro _ μ; simp
  | succ i ih =>
    intro hi μ
    have h1 := ih (by omega) μ
    have h2 := tl.h i μ
    have hN : tl.N i = Params.NN a := by rw [hT i, if_pos (by omega)]
    rw [h1, h2, hN, pow_succ]; ring

theorem cells_alg {u j X r1 rr k N1 NN m0 mk : ℕ} (hu : 0 < u) (hN1 : N1 = 2 ^ r1) (hNN : NN = 2 ^ rr)
    (h : u * 2 ^ j * X = u * N1 * m0) (hm : m0 = NN ^ k * mk) :
    mk * 2 ^ (r1 + k * rr) = 2 ^ j * X := by
  subst hN1 hNN hm
  have : u * (2 ^ j * X) = u * (mk * 2 ^ (r1 + k * rr)) := by
    calc u * (2 ^ j * X) = u * 2 ^ j * X := by ring
      _ = u * 2 ^ r1 * ((2 ^ rr) ^ k * mk) := h
      _ = u * (mk * 2 ^ (r1 + k * rr)) := by rw [pow_add, pow_mul]; ring
  exact (Nat.eq_of_mul_eq_mul_left hu this).symm

theorem cells_final {c l0 : ℝ} {L₀ M₀ j : ℕ} {θ : Bool} {tl : Chain.Tail} (hd : Chain.Head tl)
    (hT : TailFor2 (tau c l0 j) tl) (hH : HeadFor c l0 L₀ M₀ j θ hd) (hk : 1 ≤ Params.kk (tau c l0 j)) :
    cells (tl.m (Params.kk (tau c l0 j) - 1)) *
        2 ^ (3 * (Params.r1 (tau c l0 j) + (Params.kk (tau c l0 j) - 1) * Params.rr (tau c l0 j))) =
      2 ^ (3 * j) * (L₀ ^ 2 * M₀) := by
  set a := tau c l0 j with ha
  set e := Params.r1 a + (Params.kk a - 1) * Params.rr a with he
  have hm := tail_m_zero tl a hT (Params.kk a - 1) (by omega)
  have hpow : (2 : ℕ) ^ (j + θ.toNat) = 2 ^ j * (if θ then 2 else 1) := by
    cases θ <;> simp [pow_succ]
  have hu : 0 < (if θ then 2 else 1 : ℕ) := by split_ifs <;> norm_num
  have go : ∀ (μ : Fin 3) (X : ℕ), Chain.n3 hd.L hd.Nt μ = (if θ then 2 else 1) * 2 ^ j * X →
      tl.m (Params.kk a - 1) μ * 2 ^ e = 2 ^ j * X := by
    intro μ X hX
    have h0 := hd.h0 μ
    rw [hX, hH.N0_eq] at h0
    exact cells_alg hu rfl rfl h0 (hm μ)
  have e0 := go 0 L₀ (by simp [Chain.n3, hH.L_eq, hpow]; ring)
  have e1 := go 1 L₀ (by simp [Chain.n3, hH.L_eq, hpow]; ring)
  have e2 := go 2 M₀ (by simp [Chain.n3, hH.Nt_eq, hpow]; ring)
  unfold cells
  calc tl.m (Params.kk a - 1) 0 * tl.m (Params.kk a - 1) 1 * tl.m (Params.kk a - 1) 2 * 2 ^ (3 * e)
      = (tl.m (Params.kk a - 1) 0 * 2 ^ e) * (tl.m (Params.kk a - 1) 1 * 2 ^ e) *
          (tl.m (Params.kk a - 1) 2 * 2 ^ e) := by rw [mul_comm 3 e, pow_mul]; ring
    _ = 2 ^ (3 * j) * (L₀ ^ 2 * M₀) := by rw [e0, e1, e2]; ring

end Stmt2
end UVLean
