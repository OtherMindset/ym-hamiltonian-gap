/- Session C, job C4: the numerical hypotheses of `Num4b`, `Den4c` and `Level0` can all hold at once,
   for every `c > 0` and every threshold `a₀ > 0`. -/
import LongTable.Rp19
import LongTable.TailExists

open MeasureTheory Set Filter Topology

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt

theorem P0OK_log : P0OK (fun a => Real.log (1 / a)) := by
  refine ⟨Filter.Eventually.of_forall fun _ => le_rfl, 1, ?_⟩
  have h : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [h, self_mem_nhdsWithin] with a a1 a0
  have a0' : (0 : ℝ) < a := a0
  rw [pow_one, abs_of_nonneg]
  exact Real.log_nonneg (by rw [le_div_iff₀ a0']; linarith)

theorem tau_small {c a0 : ℝ} (hc : 0 < c) (ha : 0 < a0) : ∃ j : ℕ, tau c 1 j < a0 := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < a0 / c by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨j, ?_⟩
  unfold tau
  rw [Real.sqrt_one, div_one, div_eq_mul_one_div, ← one_div_pow]
  have := mul_lt_mul_of_pos_left hj hc
  rwa [mul_div_cancel₀ _ hc.ne'] at this

/-- The hypotheses of `Num4b` and `Den4c` hold together (with `L₀ = M₀ = 2`). -/
theorem c4bc_hyps (c a0 : ℝ) (hc : 0 < c) (ha : 0 < a0) (K : ℕ) :
    ∃ p0 : ℝ → ℝ, P0OK p0 ∧ Even 2 ∧ ∃ l0 ∈ Icc (1 : ℝ) 4, ∃ j : ℕ, tau c l0 j < a0 ∧ ∀ θ : Bool,
      ∃ (L Nt : ℕ) (_ : NeZero L) (_ : NeZero Nt), L = 2 ^ (j + θ.toNat) * 2 ∧
        Nt = 2 ^ (j + θ.toNat) * 2 ∧ ∃ (m : Fin 3 → ℕ) (_ : ∀ i, NeZero (m i)),
        (∀ i, 2 * m i = n3 L Nt i) ∧ ∃ σ : ℝ, 0 < σ ∧
          σ = tau c l0 (j + θ.toNat) / (Sfun (2 * K + 14) (tau c l0 j) : ℝ) := by
  obtain ⟨j, hj⟩ := tau_small hc ha
  refine ⟨_, P0OK_log, even_two, 1, ⟨le_rfl, by norm_num⟩, j, hj, fun θ => ?_⟩
  set n := j + θ.toNat with hn
  have h2 : 0 < 2 ^ n * 2 := by positivity
  refine ⟨2 ^ n * 2, 2 ^ n * 2, ⟨h2.ne'⟩, ⟨h2.ne'⟩, rfl, rfl, fun _ => 2 ^ n,
    fun _ => ⟨by positivity⟩, ?_, _, ?_, rfl⟩
  · intro i
    have e : 2 * 2 ^ n = 2 ^ n * 2 := mul_comm _ _
    fin_cases i <;> exact e
  · have S1 : (0 : ℝ) < (Sfun (2 * K + 14) (tau c 1 j) : ℝ) := by
      have : 0 < Sfun (2 * K + 14) (tau c 1 j) := Nat.one_le_two_pow
      exact_mod_cast this
    have t0 : 0 < tau c 1 n := by unfold tau; rw [Real.sqrt_one]; positivity
    exact div_pos t0 S1

/-- The hypotheses of `Level0` hold together (with `L₀ = M₀ = 2`), for both theories over one tail. -/
theorem c4d_hyps (c a0 : ℝ) (hc : 0 < c) (ha : 0 < a0) :
    ∃ p0 : ℝ → ℝ, P0OK p0 ∧ Even 2 ∧ ∃ l0 ∈ Icc (1 : ℝ) 4, ∃ j : ℕ, tau c l0 j < a0 ∧
      ∃ (tl : Chain.Tail) (hdI hdII : Chain.Head tl), Stmt2.TailFor2 (tau c l0 j) tl ∧
        HeadFor c l0 2 2 j false hdI ∧ HeadFor c l0 2 2 j true hdII := by
  obtain ⟨a1, ha1, h⟩ := Stmt2.tail_exists 2 2 two_pos two_pos c hc
  obtain ⟨j, hj⟩ := tau_small hc (lt_min ha ha1)
  have l1 : (1 : ℝ) ∈ Icc (1 : ℝ) 4 := ⟨le_rfl, by norm_num⟩
  obtain ⟨tl, hdI, hdII, hT, h1, h2, _, _⟩ := h 1 l1 j (lt_of_lt_of_le hj (min_le_right _ _))
  exact ⟨_, P0OK_log, even_two, 1, l1, j, lt_of_lt_of_le hj (min_le_left _ _), tl, hdI, hdII, hT, h1, h2⟩

end UVLean.Rp
