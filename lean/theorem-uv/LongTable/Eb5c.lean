/- Job Eb5: what "a small" gives, and `‖ξ‖ ≤ 3M` under (SF). -/
import LongTable.Eb5b
import LongTable.Eb3b

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 UVLean.Chain MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Stmt (IsPolylog)

theorem log_pow_sqrt (d : ℕ) :
    Tendsto (fun a : ℝ => Real.log (1 / a) ^ d * Real.sqrt a) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    simp only [pow_zero, one_mul]
    have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hd : (0 : ℝ) < d := by exact_mod_cast h
  have h1 := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / (2 * d)) (by positivity)).neg.pow d
  rw [neg_zero, zero_pow h.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  rw [one_div a, Real.log_inv, ← neg_mul, mul_pow, ← Real.rpow_natCast (a ^ _),
    ← Real.rpow_mul ha.le, Real.sqrt_eq_rpow]
  congr 2
  field_simp

/-- for small `a`: `p₀√a` is below any given bound, and `p₀ ≥ 1` -/
theorem small_a (p0 : ℝ → ℝ) (hp : P0 p0) (ε : ℝ) (hε : 0 < ε) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a, 0 < a → a < a0 →
      a < 1 / 4 ∧ 1 ≤ p0 a ∧ p0 a * Real.sqrt a ≤ ε := by
  obtain ⟨⟨d, h1⟩, h2⟩ := hp
  have h3 := (log_pow_sqrt d).eventually (ge_mem_nhds hε)
  have h4 : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 / 4 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have h := ((h1.and h2).and h3).and h4
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine ⟨u, hu, fun a ha hau => ?_⟩
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hsub ⟨ha, hau⟩
  refine ⟨e4, e2, le_trans ?_ e3⟩
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans e1) (Real.sqrt_nonneg _)

/-- `S = Sfun (2K+14) a` is even -/
theorem jOf_even (K : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ k, jOf K a = k + 1 + k := by
  have h : 0 < ⌈((2 * K + 14 : ℕ) : ℝ) * Real.logb 2 (2 / a)⌉₊ := by
    refine Nat.ceil_pos.2 (mul_pos (by positivity) (Real.logb_pos (by norm_num) ?_))
    rw [lt_div_iff₀ ha]; linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  refine ⟨2 ^ m - 1, ?_⟩
  unfold jOf UVLean.Sfun
  rw [hm, pow_succ]
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G} {L : ℕ} [NeZero L]

open Step

/-- (SF) at `p` gives the smallness that job Eb4 asks for, at each link of `p` -/
theorem small_of_SF (s : Step G L) {M : ℝ} {p : Sites L} (h : s.SF Lg (s.m + 2) M p)
    (e : Link L) (he : e ∈ linksOf (a := L) (b := L) p) :
    Small Lg (s.θ Lg) (s.F Lg) e (s.m + 1) M := by
  intro l hl
  have := h e he l (ball_mono e (show s.m + 1 ≤ s.m + 2 by omega) hl)
  exact ⟨this.2.1, fun q hq => (this.2.2 q hq).2⟩

theorem xi_le {C : ℝ} (hC : Chart Lg C) (s : Step G L) {M : ℝ} (hκ0 : 0 ≤ s.κ Lg)
    (hκ1 : s.κ Lg ≤ 1 / 16) (hM : 0 ≤ M) (hM1 : M ≤ 1 / 300) (hM2 : 8 * C * M ≤ 1)
    (e : Link L) (hsm : Small Lg (s.θ Lg) (s.F Lg) e (s.m + 1) M) (i : ℕ) (hi : i + 1 ≤ s.S) :
    ‖s.ξ Lg i e‖ ≤ 3 * M := by
  have hS : 0 < s.S := by unfold Step.S; omega
  have h1 := shift_one Lg s.U s.S (s.κ Lg) (s.θ Lg) (s.F Lg) hC hS hκ0 hκ1 hM hM1 hsm i hi
  have h2 := S_zeta_le Lg s.U s.S (s.κ Lg) (s.θ Lg) (s.F Lg) hS hκ0 hκ1 hM hsm i hi
  rw [S_zeta Lg s.U s.S (s.κ Lg) (s.θ Lg) (s.F Lg) hS] at h2
  have h3 : ‖s.ξ Lg i e‖ ≤ (5 / 2) * M + 4 * C * M ^ 2 := by
    have e1 := norm_le_norm_add_norm_sub' (s.ξ Lg i e) (s.θ Lg e
      + (s.S : ℝ) • (wU Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) (i + 1) e
        - wU Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i e))
    rw [← sub_sub] at e1
    exact e1.trans (add_le_add h2 h1)
  have h4 : 4 * C * M ^ 2 ≤ (1 / 2) * M := by nlinarith
  linarith

end

end UVLean.Eb
