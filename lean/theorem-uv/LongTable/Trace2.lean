/- Reply 16, Step B: the trace inequality (2) on a square, in pure ℕ-indexed form.
   Replaces Lemma 6.1 (paper: A1).  No `sorry`. -/
import Mathlib

open Finset

namespace UVLean
namespace Cube

/-- `H_N = Σ_{s=1}^N 1/s` -/
noncomputable def Hn (N : ℕ) : ℝ := ∑ r ∈ range N, (1 : ℝ) / ((r : ℝ) + 1)

/-- mean of the first `s+1` entries of row `s` -/
noncomputable def Aavg (w : ℕ → ℕ → ℝ) (s : ℕ) : ℝ := (∑ t ∈ range (s + 1), w s t) / ((s : ℝ) + 1)

theorem tele_ite (g : ℕ → ℝ) (t n : ℕ) (h : t ≤ n) :
    g n - g t = ∑ i ∈ range n, (if t ≤ i then g (i + 1) - g i else 0) := by
  induction n with
  | zero =>
    have : t = 0 := by omega
    subst this; simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases ht : t ≤ n
    · rw [if_pos ht, ← ih ht]; ring
    · have h1 : t = n + 1 := by omega
      subst h1
      have : ∑ i ∈ range n, (if n + 1 ≤ i then g (i + 1) - g i else 0) = 0 :=
        Finset.sum_eq_zero (fun i hi => by
          have := Finset.mem_range.mp hi
          rw [if_neg (by omega)])
      rw [this, if_neg (by omega)]; ring

/-- one row step: `(r+1) (A_{r+1} - A_r)² ≤ 2 (α² + β²)` -/
theorem row_step (w : ℕ → ℕ → ℝ) (r : ℕ) :
    ((r : ℝ) + 1) * (Aavg w (r + 1) - Aavg w r) ^ 2 ≤
      2 * (∑ t ∈ range (r + 1), (w (r + 1) t - w r t) ^ 2 +
           ∑ t ∈ range (r + 1), (w (r + 1) (t + 1) - w (r + 1) t) ^ 2) := by
  set S1 := ∑ t ∈ range (r + 1), w (r + 1) t with hS1
  set S0 := ∑ t ∈ range (r + 1), w r t with hS0
  set c := w (r + 1) (r + 1) with hc
  set α2 := ∑ t ∈ range (r + 1), (w (r + 1) t - w r t) ^ 2 with hα
  set β2 := ∑ t ∈ range (r + 1), (w (r + 1) (t + 1) - w (r + 1) t) ^ 2 with hβ
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  have hA1 : Aavg w (r + 1) = (S1 + c) / ((r : ℝ) + 2) := by
    rw [hS1, hc]
    unfold Aavg
    rw [Finset.sum_range_succ]
    push_cast; ring
  have hA0 : Aavg w r = S0 / ((r : ℝ) + 1) := rfl
  set d1 := (S1 - S0) / ((r : ℝ) + 1) with hd1
  set d2 := (c - S1 / ((r : ℝ) + 1)) / ((r : ℝ) + 2) with hd2
  have hd : Aavg w (r + 1) - Aavg w r = d1 + d2 := by
    rw [hA1, hA0, hd1, hd2]
    field_simp
    ring
  -- bound for d1
  have hd1b : d1 ^ 2 ≤ α2 / ((r : ℝ) + 1) := by
    have h1 : (S1 - S0) = ∑ t ∈ range (r + 1), (w (r + 1) t - w r t) := by
      rw [hS1, hS0, Finset.sum_sub_distrib]
    have h2 := sq_sum_le_card_mul_sum_sq (s := range (r + 1)) (f := fun t => w (r + 1) t - w r t)
    rw [Finset.card_range] at h2
    have h3 : (S1 - S0) ^ 2 ≤ ((r : ℝ) + 1) * α2 := by rw [h1]; push_cast at h2; exact h2
    rw [hd1, div_pow, div_le_div_iff₀ (by positivity) hr]
    nlinarith [h3, hr]
  -- bound for d2
  have hpt : ∀ t ∈ range (r + 1), (c - w (r + 1) t) ^ 2 ≤ ((r : ℝ) + 1) * β2 := by
    intro t ht
    have htr : t ≤ r + 1 := by have := Finset.mem_range.mp ht; omega
    have h1 := tele_ite (fun i => w (r + 1) i) t (r + 1) htr
    have h2 := sq_sum_le_card_mul_sum_sq (s := range (r + 1))
      (f := fun i => if t ≤ i then w (r + 1) (i + 1) - w (r + 1) i else 0)
    rw [Finset.card_range] at h2
    have h3 : ∑ i ∈ range (r + 1), (if t ≤ i then w (r + 1) (i + 1) - w (r + 1) i else 0) ^ 2 ≤ β2 := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      split_ifs
      · exact le_rfl
      · nlinarith [sq_nonneg (w (r + 1) (i + 1) - w (r + 1) i)]
    have h4 : c - w (r + 1) t = ∑ i ∈ range (r + 1), (if t ≤ i then w (r + 1) (i + 1) - w (r + 1) i else 0) := h1
    rw [h4]
    push_cast at h2
    calc _ ≤ _ := h2
      _ ≤ ((r : ℝ) + 1) * β2 := mul_le_mul_of_nonneg_left h3 hr.le
  have hd2b : d2 ^ 2 ≤ β2 / ((r : ℝ) + 1) := by
    have h1 : c - S1 / ((r : ℝ) + 1) = (∑ t ∈ range (r + 1), (c - w (r + 1) t)) / ((r : ℝ) + 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hS1]
      push_cast; field_simp
    have h2 := sq_sum_le_card_mul_sum_sq (s := range (r + 1)) (f := fun t => c - w (r + 1) t)
    rw [Finset.card_range] at h2
    have h3 : ∑ t ∈ range (r + 1), (c - w (r + 1) t) ^ 2 ≤ ((r : ℝ) + 1) * (((r : ℝ) + 1) * β2) := by
      calc _ ≤ ∑ t ∈ range (r + 1), ((r : ℝ) + 1) * β2 := Finset.sum_le_sum hpt
        _ = ((r : ℝ) + 1) * (((r : ℝ) + 1) * β2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have h4 : (∑ t ∈ range (r + 1), (c - w (r + 1) t)) ^ 2 ≤ ((r : ℝ) + 1) * (((r : ℝ) + 1) * (((r : ℝ) + 1) * β2)) := by
      push_cast at h2
      calc _ ≤ _ := h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hr.le
    have hβ0 : 0 ≤ β2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [hd2, div_pow, h1, div_pow, div_div, div_le_div_iff₀ (by positivity) hr]
    have h5 : (∑ t ∈ range (r + 1), (c - w (r + 1) t)) ^ 2 * ((r : ℝ) + 1) ≤
        ((r : ℝ) + 1) ^ 2 * (((r : ℝ) + 1) ^ 2 * β2) := by nlinarith [h4, hr, hβ0]
    have h6 : (r : ℝ) + 1 ≤ (r : ℝ) + 2 := by linarith
    have h7 : (((r : ℝ) + 1) ^ 2) ≤ ((r : ℝ) + 2) ^ 2 := by nlinarith
    calc (∑ t ∈ range (r + 1), (c - w (r + 1) t)) ^ 2 * ((r : ℝ) + 1)
        ≤ ((r : ℝ) + 1) ^ 2 * (((r : ℝ) + 1) ^ 2 * β2) := h5
      _ ≤ β2 * (((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) ^ 2) := by
        have : ((r : ℝ) + 1) ^ 2 * (((r : ℝ) + 1) ^ 2 * β2) = β2 * (((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) ^ 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (by positivity)) hβ0
  rw [hd]
  have : (d1 + d2) ^ 2 ≤ 2 * d1 ^ 2 + 2 * d2 ^ 2 := by nlinarith [sq_nonneg (d1 - d2)]
  calc ((r : ℝ) + 1) * (d1 + d2) ^ 2 ≤ ((r : ℝ) + 1) * (2 * d1 ^ 2 + 2 * d2 ^ 2) :=
        mul_le_mul_of_nonneg_left this hr.le
    _ ≤ ((r : ℝ) + 1) * (2 * (α2 / ((r : ℝ) + 1)) + 2 * (β2 / ((r : ℝ) + 1))) := by
        apply mul_le_mul_of_nonneg_left _ hr.le; linarith
    _ = 2 * (α2 + β2) := by field_simp


theorem Aavg_sq_le (w : ℕ → ℕ → ℝ) (m : ℕ) :
    Aavg w m ^ 2 ≤ (∑ t ∈ range (m + 1), w m t ^ 2) / ((m : ℝ) + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h := sq_sum_le_card_mul_sum_sq (s := range (m + 1)) (f := fun t => w m t)
  rw [Finset.card_range] at h
  push_cast at h
  unfold Aavg
  rw [div_pow, div_le_div_iff₀ (by positivity) hm]
  nlinarith [h, hm]

/-- the trace inequality (2): `|w(0,0)|² ≤ 8 N⁻² ‖w‖² + 4 H_N ‖∇w‖²` -/
theorem trace2 (N : ℕ) (hN : 1 ≤ N) (w : ℕ → ℕ → ℝ) :
    w 0 0 ^ 2 ≤ 8 / (N : ℝ) ^ 2 * (∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), w a b ^ 2) +
      4 * Hn N * ((∑ a ∈ range N, ∑ b ∈ range (N + 1), (w (a + 1) b - w a b) ^ 2) +
                  (∑ a ∈ range (N + 1), ∑ b ∈ range N, (w a (b + 1) - w a b) ^ 2)) := by
  set G1 := ∑ a ∈ range N, ∑ b ∈ range (N + 1), (w (a + 1) b - w a b) ^ 2 with hG1
  set G2 := ∑ a ∈ range (N + 1), ∑ b ∈ range N, (w a (b + 1) - w a b) ^ 2 with hG2
  set W := ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), w a b ^ 2 with hW
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hG1n : 0 ≤ G1 := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hG2n : 0 ≤ G2 := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hWn : 0 ≤ W := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hHn : 0 ≤ Hn N := Finset.sum_nonneg (fun r _ => by positivity)
  -- summed row steps
  have hsum : ∑ r ∈ range N, ((r : ℝ) + 1) * (Aavg w (r + 1) - Aavg w r) ^ 2 ≤ 2 * (G1 + G2) := by
    calc _ ≤ ∑ r ∈ range N, 2 * (∑ t ∈ range (r + 1), (w (r + 1) t - w r t) ^ 2 +
           ∑ t ∈ range (r + 1), (w (r + 1) (t + 1) - w (r + 1) t) ^ 2) :=
          Finset.sum_le_sum (fun r _ => row_step w r)
      _ = 2 * (∑ r ∈ range N, ∑ t ∈ range (r + 1), (w (r + 1) t - w r t) ^ 2 +
            ∑ r ∈ range N, ∑ t ∈ range (r + 1), (w (r + 1) (t + 1) - w (r + 1) t) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (G1 + G2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply add_le_add
          · refine Finset.sum_le_sum (fun r hr => ?_)
            have hr' := Finset.mem_range.mp hr
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
          · have h1 : ∑ r ∈ range N, ∑ t ∈ range (r + 1), (w (r + 1) (t + 1) - w (r + 1) t) ^ 2 ≤
                ∑ r ∈ range N, ∑ t ∈ range N, (w (r + 1) (t + 1) - w (r + 1) t) ^ 2 := by
              refine Finset.sum_le_sum (fun r hr => ?_)
              have hr' := Finset.mem_range.mp hr
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
            refine h1.trans ?_
            rw [hG2, Finset.sum_range_succ' (fun a => ∑ b ∈ range N, (w a (b + 1) - w a b) ^ 2)]
            have : 0 ≤ ∑ b ∈ range N, (w 0 (b + 1) - w 0 b) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
            linarith
  -- telescoping at level m
  have hlevel : ∀ m ≤ N, w 0 0 ^ 2 ≤ 2 * Aavg w m ^ 2 + 4 * Hn N * (G1 + G2) := by
    intro m hm
    have htel : Aavg w m - Aavg w 0 = ∑ r ∈ range m, (Aavg w (r + 1) - Aavg w r) :=
      (Finset.sum_range_sub (fun r => Aavg w r) m).symm
    have hA0 : Aavg w 0 = w 0 0 := by simp [Aavg]
    have hcs := Finset.sq_sum_div_le_sum_sq_div (range m) (fun r => Aavg w (r + 1) - Aavg w r)
      (g := fun r => 1 / ((r : ℝ) + 1)) (fun r _ => by positivity)
    have hHm : ∑ r ∈ range m, 1 / ((r : ℝ) + 1) ≤ Hn N := by
      unfold Hn
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun r _ _ => by positivity)
    have hterm : ∑ r ∈ range m, (Aavg w (r + 1) - Aavg w r) ^ 2 / (1 / ((r : ℝ) + 1)) ≤ 2 * (G1 + G2) := by
      calc _ = ∑ r ∈ range m, ((r : ℝ) + 1) * (Aavg w (r + 1) - Aavg w r) ^ 2 :=
            Finset.sum_congr rfl (fun r _ => by field_simp)
        _ ≤ ∑ r ∈ range N, ((r : ℝ) + 1) * (Aavg w (r + 1) - Aavg w r) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun r _ _ => by positivity)
        _ ≤ 2 * (G1 + G2) := hsum
    -- (A_m - A_0)^2 ≤ H_N * 2 (G1+G2)
    have hdiff : (Aavg w m - Aavg w 0) ^ 2 ≤ Hn N * (2 * (G1 + G2)) := by
      rw [htel]
      by_cases hm0 : m = 0
      · subst hm0; simp; positivity
      · have hpos : 0 < ∑ r ∈ range m, 1 / ((r : ℝ) + 1) :=
          Finset.sum_pos (fun r _ => by positivity) (Finset.nonempty_range_iff.mpr hm0)
        rw [div_le_iff₀ hpos] at hcs
        calc _ ≤ (∑ r ∈ range m, (Aavg w (r + 1) - Aavg w r) ^ 2 / (1 / ((r : ℝ) + 1))) *
              ∑ r ∈ range m, 1 / ((r : ℝ) + 1) := hcs
          _ ≤ (2 * (G1 + G2)) * Hn N := mul_le_mul hterm hHm hpos.le (by positivity)
          _ = _ := by ring
    have : w 0 0 = Aavg w m - (Aavg w m - Aavg w 0) := by rw [hA0]; ring
    calc w 0 0 ^ 2 = (Aavg w m - (Aavg w m - Aavg w 0)) ^ 2 := by rw [← this]
      _ ≤ 2 * Aavg w m ^ 2 + 2 * (Aavg w m - Aavg w 0) ^ 2 := by nlinarith [sq_nonneg (Aavg w m + (Aavg w m - Aavg w 0))]
      _ ≤ 2 * Aavg w m ^ 2 + 2 * (Hn N * (2 * (G1 + G2))) := by linarith
      _ = 2 * Aavg w m ^ 2 + 4 * Hn N * (G1 + G2) := by ring
  -- average over M
  set M := Finset.Icc ((N + 1) / 2) N with hM
  have hMcard : (N : ℝ) / 2 ≤ (M.card : ℝ) := by
    have : M.card = N + 1 - (N + 1) / 2 := by simp [hM]
    have h2 : N ≤ 2 * (N + 1 - (N + 1) / 2) := by omega
    rw [this]
    have : (N : ℝ) ≤ 2 * ((N + 1 - (N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hMpos : (0 : ℝ) < M.card := lt_of_lt_of_le (by positivity) hMcard
  have hAm : ∀ m ∈ M, Aavg w m ^ 2 ≤ (2 / (N : ℝ)) * ∑ t ∈ range (N + 1), w m t ^ 2 := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    refine (Aavg_sq_le w m).trans ?_
    have h1 : ∑ t ∈ range (m + 1), w m t ^ 2 ≤ ∑ t ∈ range (N + 1), w m t ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
    have h2 : 1 / ((m : ℝ) + 1) ≤ 2 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNpos]
      have : (N : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
        have : N ≤ 2 * (m + 1) := by omega
        exact_mod_cast this
      linarith
    have h3 : 0 ≤ ∑ t ∈ range (m + 1), w m t ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc (∑ t ∈ range (m + 1), w m t ^ 2) / ((m : ℝ) + 1) = (1 / ((m : ℝ) + 1)) * ∑ t ∈ range (m + 1), w m t ^ 2 := by ring
      _ ≤ (2 / (N : ℝ)) * ∑ t ∈ range (m + 1), w m t ^ 2 := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ (2 / (N : ℝ)) * ∑ t ∈ range (N + 1), w m t ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsumM : ∑ m ∈ M, Aavg w m ^ 2 ≤ (2 / (N : ℝ)) * W := by
    calc _ ≤ ∑ m ∈ M, (2 / (N : ℝ)) * ∑ t ∈ range (N + 1), w m t ^ 2 := Finset.sum_le_sum hAm
      _ = (2 / (N : ℝ)) * ∑ m ∈ M, ∑ t ∈ range (N + 1), w m t ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (2 / (N : ℝ)) * W := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        intro m hm
        have := Finset.mem_Icc.mp hm
        exact Finset.mem_range.mpr (by omega)
  have hmain : (M.card : ℝ) * w 0 0 ^ 2 ≤ 2 * ((2 / (N : ℝ)) * W) + (M.card : ℝ) * (4 * Hn N * (G1 + G2)) := by
    calc (M.card : ℝ) * w 0 0 ^ 2 = ∑ m ∈ M, w 0 0 ^ 2 := by simp
      _ ≤ ∑ m ∈ M, (2 * Aavg w m ^ 2 + 4 * Hn N * (G1 + G2)) :=
          Finset.sum_le_sum (fun m hm => hlevel m (Finset.mem_Icc.mp hm).2)
      _ = 2 * ∑ m ∈ M, Aavg w m ^ 2 + (M.card : ℝ) * (4 * Hn N * (G1 + G2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ ≤ _ := by linarith
  have h8 : 8 / (N : ℝ) ^ 2 * W ≥ 4 / ((N : ℝ) * M.card) * W := by
    apply mul_le_mul_of_nonneg_right _ hWn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hMcard, hNpos]
  have h9 : w 0 0 ^ 2 ≤ 4 / ((N : ℝ) * M.card) * W + 4 * Hn N * (G1 + G2) := by
    have : w 0 0 ^ 2 * M.card ≤ (4 / (N : ℝ)) * W + M.card * (4 * Hn N * (G1 + G2)) := by
      have : 2 * ((2 / (N : ℝ)) * W) = (4 / (N : ℝ)) * W := by ring
      nlinarith [hmain]
    have h10 : 4 / ((N : ℝ) * M.card) * W = ((4 / (N : ℝ)) * W) / M.card := by
      field_simp
    rw [h10]
    rw [← sub_nonneg]
    have : ((4 / (N : ℝ)) * W) / M.card + 4 * Hn N * (G1 + G2) - w 0 0 ^ 2 =
        ((4 / (N : ℝ)) * W + M.card * (4 * Hn N * (G1 + G2)) - w 0 0 ^ 2 * M.card) / M.card := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) hMpos.le
  linarith

end Cube
end UVLean
