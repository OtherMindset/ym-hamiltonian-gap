/- Reply 18, Lemma 6.5a (geometry 3): the remainder `r`, and sums over cells.  -/
import LongTable.Decay2

open Finset

namespace UVLean
namespace Cube
open Decay LemP

noncomputable section
attribute [local instance] Classical.propDecidable

theorem shift_comm {n : Lat3.Tor} (μ ν : Fin 3) (z : Lat3.Site n) :
    Lat3.shift ν (Lat3.shift μ z) = Lat3.shift μ (Lat3.shift ν z) := by
  unfold Lat3.shift; abel

theorem dT_grad {n : Lat3.Tor} (X : Lat3.Link n → ℝ) (χ : Lat3.Site n → ℝ) (u : Lat3.Site n × Fin 3) :
    dT (addGradT X χ) u = dT X u := by
  unfold dT addGradT
  simp only
  rw [shift_comm (Lat3.planeDirs u.2).1 (Lat3.planeDirs u.2).2 u.1]
  ring

/-- the remainder `r_u = ⟨dB⟩_u - w_u² (dX̃)_u` for `B = w² X̃` -/
theorem r_formula {n : Lat3.Tor} (w : Lat3.Site n → ℝ) (Xt : Lat3.Link n → ℝ) (u : Lat3.Site n × Fin 3) :
    dT (fun l => w l.1 ^ 2 * Xt l) u - w u.1 ^ 2 * dT Xt u =
      (w (Lat3.shift (Lat3.planeDirs u.2).1 u.1) ^ 2 - w u.1 ^ 2) * Xt (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2)
      - (w (Lat3.shift (Lat3.planeDirs u.2).2 u.1) ^ 2 - w u.1 ^ 2) * Xt (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) := by
  unfold dT
  simp only
  ring

theorem weight_sq_diff {n : Lat3.Tor} {N : ℕ} {W : ℝ} {w : Lat3.Site n → ℝ} (hw : WeightOK N W w)
    (hN : 1 ≤ N) (hW : 4 ≤ W) (z z' : Lat3.Site n) (h : dst z z' ≤ 1) :
    |w z' ^ 2 - w z ^ 2| ≤ w z ^ 2 * (4 / (N * W)) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNW : 0 < (N : ℝ) * W := by positivity
  have hx0 : 0 ≤ (dst z z' : ℝ) / (N * W) := by positivity
  have hx1 : (dst z z' : ℝ) / (N * W) ≤ 1 / (N * W) := by
    apply div_le_div_of_nonneg_right _ hNW.le; exact_mod_cast h
  have hNW4 : (4 : ℝ) ≤ N * W := by nlinarith
  have hy : 1 / ((N : ℝ) * W) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hNW (by norm_num)]; linarith
  set E := Real.exp ((dst z z' : ℝ) / (N * W)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp hx0
  have h1 := hw.2 z z'
  have h2 := hw.2 z' z
  rw [dst_symm z' z] at h2
  have hz := hw.1 z
  have hz' := hw.1 z'
  have h1' : w z' ^ 2 ≤ E ^ 2 * w z ^ 2 := by
    have := pow_le_pow_left₀ hz'.le h1 2
    nlinarith
  have h2' : w z ^ 2 ≤ E ^ 2 * w z' ^ 2 := by
    have := pow_le_pow_left₀ hz.le h2 2
    nlinarith
  have hr := ratio_bound (a := w z' ^ 2) (b := w z ^ 2) (E := E ^ 2) (by positivity) (by positivity)
    (by nlinarith) h2' h1'
  have hE2 : E ^ 2 = Real.exp (2 * ((dst z z' : ℝ) / (N * W))) := by
    rw [hE, ← Real.exp_nat_mul]; norm_num
  have hb : E ^ 2 - 1 ≤ 4 / (N * W) := by
    rw [hE2]
    have := exp_le_two (x := 2 * ((dst z z' : ℝ) / (N * W))) (by positivity) (by linarith)
    have h4 : 2 * (2 * ((dst z z' : ℝ) / (N * W))) ≤ 4 / (N * W) := by
      have : (dst z z' : ℝ) / (N * W) ≤ 1 / (N * W) := hx1
      calc 2 * (2 * ((dst z z' : ℝ) / (N * W))) ≤ 4 * (1 / (N * W)) := by linarith
        _ = 4 / (N * W) := by ring
    linarith
  have hz2 : 0 < w z ^ 2 := by positivity
  have : |w z' ^ 2 - w z ^ 2| = w z ^ 2 * |w z' ^ 2 / w z ^ 2 - 1| := by
    rw [← abs_of_pos hz2, ← abs_mul, abs_of_pos hz2]; congr 1; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (hr.trans hb) hz2.le

theorem r_pointwise {n : Lat3.Tor} {N : ℕ} {W : ℝ} {w : Lat3.Site n → ℝ} (hw : WeightOK N W w)
    (hN : 1 ≤ N) (hn : ∀ i, 4 ≤ n i) (hW : 4 ≤ W) (Xt : Lat3.Link n → ℝ) (u : Lat3.Site n × Fin 3) :
    ((dT (fun l => w l.1 ^ 2 * Xt l) u - w u.1 ^ 2 * dT Xt u) / w u.1) ^ 2 ≤
      w u.1 ^ 2 * (32 / ((N : ℝ) * W) ^ 2) *
        (Xt (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2) ^ 2 +
         Xt (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) ^ 2) := by
  rw [r_formula]
  set μ := (Lat3.planeDirs u.2).1
  set ν := (Lat3.planeDirs u.2).2
  set X1 := Xt (Lat3.shift μ u.1, ν)
  set X2 := Xt (Lat3.shift ν u.1, μ)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNW : 0 < (N : ℝ) * W := by positivity
  have hw0 := hw.1 u.1
  have c1 := weight_sq_diff hw hN hW u.1 (Lat3.shift μ u.1) (by rw [dst_symm]; exact dst_shift hn μ u.1)
  have c2 := weight_sq_diff hw hN hW u.1 (Lat3.shift ν u.1) (by rw [dst_symm]; exact dst_shift hn ν u.1)
  set a := w (Lat3.shift μ u.1) ^ 2 - w u.1 ^ 2
  set b := w (Lat3.shift ν u.1) ^ 2 - w u.1 ^ 2
  set q := 4 / ((N : ℝ) * W) with hq
  have hq0 : 0 ≤ q := by positivity
  have e1 : (a * X1 - b * X2) ^ 2 ≤ 2 * (a * X1) ^ 2 + 2 * (b * X2) ^ 2 := by nlinarith [sq_nonneg (a * X1 + b * X2)]
  have e2 : (a * X1) ^ 2 ≤ (w u.1 ^ 2 * q) ^ 2 * X1 ^ 2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have := abs_le.mp c1
    exact sq_le_sq' (by nlinarith [this.1]) (by nlinarith [this.2])
  have e3 : (b * X2) ^ 2 ≤ (w u.1 ^ 2 * q) ^ 2 * X2 ^ 2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have := abs_le.mp c2
    exact sq_le_sq' (by nlinarith [this.1]) (by nlinarith [this.2])
  have hfin : ((a * X1 - b * X2) / w u.1) ^ 2 ≤ w u.1 ^ 2 * (2 * q ^ 2) * (X1 ^ 2 + X2 ^ 2) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add e2 e3) (by norm_num : (0:ℝ) ≤ 2)]
  have e4 : 2 * q ^ 2 = 32 / ((N : ℝ) * W) ^ 2 := by rw [hq]; field_simp; norm_num
  rw [e4] at hfin
  exact hfin

theorem sum_shift_le {N : ℕ} {f : Site → ℝ} (hf : ∀ s, f s ≠ 0 → s ∈ Vf N) (μ : Fin 3) :
    ∑ s ∈ Vf N, f (s + e μ) ^ 2 ≤ nsq f := by
  rw [nsq_eq_sum (T := Vf N) hf]
  have hinj : Function.Injective (fun s : Site => s + e μ) := add_left_injective _
  have h1 : ∑ s ∈ Vf N, f (s + e μ) ^ 2 = ∑ s' ∈ (Vf N).image (fun s => s + e μ), f s' ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [h1]
  calc ∑ s' ∈ (Vf N).image (fun s => s + e μ), f s' ^ 2
      ≤ ∑ s' ∈ (Vf N).image (fun s => s + e μ) ∪ Vf N, f s' ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
    _ = ∑ s' ∈ Vf N, f s' ^ 2 := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        by_contra hne
        exact hx (hf x (fun h0 => hne (by rw [h0]; norm_num)))

theorem plaq_links_sum {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : Lat3.CSite N n) (Xt : Lat3.Link n → ℝ) :
    ∑ u ∈ plaqsOf N c, (Xt (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2) ^ 2 +
        Xt (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) ^ 2) ≤
      2 * ∑ μ, nsq (Xc N c Xt μ) := by
  unfold plaqsOf
  rw [Finset.sum_image]
  · dsimp only
    calc ∑ p ∈ bp N, (Xt (Lat3.shift (Lat3.planeDirs p.2).1 (iota N c p.1), (Lat3.planeDirs p.2).2) ^ 2 +
          Xt (Lat3.shift (Lat3.planeDirs p.2).2 (iota N c p.1), (Lat3.planeDirs p.2).1) ^ 2)
        = ∑ p ∈ bp N, (Xc N c Xt (Lat3.planeDirs p.2).2 (p.1 + e (Lat3.planeDirs p.2).1) ^ 2 +
            Xc N c Xt (Lat3.planeDirs p.2).1 (p.1 + e (Lat3.planeDirs p.2).2) ^ 2) := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have hp' := Finset.mem_filter.mp hp
          rw [Finset.mem_product] at hp'
          have hs := hp'.1.1
          have hne := Lat3.planeDirs_ne p.2
          obtain ⟨hμ, hν⟩ := hp'.2
          rw [← iota_add_e, ← iota_add_e,
            Xc_val c Xt (vf_add_e hs hμ) (by rw [e_ne hne.symm]; exact hν),
            Xc_val c Xt (vf_add_e hs hν) (by rw [e_ne hne]; exact hμ)]
      _ ≤ ∑ p ∈ Vf N ×ˢ (Finset.univ : Finset (Fin 3)),
            (Xc N c Xt (Lat3.planeDirs p.2).2 (p.1 + e (Lat3.planeDirs p.2).1) ^ 2 +
            Xc N c Xt (Lat3.planeDirs p.2).1 (p.1 + e (Lat3.planeDirs p.2).2) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ∑ I : Fin 3, (∑ s ∈ Vf N, Xc N c Xt (Lat3.planeDirs I).2 (s + e (Lat3.planeDirs I).1) ^ 2 +
            ∑ s ∈ Vf N, Xc N c Xt (Lat3.planeDirs I).1 (s + e (Lat3.planeDirs I).2) ^ 2) := by
          rw [Finset.sum_product, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun I _ => ?_)
          rw [Finset.sum_add_distrib]
      _ ≤ ∑ I : Fin 3, (nsq (Xc N c Xt (Lat3.planeDirs I).2) + nsq (Xc N c Xt (Lat3.planeDirs I).1)) := by
          refine Finset.sum_le_sum (fun I _ => add_le_add ?_ ?_)
          · exact sum_shift_le (fun s hs => by
              by_contra hh; exact hs (by simp [Xc, hh])) _
          · exact sum_shift_le (fun s hs => by
              by_contra hh; exact hs (by simp [Xc, hh])) _
      _ = 2 * ∑ μ, nsq (Xc N c Xt μ) := by
          simp [Fin.sum_univ_three, Lat3.planeDirs]; ring
  · rintro ⟨s, I⟩ hp ⟨s', I'⟩ hp' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have hs := (Finset.mem_filter.mp hp).1
    have hs' := (Finset.mem_filter.mp hp').1
    rw [Finset.mem_product] at hs hs'
    exact Prod.ext (iota_inj hN hd hge c hs.1 hs'.1 h1) rfl

end
end Cube
end UVLean
