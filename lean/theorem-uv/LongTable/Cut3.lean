/- Reply 18, Lemma 6.5b (3): local lemmas for the cut-off. -/
import LongTable.Cut2

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem r_formula_gen {n : Lat3.Tor} (g : Lat3.Site n → ℝ) (Xt : Lat3.Link n → ℝ) (u : Lat3.Site n × Fin 3) :
    dT (fun l => g l.1 * Xt l) u - g u.1 * dT Xt u =
      (g (Lat3.shift (Lat3.planeDirs u.2).1 u.1) - g u.1) * Xt (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2)
      - (g (Lat3.shift (Lat3.planeDirs u.2).2 u.1) - g u.1) * Xt (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) := by
  unfold dT
  simp only
  ring

theorem plaq_sites {n : Lat3.Tor} {N : ℕ} (c : CS n N) {u : Lat3.Site n × Fin 3} (hu : u ∈ plaqsOf N c) :
    ∃ s s1 s2 : Site, s ∈ Vf N ∧ s1 ∈ Vf N ∧ s2 ∈ Vf N ∧ u.1 = iota N c s ∧
      Lat3.shift (Lat3.planeDirs u.2).1 u.1 = iota N c s1 ∧ Lat3.shift (Lat3.planeDirs u.2).2 u.1 = iota N c s2 := by
  unfold plaqsOf at hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  have hp' := Finset.mem_filter.mp hp
  have hs := (Finset.mem_product.mp hp'.1).1
  obtain ⟨hμ, hν⟩ := hp'.2
  refine ⟨p.1, p.1 + e (Lat3.planeDirs p.2).1, p.1 + e (Lat3.planeDirs p.2).2, hs, vf_add_e hs hμ, vf_add_e hs hν,
    rfl, ?_, ?_⟩
  · simp only; rw [iota_add_e]
  · simp only; rw [iota_add_e]

theorem cell_cut {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (g : Lat3.Site n → ℝ) (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1)
    (hgl : ∀ z z', dst z z' ≤ 1 → |g z' - g z| ≤ 1 / N) (c : CS n N) (Xt : Lat3.Link n → ℝ) :
    ∑ u ∈ plaqsOf N c, (dT (fun l => g l.1 * Xt l) u - dT Xt u) ^ 2 ≤
      2 * ∑ u ∈ plaqsOf N c, dT Xt u ^ 2 + 8 / (N : ℝ) ^ 2 * ∑ μ, nsq (Xc N c Xt μ) := by
  have hn : ∀ i, 4 ≤ n i := by
    intro i
    have h1 := hge i
    have h2 : 4 * N ≤ n i / N * N := Nat.mul_le_mul_right N h1
    have h3 : n i / N * N = n i := Nat.div_mul_cancel (hd i)
    omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq : 0 ≤ 4 / (N : ℝ) ^ 2 := by positivity
  calc ∑ u ∈ plaqsOf N c, (dT (fun l => g l.1 * Xt l) u - dT Xt u) ^ 2
      ≤ ∑ u ∈ plaqsOf N c, (2 * dT Xt u ^ 2 + 4 / (N : ℝ) ^ 2 *
        (Xt (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2) ^ 2 +
         Xt (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) ^ 2)) := by
        refine Finset.sum_le_sum (fun u _ => ?_)
        have hf := r_formula_gen g Xt u
        set μ := (Lat3.planeDirs u.2).1
        set ν := (Lat3.planeDirs u.2).2
        set X1 := Xt (Lat3.shift μ u.1, ν)
        set X2 := Xt (Lat3.shift ν u.1, μ)
        set D := dT Xt u
        have ha := hgl u.1 (Lat3.shift μ u.1) (by rw [dst_symm]; exact dst_shift hn μ u.1)
        have hb := hgl u.1 (Lat3.shift ν u.1) (by rw [dst_symm]; exact dst_shift hn ν u.1)
        set a := g (Lat3.shift μ u.1) - g u.1
        set b := g (Lat3.shift ν u.1) - g u.1
        have hdiff : dT (fun l => g l.1 * Xt l) u - D = (g u.1 - 1) * D + (a * X1 - b * X2) := by
          linarith
        rw [hdiff]
        have hgz : |g u.1 - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hg0 u.1, hg1 u.1]
        have h1 : ((g u.1 - 1) * D) ^ 2 ≤ D ^ 2 := by
          rw [mul_pow]
          have : (g u.1 - 1) ^ 2 ≤ 1 := by
            have := sq_le_one_iff_abs_le_one (g u.1 - 1) |>.mpr hgz
            exact this
          nlinarith [sq_nonneg D]
        have hN2 : 0 < (N : ℝ) := by linarith
        have h2 : a ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
          have := sq_le_sq' (by linarith [(abs_le.mp ha).1] : -(1 / (N : ℝ)) ≤ a) (abs_le.mp ha).2
          calc a ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := this
            _ = 1 / (N : ℝ) ^ 2 := by rw [div_pow, one_pow]
        have h3 : b ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
          have := sq_le_sq' (by linarith [(abs_le.mp hb).1] : -(1 / (N : ℝ)) ≤ b) (abs_le.mp hb).2
          calc b ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := this
            _ = 1 / (N : ℝ) ^ 2 := by rw [div_pow, one_pow]
        have h4 : (a * X1 - b * X2) ^ 2 ≤ 2 * (a ^ 2 * X1 ^ 2) + 2 * (b ^ 2 * X2 ^ 2) := by
          nlinarith [sq_nonneg (a * X1 + b * X2)]
        have h5 : a ^ 2 * X1 ^ 2 ≤ 1 / (N : ℝ) ^ 2 * X1 ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        have h6 : b ^ 2 * X2 ^ 2 ≤ 1 / (N : ℝ) ^ 2 * X2 ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        have h7 : ((g u.1 - 1) * D + (a * X1 - b * X2)) ^ 2 ≤
            2 * ((g u.1 - 1) * D) ^ 2 + 2 * (a * X1 - b * X2) ^ 2 := by
          nlinarith [sq_nonneg ((g u.1 - 1) * D - (a * X1 - b * X2))]
        have e1 : 4 / (N : ℝ) ^ 2 * (X1 ^ 2 + X2 ^ 2) = 4 * (1 / (N : ℝ) ^ 2 * X1 ^ 2) + 4 * (1 / (N : ℝ) ^ 2 * X2 ^ 2) := by
          ring
        rw [e1]
        nlinarith
    _ = 2 * ∑ u ∈ plaqsOf N c, dT Xt u ^ 2 + 4 / (N : ℝ) ^ 2 *
        ∑ u ∈ plaqsOf N c, (Xt (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2) ^ 2 +
         Xt (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * ∑ u ∈ plaqsOf N c, dT Xt u ^ 2 + 4 / (N : ℝ) ^ 2 * (2 * ∑ μ, nsq (Xc N c Xt μ)) := by
        gcongr
        exact plaq_links_sum hN hd hge c Xt
    _ = _ := by ring

theorem cut_far {n : Lat3.Tor} {N : ℕ} (g : Lat3.Site n → ℝ) (c : CS n N) (Xt : Lat3.Link n → ℝ)
    (hg : ∀ s ∈ Vf N, g (iota N c s) = 1) {u : Lat3.Site n × Fin 3} (hu : u ∈ plaqsOf N c) :
    dT (fun l => g l.1 * Xt l) u = dT Xt u := by
  obtain ⟨s, s1, s2, hs, hs1, hs2, h0, h1, h2⟩ := plaq_sites c hu
  have := r_formula_gen g Xt u
  rw [h1, h2, h0, hg s hs, hg s1 hs1, hg s2 hs2] at this
  simp only [sub_self, zero_mul, sub_zero, one_mul] at this
  linarith

theorem zeta_far {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Z : Finset (CS n N)) (c : CS n N) (h : ∀ c' ∈ Z, 3 ≤ cdc c c') {s : Site} (hs : s ∈ Vf N) :
    zeta N Z (iota N c s) = 1 :=
  zeta_eq_one hN Z _ (fun c' hc' t ht => far_dst hN hd hge (h c' hc') hs ht)

theorem zeta_lip' {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (Z : Finset (CS n N)) (z z' : Lat3.Site n)
    (h : dst z z' ≤ 1) : |zeta N Z z' - zeta N Z z| ≤ 1 / N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (dst z z' : ℝ) / N ≤ 1 / N := by
    apply div_le_div_of_nonneg_right _ (by linarith); exact_mod_cast h
  have a1 := zeta_lip hN Z z z'
  have a2 := zeta_lip hN Z z' z
  rw [dst_symm z' z] at a2
  rw [abs_le]; constructor <;> linarith

end
end Cube
end UVLean
