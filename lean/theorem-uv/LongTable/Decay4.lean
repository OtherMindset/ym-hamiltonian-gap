/- Reply 18, Lemma 6.5a (geometry 4): summing the remainder over the plaquettes of `Y`. -/
import LongTable.Decay3

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem wle {n : Lat3.Tor} {N : ℕ} {W : ℝ} {w : Lat3.Site n → ℝ} (hw : WeightOK N W w)
    (hN : 1 ≤ N) (hW : 4 ≤ W) {z z' : Lat3.Site n} (h : dst z z' ≤ 2 * N) :
    w z' ≤ 2 * w z := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNW : 0 < (N : ℝ) * W := by positivity
  have hx0 : 0 ≤ (dst z z' : ℝ) / (N * W) := by positivity
  have hx1 : (dst z z' : ℝ) / (N * W) ≤ 1 / 2 := by
    rw [div_le_iff₀ hNW]
    have : (dst z z' : ℝ) ≤ 2 * N := by exact_mod_cast h
    nlinarith
  have := exp_le_two hx0 hx1
  have h2 : Real.exp ((dst z z' : ℝ) / (N * W)) ≤ 2 := by linarith
  calc w z' ≤ Real.exp ((dst z z' : ℝ) / (N * W)) * w z := hw.2 z z'
    _ ≤ 2 * w z := mul_le_mul_of_nonneg_right h2 (hw.1 z).le

theorem wsq_le {n : Lat3.Tor} {N : ℕ} {W : ℝ} {w : Lat3.Site n → ℝ} (hw : WeightOK N W w)
    (hN : 1 ≤ N) (hW : 4 ≤ W) {z z' : Lat3.Site n} (h : dst z z' ≤ 2 * N) :
    w z' ^ 2 ≤ 4 * w z ^ 2 := by
  have := wle hw hN hW h
  have h0 := (hw.1 z').le
  nlinarith

theorem zero_mem_Vf (N : ℕ) : (0 : Site) ∈ Vf N := by
  rw [mem_Vf]; intro i; simp

theorem touch_symm {n : Lat3.Tor} {N : ℕ} {c c' : CS n N} (h : Touch c c') : Touch c' c := by
  intro j
  rcases h j with h | h | h
  · left; exact h.symm
  · right; right; rw [h]; ring
  · right; left; rw [h]; ring

theorem touch_card {n : Lat3.Tor} {N : ℕ} (Y : Finset (CS n N)) (c' : CS n N) :
    (Y.filter (fun c => Touch c c')).card ≤ 27 := by
  have hsub : Y.filter (fun c => Touch c c') ⊆
      Fintype.piFinset (fun j : Fin 3 => ({c' j, c' j + 1, c' j - 1} : Finset (ZMod (n j / N)))) := by
    intro c hc
    have ht := touch_symm (Finset.mem_filter.mp hc).2
    rw [Fintype.mem_piFinset]
    intro j
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ht j
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  rw [Fin.prod_univ_three]
  have : ∀ j : Fin 3, ({c' j, c' j + 1, c' j - 1} : Finset (ZMod (n j / N))).card ≤ 3 := by
    intro j
    exact (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le (c' j + 1) ({c' j - 1} : Finset (ZMod (n j / N)))
      simp at this ⊢; omega)
  calc _ ≤ 3 * 3 * 3 := by
        have h0 := this 0; have h1 := this 1; have h2 := this 2
        exact Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
    _ = 27 := by norm_num

theorem plaqsOf_dst {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) {u : Lat3.Site n × Fin 3} (hu : u ∈ plaqsOf N c) :
    dst (iota N c 0) u.1 ≤ 2 * N := by
  unfold plaqsOf at hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  have hs := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [dst_symm]
  exact dst_cells hN hd hge (fun j => Or.inl rfl) (zero_mem_Vf N) hs

theorem cell_r {n : Lat3.Tor} {N : ℕ} {W : ℝ} {w : Lat3.Site n → ℝ} (hw : WeightOK N W w)
    (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) (hW : 4 ≤ W)
    (c : CS n N) (Xt : Lat3.Link n → ℝ) :
    ∑ u ∈ plaqsOf N c, ((dT (fun l => w l.1 ^ 2 * Xt l) u - w u.1 ^ 2 * dT Xt u) / w u.1) ^ 2 ≤
      256 * w (iota N c 0) ^ 2 / ((N : ℝ) * W) ^ 2 * ∑ μ, nsq (Xc N c Xt μ) := by
  have hn : ∀ i, 4 ≤ n i := by
    intro i
    have h1 := hge i
    have h2 : 4 * N ≤ n i / N * N := Nat.mul_le_mul_right N h1
    have h3 : n i / N * N = n i := Nat.div_mul_cancel (hd i)
    omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNW : 0 < (N : ℝ) * W := by positivity
  have hq : 0 ≤ 32 / ((N : ℝ) * W) ^ 2 := by positivity
  calc _ ≤ ∑ u ∈ plaqsOf N c, 4 * w (iota N c 0) ^ 2 * (32 / ((N : ℝ) * W) ^ 2) *
        (Xt (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2) ^ 2 +
         Xt (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) ^ 2) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        refine (r_pointwise hw hN hn (by linarith) Xt u).trans ?_
        have h4 := wsq_le hw hN hW (plaqsOf_dst hN hd hge c hu)
        have hs : 0 ≤ Xt (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2) ^ 2 +
         Xt (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) ^ 2 := by positivity
        have : w u.1 ^ 2 * (32 / ((N : ℝ) * W) ^ 2) ≤ 4 * w (iota N c 0) ^ 2 * (32 / ((N : ℝ) * W) ^ 2) :=
          mul_le_mul_of_nonneg_right h4 hq
        nlinarith
    _ = 4 * w (iota N c 0) ^ 2 * (32 / ((N : ℝ) * W) ^ 2) *
        ∑ u ∈ plaqsOf N c, (Xt (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2) ^ 2 +
         Xt (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * w (iota N c 0) ^ 2 * (32 / ((N : ℝ) * W) ^ 2) * (2 * ∑ μ, nsq (Xc N c Xt μ)) := by
        apply mul_le_mul_of_nonneg_left (plaq_links_sum hN hd hge c Xt)
        have := (hw.1 (iota N c 0)).le
        positivity
    _ = _ := by field_simp; ring

theorem r_sum {n : Lat3.Tor} {N : ℕ} {W : ℝ} {w : Lat3.Site n → ℝ} (hw : WeightOK N W w)
    (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) (hW : 4 ≤ W)
    (Y : Finset (CS n N)) (X Xt : Lat3.Link n → ℝ) (C L : ℝ) (hC0 : 0 ≤ C) (hL0 : 0 ≤ L)
    (hC : ∀ c ∈ Y, ∑ μ, nsq (Xc N c Xt μ) ≤ C * L * (N : ℝ) ^ 2 * Ssum Y X c)
    (hXt : ∀ u, dT Xt u = dT X u) :
    ∑ u ∈ plaqsY N Y, ((dT (fun l => w l.1 ^ 2 * Xt l) u - w u.1 ^ 2 * dT Xt u) / w u.1) ^ 2 ≤
      221184 * C * L / W ^ 2 * ∑ u ∈ plaqsY N Y, w u.1 ^ 2 * dT X u ^ 2 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hW0 : 0 < W := by linarith
  have hK : 0 ≤ 256 * C * L / W ^ 2 := by positivity
  set g : Lat3.Site n × Fin 3 → ℝ :=
    fun u => ((dT (fun l => w l.1 ^ 2 * Xt l) u - w u.1 ^ 2 * dT Xt u) / w u.1) ^ 2 with hg
  have h1 : ∑ u ∈ plaqsY N Y, g u ≤ ∑ c ∈ Y, ∑ u ∈ plaqsOf N c, g u :=
    (plaq_cover hN hd hge Y g (fun a => sq_nonneg _)).1
  have h2 : ∀ c ∈ Y, ∑ u ∈ plaqsOf N c, g u ≤
      256 * C * L / W ^ 2 * (w (iota N c 0) ^ 2 * Ssum Y X c) := by
    intro c hc
    refine (cell_r hw hN hd hge hW c Xt).trans ?_
    have hw2 : 0 ≤ 256 * w (iota N c 0) ^ 2 / ((N : ℝ) * W) ^ 2 := by
      have := (hw.1 (iota N c 0)).le; positivity
    refine (mul_le_mul_of_nonneg_left (hC c hc) hw2).trans (le_of_eq ?_)
    field_simp
  have h3 : ∑ c ∈ Y, w (iota N c 0) ^ 2 * Ssum Y X c ≤
      108 * ∑ c ∈ Y, w (iota N c 0) ^ 2 * Ener N (Xc N c X) := by
    have e1 : ∀ c, w (iota N c 0) ^ 2 * Ssum Y X c =
        ∑ c' ∈ Y, if Touch c c' then w (iota N c 0) ^ 2 * Ener N (Xc N c' X) else 0 := by
      intro c
      unfold Ssum
      rw [Finset.mul_sum, Finset.sum_filter]
    simp_rw [e1]
    calc ∑ c ∈ Y, ∑ c' ∈ Y, (if Touch c c' then w (iota N c 0) ^ 2 * Ener N (Xc N c' X) else 0)
        ≤ ∑ c ∈ Y, ∑ c' ∈ Y, (if Touch c c' then 4 * (w (iota N c' 0) ^ 2 * Ener N (Xc N c' X)) else 0) := by
          refine Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun c' _ => ?_))
          split_ifs with ht
          · have hdd : dst (iota N c' 0) (iota N c 0) ≤ 2 * N :=
              dst_cells hN hd hge ht (zero_mem_Vf N) (zero_mem_Vf N)
            have := wsq_le hw hN hW hdd
            have hE := Ener_nonneg N (Xc N c' X)
            nlinarith
          · exact le_refl _
      _ = ∑ c' ∈ Y, ∑ c ∈ Y, (if Touch c c' then 4 * (w (iota N c' 0) ^ 2 * Ener N (Xc N c' X)) else 0) :=
          Finset.sum_comm
      _ ≤ ∑ c' ∈ Y, 27 * (4 * (w (iota N c' 0) ^ 2 * Ener N (Xc N c' X))) := by
          refine Finset.sum_le_sum (fun c' _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Y.filter (fun c => Touch c c')).card : ℝ) ≤ 27 := by
            exact_mod_cast touch_card Y c'
          have h0 : 0 ≤ 4 * (w (iota N c' 0) ^ 2 * Ener N (Xc N c' X)) := by
            have := Ener_nonneg N (Xc N c' X); positivity
          exact mul_le_mul_of_nonneg_right hcard h0
      _ = 108 * ∑ c ∈ Y, w (iota N c 0) ^ 2 * Ener N (Xc N c X) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun c _ => by ring)
  have h4 : ∑ c ∈ Y, w (iota N c 0) ^ 2 * Ener N (Xc N c X) ≤
      8 * ∑ u ∈ plaqsY N Y, w u.1 ^ 2 * dT X u ^ 2 := by
    have e : ∀ c ∈ Y, w (iota N c 0) ^ 2 * Ener N (Xc N c X) ≤
        4 * ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * dT X u ^ 2 := by
      intro c _
      rw [plaq_norm hN hd hge, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun u hu => ?_)
      have hdd : dst u.1 (iota N c 0) ≤ 2 * N := by
        rw [dst_symm]; exact plaqsOf_dst hN hd hge c hu
      have := wsq_le hw hN hW hdd
      have h0 := sq_nonneg (dT X u)
      nlinarith
    calc _ ≤ ∑ c ∈ Y, 4 * ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * dT X u ^ 2 := Finset.sum_le_sum e
      _ = 4 * ∑ c ∈ Y, ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * dT X u ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 4 * (2 * ∑ u ∈ plaqsY N Y, w u.1 ^ 2 * dT X u ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact (plaq_cover hN hd hge Y (fun u => w u.1 ^ 2 * dT X u ^ 2)
            (fun a => mul_nonneg (sq_nonneg _) (sq_nonneg _))).2
      _ = _ := by ring
  calc ∑ u ∈ plaqsY N Y, g u ≤ ∑ c ∈ Y, ∑ u ∈ plaqsOf N c, g u := h1
    _ ≤ ∑ c ∈ Y, 256 * C * L / W ^ 2 * (w (iota N c 0) ^ 2 * Ssum Y X c) := Finset.sum_le_sum h2
    _ = 256 * C * L / W ^ 2 * ∑ c ∈ Y, w (iota N c 0) ^ 2 * Ssum Y X c := by rw [Finset.mul_sum]
    _ ≤ 256 * C * L / W ^ 2 * (108 * (8 * ∑ u ∈ plaqsY N Y, w u.1 ^ 2 * dT X u ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        have := mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 108)
        linarith
    _ = _ := by ring

end
end Cube
end UVLean
