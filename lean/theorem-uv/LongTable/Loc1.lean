/- Reply 19/20, Lemma 6.8 preparation: distances between cell points, stationarity, exponential weights.  No `sorry`. -/
import LongTable.Min6

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem cd_le_natAbs (n : ℕ) [NeZero n] (x : ℤ) : cd n (x : ZMod n) ≤ x.natAbs := by
  unfold cd
  set v := (x : ZMod n).valMinAbs with hv
  have hv' : (v : ZMod n) = (x : ZMod n) := ZMod.coe_valMinAbs _
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub v x n).mp hv'
  obtain ⟨k, hk⟩ := hdvd
  have h2 : v.natAbs ≤ n / 2 := ZMod.natAbs_valMinAbs_le _
  by_cases hk0 : k = 0
  · subst hk0
    have : x = v := by linarith
    rw [← this]
  · have hn : n ≤ (x - v).natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
      have : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
      nlinarith
    omega

theorem iota_diff {n : Lat3.Tor} {N : ℕ} (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) (c c' : CS n N) (s t : Site)
    (j : Fin 3) :
    iota N c s j - iota N c' t j =
      (((N : ℤ) * (c j - c' j).valMinAbs + (s j - t j) : ℤ) : ZMod (n j)) := by
  have hnj : n j = N * (n j / N) := (Nat.mul_div_cancel' (hd j)).symm
  have : NeZero (n j / N) := ⟨by have := hge j; omega⟩
  set a' : ℤ := (c j - c' j).valMinAbs
  have hcoe : ((a' : ℤ) : ZMod (n j / N)) = c j - c' j := ZMod.coe_valMinAbs _
  have h1 : ((((N : ℤ) * (((c j).val : ℤ) - ((c' j).val : ℤ))) : ℤ) : ZMod (n j)) =
      (((N : ℤ) * a' : ℤ) : ZMod (n j)) := by
    apply zmod_mulN hnj
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hcoe]
  unfold iota
  have h2 : ((((N * (c j).val : ℕ) : ℤ) + s j : ℤ) : ZMod (n j)) -
      ((((N * (c' j).val : ℕ) : ℤ) + t j : ℤ) : ZMod (n j)) =
      ((((N : ℤ) * (((c j).val : ℤ) - ((c' j).val : ℤ))) + (s j - t j) : ℤ) : ZMod (n j)) := by
    push_cast; ring
  rw [h2]
  push_cast at h1 ⊢
  rw [h1]

theorem dst_le_cells {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c c' : CS n N) {s t : Site} (hs : s ∈ Vf N) (ht : t ∈ Vf N) :
    dst (iota N c s) (iota N c' t) ≤ N * cdc c c' + N := by
  apply dst_le
  intro j
  have : NeZero (n j) := ⟨by have := hge j; have := Nat.div_mul_cancel (hd j); nlinarith⟩
  rw [iota_diff hd hge c c' s t j]
  refine (cd_le_natAbs _ _).trans ?_
  have hv := mem_Vf.mp hs j
  have hv' := mem_Vf.mp ht j
  have ha : ((c j - c' j).valMinAbs).natAbs ≤ cdc c c' := by
    have := Finset.le_sup (f := fun j => cd (n j / N) (c j - c' j)) (Finset.mem_univ j)
    exact this
  have hb : |(N : ℤ) * (c j - c' j).valMinAbs + (s j - t j)| ≤ N * cdc c c' + N := by
    have h1 : |(N : ℤ) * (c j - c' j).valMinAbs| ≤ N * cdc c c' := by
      rw [abs_mul, Nat.abs_cast]; push_cast
      exact mul_le_mul_of_nonneg_left (by rw [Int.abs_eq_natAbs]; exact_mod_cast ha) (by positivity)
    have h2 : |(s j - t j)| ≤ N := by rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hv'.1, hv'.2]
    calc _ ≤ |(N : ℤ) * (c j - c' j).valMinAbs| + |s j - t j| := abs_add_le _ _
      _ ≤ _ := by linarith
  have := Int.abs_eq_natAbs ((N : ℤ) * (c j - c' j).valMinAbs + (s j - t j))
  omega

theorem dst_ge_cells {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c c' : CS n N) {s t : Site} (hs : s ∈ Vf N) (ht : t ∈ Vf N) :
    N * cdc c c' ≤ dst (iota N c s) (iota N c' t) + N := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3)) ⟨0, Finset.mem_univ _⟩
    (fun j => cd (n j / N) (c j - c' j))
  have hnj : n j = N * (n j / N) := (Nat.mul_div_cancel' (hd j)).symm
  have : NeZero (n j) := ⟨by have := hge j; have := Nat.div_mul_cancel (hd j); nlinarith⟩
  have : NeZero (n j / N) := ⟨by have := hge j; omega⟩
  set a' : ℤ := (c j - c' j).valMinAbs with ha'
  have ha : a'.natAbs = cdc c c' := hj.symm
  have ha2 : a'.natAbs ≤ (n j / N) / 2 := ZMod.natAbs_valMinAbs_le _
  have hv := mem_Vf.mp hs j
  have hv' := mem_Vf.mp ht j
  refine le_trans ?_ (Nat.add_le_add_right (le_dst _ _ j) N)
  show N * cdc c c' ≤ cd (n j) (iota N c s j - iota N c' t j) + N
  rw [iota_diff hd hge c c' s t j]
  have hT : ((N * cdc c c' : ℕ) : ℤ) = |(N : ℤ) * a'| := by
    rw [abs_mul, Nat.abs_cast, Int.abs_eq_natAbs, ← ha]; push_cast; ring
  have h5 : |s j - t j| ≤ N := by rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hv'.1, hv'.2]
  have h6 := Int.abs_eq_natAbs ((N : ℤ) * a' + (s j - t j))
  have h4 : |(N : ℤ) * a'| ≤ |(N : ℤ) * a' + (s j - t j)| + |s j - t j| := by
    have := abs_sub ((N : ℤ) * a' + (s j - t j)) (s j - t j)
    rwa [add_sub_cancel_right] at this
  have h3 : |(N : ℤ) * a' + (s j - t j)| ≤ |(N : ℤ) * a'| + |s j - t j| := abs_add_le _ _
  have h2a : 2 * a'.natAbs ≤ n j / N := by omega
  have h7 : N * (2 * a'.natAbs) ≤ N * (n j / N) := Nat.mul_le_mul_left N h2a
  have h8 : 2 * (N * cdc c c') ≤ n j := by rw [← ha]; nlinarith
  have hn4 : (4 : ℤ) * N ≤ n j := by
    have := hge j; have h2 := Nat.div_mul_cancel (hd j)
    have : 4 * N ≤ n j := by nlinarith
    exact_mod_cast this
  have hb : N * cdc c c' - N ≤ cd (n j) ((((N : ℤ) * a' + (s j - t j) : ℤ)) : ZMod (n j)) := by
    generalize hTg : N * cdc c c' = T at hT h8 ⊢
    generalize hxg : (N : ℤ) * a' + (s j - t j) = x at h6 h4 h3 ⊢
    have hlo : (T : ℤ) - N ≤ (x.natAbs : ℤ) := by rw [← h6]; push_cast at *; linarith
    have hhi : (x.natAbs : ℤ) ≤ (T : ℤ) + N := by rw [← h6]; push_cast at *; linarith
    have h8' : (2 : ℤ) * T ≤ n j := by exact_mod_cast h8
    apply cd_ge_of_int
    · rcases le_total T N with h | h
      · rw [Nat.sub_eq_zero_of_le h]; exact Nat.zero_le _
      · have : (T - N : ℕ) ≤ x.natAbs := by zify [h]; linarith
        exact this
    · rcases le_total T N with h | h
      · rw [Nat.sub_eq_zero_of_le h]
        have : (x.natAbs : ℤ) ≤ n j := by
          have : (T : ℤ) ≤ N := by exact_mod_cast h
          linarith
        exact_mod_cast this
      · have : x.natAbs + (T - N : ℕ) ≤ n j := by zify [h]; linarith
        exact this
  have hT2 : N * cdc c c' ≤ (N * cdc c c' - N) + N := by
    generalize N * cdc c c' = T
    omega
  exact le_trans hT2 (Nat.add_le_add_right hb N)

/-- the weight `exp(-dst(·, z₀)/(N W))` is admissible -/
theorem weightOK_exp {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) {W : ℝ} (hW : 0 < W) (z0 : Lat3.Site n) :
    WeightOK N W (fun z => Real.exp (-(dst z z0 : ℝ) / (N * W))) := by
  have hNW : 0 < (N : ℝ) * W := by have : (0 : ℝ) < N := by exact_mod_cast hN
                                   positivity
  refine ⟨fun z => Real.exp_pos _, fun z z' => ?_⟩
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : (dst z z0 : ℝ) ≤ dst z z' + dst z' z0 := by exact_mod_cast dst_tri z z' z0
  have : (dst z z' : ℝ) = dst z' z := by rw [dst_symm]
  have key : (-(dst z' z0 : ℝ)) ≤ dst z z' + -(dst z z0 : ℝ) := by linarith
  calc _ ≤ ((dst z z' : ℝ) + -(dst z z0 : ℝ)) / (N * W) := div_le_div_of_nonneg_right key hNW.le
    _ = _ := by ring

/-- a minimiser is stationary: `⟨dB, m dA⟩ = 0` for every `B` with zero coarse sums on `Y` -/
theorem min_stat {n : Lat3.Tor} {N : ℕ} (Y : Finset (CS n N)) (a : CS n N × Fin 3 → ℝ)
    (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ) (hsym : ∀ u v, m u v = m v u)
    (hlow : ∀ F, 0 ≤ dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F))
    (Ab : Lat3.Link n → ℝ) (hAb : Feas N Y a Ab)
    (hmin : ∀ A, Feas N Y a A → qf N Y m Ab ≤ qf N Y m A) :
    ∀ B, Adm N Y Y B → dotP (plaqsY N Y) (dT B) (mulP (plaqsY N Y) m (dT Ab)) = 0 := by
  intro B hB
  exact stationary (plaqsY N Y) m hsym (dT Ab) (dT B) (hlow _) (fun t => by
    have := hmin _ (feas_add_adm hAb hB t)
    unfold qf at this
    rw [dT_add_smul] at this
    exact this)

end
end Cube
end UVLean
