/- Lemma 6.8 (ii): the lattice sum  Σ_c exp(−cdc c c₀ / W) ≤ (7W)³.  No `sorry`. -/
import LongTable.Loc14

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem card_cd_le_two (K : ℕ) [NeZero K] (k : ℕ) :
    (Finset.univ.filter (fun a : ZMod K => cd K a = k)).card ≤ 2 := by
  have hsub : Finset.univ.filter (fun a : ZMod K => cd K a = k) ⊆ {((k : ℤ) : ZMod K), ((-(k : ℤ) : ℤ) : ZMod K)} := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have h := ha.2
    unfold cd at h
    have h2 : a.valMinAbs = (k : ℤ) ∨ a.valMinAbs = -(k : ℤ) := by omega
    have h3 : a = ((a.valMinAbs : ℤ) : ZMod K) := (ZMod.coe_valMinAbs a).symm
    rcases h2 with h2 | h2
    · simp only [Finset.mem_insert, Finset.mem_singleton]; left; rw [h3, h2]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; right; rw [h3, h2]
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _) |>.trans (by simp)

theorem sum1d_zero (K : ℕ) [NeZero K] (W : ℝ) (hW : 2 ≤ W) :
    ∑ a : ZMod K, Real.exp (-(cd K a : ℝ) / (3 * W)) ≤ 7 * W := by
  set q : ℝ := Real.exp (-(1 / (3 * W))) with hq
  have hW0 : 0 < W := by linarith
  have hq0 : 0 < q := Real.exp_pos _
  have hx : 0 < 1 / (3 * W) := by positivity
  have hq1 : q < 1 := by rw [hq]; simpa using Real.exp_lt_exp.mpr (show -(1 / (3 * W)) < 0 by linarith)
  have hterm : ∀ k : ℕ, Real.exp (-(k : ℝ) / (3 * W)) = q ^ k := by
    intro k; rw [hq, ← Real.exp_nat_mul]; congr 1; field_simp
  have hmaps : ∀ a ∈ (Finset.univ : Finset (ZMod K)), cd K a ∈ Finset.range (K + 1) := by
    intro a _
    rw [Finset.mem_range]
    unfold cd
    have h1 := ZMod.natAbs_valMinAbs_le a
    have : K / 2 ≤ K := Nat.div_le_self _ _
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k ∈ Finset.range (K + 1),
      ∑ a ∈ Finset.univ.filter (fun a : ZMod K => cd K a = k), Real.exp (-(cd K a : ℝ) / (3 * W)) ≤ 2 * q ^ k := by
    intro k _
    have : ∑ a ∈ Finset.univ.filter (fun a : ZMod K => cd K a = k), Real.exp (-(cd K a : ℝ) / (3 * W)) =
        (Finset.univ.filter (fun a : ZMod K => cd K a = k)).card * q ^ k := by
      rw [Finset.sum_congr rfl (g := fun _ => q ^ k)]
      · simp
      · intro a ha; rw [Finset.mem_filter] at ha; rw [ha.2, hterm]
    rw [this]
    have := card_cd_le_two K k
    have h2 : ((Finset.univ.filter (fun a : ZMod K => cd K a = k)).card : ℝ) ≤ 2 := by exact_mod_cast this
    nlinarith [pow_pos hq0 k]
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.range (K + 1), q ^ k ≤ 1 / (1 - q) := by
    have h := geom_sum_mul_neg q (K + 1)
    have hpos : 0 < 1 - q := by linarith
    rw [le_div_iff₀ hpos]
    nlinarith [pow_pos hq0 (K + 1)]
  have hq' : 1 / (1 - q) ≤ 1 + 3 * W := by
    have he : 1 / (3 * W) + 1 ≤ Real.exp (1 / (3 * W)) := Real.add_one_le_exp _
    have hq2 : q * Real.exp (1 / (3 * W)) = 1 := by
      rw [hq, ← Real.exp_add]; simp
    have hpos : 0 < 1 - q := by linarith
    rw [div_le_iff₀ hpos]
    have : q * (1 / (3 * W) + 1) ≤ 1 := by
      calc q * (1 / (3 * W) + 1) ≤ q * Real.exp (1 / (3 * W)) := by gcongr
        _ = 1 := hq2
    have h3 : (1 + 3 * W) * (1 - q) = 1 + 3 * W - (1 + 3 * W) * q := by ring
    have h4 : (1 + 3 * W) * q = 3 * W * (q * (1 / (3 * W) + 1)) := by field_simp
    rw [h3, h4]
    nlinarith
  nlinarith

theorem sum1d (K : ℕ) [NeZero K] (W : ℝ) (hW : 2 ≤ W) (b : ZMod K) :
    ∑ a : ZMod K, Real.exp (-(cd K (a - b) : ℝ) / (3 * W)) ≤ 7 * W := by
  exact le_trans (le_of_eq (Fintype.sum_equiv (Equiv.subRight b) _ _ (fun a => rfl))) (sum1d_zero K W hW)

theorem lat_sum {n : Lat3.Tor} {N : ℕ} [∀ j, NeZero (n j / N)] (c₀ : CS n N) (W : ℝ) (hW : 2 ≤ W) :
    ∑ c : CS n N, Real.exp (-(cdc c c₀ : ℝ) / W) ≤ (7 * W) ^ 3 := by
  have hW0 : 0 < W := by linarith
  have h1 : ∀ c : CS n N, Real.exp (-(cdc c c₀ : ℝ) / W) ≤
      ∏ j : Fin 3, Real.exp (-(cd (n j / N) (c j - c₀ j) : ℝ) / (3 * W)) := by
    intro c
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hd : ∀ j : Fin 3, (cd (n j / N) (c j - c₀ j) : ℝ) ≤ cdc c c₀ := by
      intro j
      exact_mod_cast Finset.le_sup (f := fun j => cd (n j / N) (c j - c₀ j)) (Finset.mem_univ j)
    have : ∑ j : Fin 3, (-(cd (n j / N) (c j - c₀ j) : ℝ) / (3 * W)) =
        -(∑ j : Fin 3, (cd (n j / N) (c j - c₀ j) : ℝ)) / (3 * W) := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [this]
    have hs : ∑ j : Fin 3, (cd (n j / N) (c j - c₀ j) : ℝ) ≤ 3 * cdc c c₀ := by
      calc _ ≤ ∑ j : Fin 3, (cdc c c₀ : ℝ) := Finset.sum_le_sum (fun j _ => hd j)
        _ = 3 * cdc c c₀ := by simp
    have h3 : -(cdc c c₀ : ℝ) / W = -(3 * (cdc c c₀ : ℝ)) / (3 * W) := by field_simp
    rw [h3]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine (Finset.sum_le_sum (fun c _ => h1 c)).trans ?_
  have h2 : ∑ c : CS n N, ∏ j : Fin 3, Real.exp (-(cd (n j / N) (c j - c₀ j) : ℝ) / (3 * W)) =
      ∏ j : Fin 3, ∑ a : ZMod (n j / N), Real.exp (-(cd (n j / N) (a - c₀ j) : ℝ) / (3 * W)) := by
    rw [Finset.prod_univ_sum]
    simp [Fintype.piFinset_univ]
  rw [h2]
  calc ∏ j : Fin 3, ∑ a : ZMod (n j / N), Real.exp (-(cd (n j / N) (a - c₀ j) : ℝ) / (3 * W))
      ≤ ∏ j : Fin 3, (7 * W) := Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg (fun a _ => (Real.exp_pos _).le))
        (fun j _ => sum1d (n j / N) W hW (c₀ j))
    _ = (7 * W) ^ 3 := by simp

end
end Cube
end UVLean
