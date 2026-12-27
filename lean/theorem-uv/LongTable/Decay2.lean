/- Reply 18, Lemma 6.5a (geometry 2): the weights and the Schur hypotheses.  No `sorry`. -/
import LongTable.Decay1
import LongTable.Dist

open Finset

namespace UVLean
namespace Cube
open Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- the weight condition of Lemma 6.5a -/
def WeightOK {n : Lat3.Tor} (N : ℕ) (W : ℝ) (w : Lat3.Site n → ℝ) : Prop :=
  (∀ z, 0 < w z) ∧ ∀ z z', w z' ≤ Real.exp ((dst z z' : ℝ) / (N * W)) * w z

theorem exp_le_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x - 1 ≤ 2 * x := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simp
  · have := Real.exp_bound_div_one_sub_of_interval' h (by linarith)
    have h2 : 1 / (1 - x) ≤ 1 + 2 * x := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith

theorem ratio_bound {a b E : ℝ} (ha : 0 < a) (hb : 0 < b) (hE : 1 ≤ E) (h1 : b ≤ E * a) (h2 : a ≤ E * b) :
    |a / b - 1| ≤ E - 1 := by
  rw [abs_le]; constructor
  · have : 1 / E ≤ a / b := by
      rw [div_le_div_iff₀ (by linarith) hb]; nlinarith
    have h3 : 1 - 1 / E ≤ E - 1 := by
      have : 1 / E ≤ 1 := by rw [div_le_one (by linarith)]; exact hE
      have h4 : E - 1 - (1 - 1 / E) = (E - 1) ^ 2 / E := by field_simp
      have : 0 ≤ (E - 1) ^ 2 / E := by positivity
      linarith
    linarith
  · have : a / b ≤ E := by rw [div_le_iff₀ hb]; linarith
    linarith

theorem weight_ratio {n : Lat3.Tor} {N : ℕ} {W : ℝ} {w : Lat3.Site n → ℝ} (hw : WeightOK N W w)
    (hN : 1 ≤ N) (hW : 1 ≤ W) (z z' : Lat3.Site n) (B : ℕ) (hB : dst z z' ≤ B)
    (hx : (B : ℝ) / (N * W) ≤ 1 / 2) :
    |w z / w z' - 1| ≤ 2 * ((B : ℝ) / (N * W)) := by
  have hNW : 0 < (N : ℝ) * W := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have hx0 : 0 ≤ (B : ℝ) / (N * W) := by positivity
  have hd : (dst z z' : ℝ) / (N * W) ≤ (B : ℝ) / (N * W) := by
    apply div_le_div_of_nonneg_right _ hNW.le
    exact_mod_cast hB
  have hE : Real.exp ((dst z z' : ℝ) / (N * W)) ≤ Real.exp ((B : ℝ) / (N * W)) := Real.exp_le_exp.mpr hd
  have hE1 : 1 ≤ Real.exp ((dst z z' : ℝ) / (N * W)) := Real.one_le_exp (by positivity)
  have h1 := hw.2 z z'
  have h2 := hw.2 z' z
  rw [dst_symm z' z] at h2
  have := ratio_bound (hw.1 z) (hw.1 z') hE1 h1 h2
  have h3 := exp_le_two hx0 hx
  linarith

/-- entries of a form with `κ⁻¹ ‖F‖² ≤ ⟨F, mF⟩ ≤ κ ‖F‖²` -/
theorem entry_bound {ι : Type*} [DecidableEq ι] (P : Finset ι) (m : ι → ι → ℝ) (κ : ℝ) (hκ : 1 ≤ κ)
    (hsym : ∀ u v, m u v = m v u) (hlow : ∀ F, κ⁻¹ * dotP P F F ≤ dotP P F (mulP P m F))
    (hup : ∀ F, dotP P F (mulP P m F) ≤ κ * dotP P F F) {u v : ι} (hu : u ∈ P) (hv : v ∈ P) :
    |m u v| ≤ κ := by
  have hκ0 : 0 < κ := by linarith
  have hpsd : ∀ G, 0 ≤ dotP P G (mulP P m G) := fun G =>
    le_trans (mul_nonneg (inv_nonneg.mpr hκ0.le) (dotP_self_nonneg P G)) (hlow G)
  have := q_cs P m κ hκ0.le hsym hpsd hup (fun x => if x = u then 1 else 0) (fun x => if x = v then 1 else 0)
  have e1 : dotP P (fun x => if x = u then (1:ℝ) else 0) (mulP P m (fun x => if x = v then (1:ℝ) else 0)) = m u v := by
    unfold dotP mulP
    rw [Finset.sum_eq_single u]
    · simp [Finset.sum_ite_eq', hv]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd hu h
  have e2 : ∀ t ∈ P, nrmP P (fun x => if x = t then (1:ℝ) else 0) = 1 := by
    intro t ht
    unfold nrmP dotP
    rw [Finset.sum_eq_single t]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd ht h
  rw [e1, e2 u hu, e2 v hv] at this
  simpa using this

theorem card_near {n : Lat3.Tor} [∀ i, NeZero (n i)] (P : Finset (Lat3.Site n × Fin 3)) (z : Lat3.Site n) (R : ℕ) :
    (P.filter (fun v => dst z v.1 ≤ R)).card ≤ 3 * (2 * R + 1) ^ 3 := by
  have h1 : P.filter (fun v => dst z v.1 ≤ R) ⊆
      (Finset.univ.filter (fun z' : Lat3.Site n => dst z z' ≤ R)) ×ˢ (Finset.univ : Finset (Fin 3)) := by
    intro v hv
    have := (Finset.mem_filter.mp hv).2
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩, Finset.mem_univ _⟩
  refine (Finset.card_le_card h1).trans ?_
  rw [Finset.card_product]
  have := ball_card z R
  simp only [Finset.card_univ, Fintype.card_fin]
  nlinarith

theorem schur_hyp {n : Lat3.Tor} [∀ i, NeZero (n i)] {N : ℕ} (hN : 1 ≤ N) (R : ℕ) (hR : 1 ≤ R) (hRN : R ^ 4 ≤ N)
    (W κ : ℝ) (hκ : 1 ≤ κ) (hW : 648 * κ ^ 2 ≤ W) {w : Lat3.Site n → ℝ} (hw : WeightOK N W w)
    (P : Finset (Lat3.Site n × Fin 3)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ)
    (hsym : ∀ u v, m u v = m v u) (hrange : ∀ u v, R < dst u.1 v.1 → m u v = 0)
    (hent : ∀ u ∈ P, ∀ v ∈ P, |m u v| ≤ κ) :
    (∀ u ∈ P, ∑ v ∈ P, |m u v * (w u.1 / w v.1 - 1)| ≤ 162 * κ / W) ∧
    (∀ v ∈ P, ∑ u ∈ P, |m u v * (w u.1 / w v.1 - 1)| ≤ 162 * κ / W) := by
  have hκ0 : 0 < κ := by linarith
  have hW1 : 1 ≤ W := by nlinarith
  have hW0 : 0 < W := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRNr : (R : ℝ) ^ 4 ≤ N := by exact_mod_cast hRN
  have hNW : 0 < (N : ℝ) * W := by positivity
  -- the relative size of the distance
  have hx : (R : ℝ) / (N * W) ≤ 1 / 2 := by
    rw [div_le_iff₀ hNW]
    have : (R : ℝ) ≤ N := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1) hRr 3, sq_nonneg (R : ℝ),
      mul_le_mul_of_nonneg_left hRr (by positivity : (0:ℝ) ≤ (R:ℝ)^3)]
    have hW2 : (2 : ℝ) ≤ W := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hW2 (by linarith : (0:ℝ) ≤ N)]
  -- pointwise bound
  have hpt : ∀ u ∈ P, ∀ v ∈ P,
      |m u v * (w u.1 / w v.1 - 1)| ≤ if dst u.1 v.1 ≤ R then κ * (2 * ((R : ℝ) / (N * W))) else 0 := by
    intro u hu v hv
    by_cases h : dst u.1 v.1 ≤ R
    · rw [if_pos h, abs_mul]
      exact mul_le_mul (hent u hu v hv) (weight_ratio hw hN hW1 u.1 v.1 R h hx) (abs_nonneg _) hκ0.le
    · rw [if_neg h, hrange u v (by omega)]; simp
  have hcnt : κ * (2 * ((R : ℝ) / (N * W))) * ((3 * (2 * R + 1) ^ 3 : ℕ) : ℝ) ≤ 162 * κ / W := by
    push_cast
    have h27 : ((2 : ℝ) * R + 1) ^ 3 ≤ 27 * R ^ 3 := by
      have : (2 : ℝ) * R + 1 ≤ 3 * R := by linarith
      calc ((2 : ℝ) * R + 1) ^ 3 ≤ (3 * R) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
        _ = 27 * R ^ 3 := by ring
    have e : κ * (2 * ((R : ℝ) / (N * W))) * (3 * (2 * R + 1) ^ 3) =
        6 * κ * (R : ℝ) * ((2 * (R:ℝ) + 1) ^ 3) / (N * W) := by field_simp; norm_num
    rw [e, div_le_div_iff₀ hNW hW0]
    have : 6 * κ * (R : ℝ) * ((2 * (R:ℝ) + 1) ^ 3) ≤ 162 * κ * (R:ℝ) ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left h27 (by positivity : (0:ℝ) ≤ 6 * κ * R)]
    nlinarith [mul_le_mul_of_nonneg_right hRNr (by positivity : (0:ℝ) ≤ 162 * κ * W)]
  have hrow : ∀ u ∈ P, ∑ v ∈ P, |m u v * (w u.1 / w v.1 - 1)| ≤ 162 * κ / W := by
    intro u hu
    calc ∑ v ∈ P, |m u v * (w u.1 / w v.1 - 1)|
        ≤ ∑ v ∈ P, (if dst u.1 v.1 ≤ R then κ * (2 * ((R : ℝ) / (N * W))) else 0) :=
          Finset.sum_le_sum (fun v hv => hpt u hu v hv)
      _ = ((P.filter (fun v => dst u.1 v.1 ≤ R)).card : ℝ) * (κ * (2 * ((R : ℝ) / (N * W)))) := by
          rw [← Finset.sum_filter]; simp
      _ ≤ ((3 * (2 * R + 1) ^ 3 : ℕ) : ℝ) * (κ * (2 * ((R : ℝ) / (N * W)))) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast card_near P u.1 R
          · positivity
      _ ≤ 162 * κ / W := by linarith
  refine ⟨hrow, ?_⟩
  intro v hv
  calc ∑ u ∈ P, |m u v * (w u.1 / w v.1 - 1)|
      ≤ ∑ u ∈ P, (if dst v.1 u.1 ≤ R then κ * (2 * ((R : ℝ) / (N * W))) else 0) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        rw [dst_symm v.1 u.1]
        exact hpt u hu v hv
    _ = ((P.filter (fun u => dst v.1 u.1 ≤ R)).card : ℝ) * (κ * (2 * ((R : ℝ) / (N * W)))) := by
        rw [← Finset.sum_filter]; simp
    _ ≤ ((3 * (2 * R + 1) ^ 3 : ℕ) : ℝ) * (κ * (2 * ((R : ℝ) / (N * W)))) := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast card_near P v.1 R
        · positivity
    _ ≤ 162 * κ / W := by linarith

end
end Cube
end UVLean
