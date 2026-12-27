/- Reply 18, Lemma 6.6 (iv): upper bound and assembly.  No `sorry`. -/
import LongTable.Min3

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem face_sum_eq {n : Lat3.Tor} {N : ℕ} (c : CS n N) (g : CS n N × Fin 3 → ℝ) :
    ∑ y : Fin 3 × Bool, g (gf (c, y)) = ∑ I : Fin 3, (g (c, I) + g (cshift (normal I) c, I)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  simp [gf, Fintype.sum_bool, add_comm]

/-- (iv), upper bound: the interpolation has energy at most `3κ ‖dA'‖²_Y` -/
theorem upper_bound {n : Lat3.Tor} {N : ℕ} (hN2 : 2 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) (κ : ℝ)
    (hκ : 1 ≤ κ) (Y : Finset (CS n N)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ)
    (hup : ∀ F, dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F) ≤ κ * dotP (plaqsY N Y) F F)
    (A' : CS n N × Fin 3 → ℝ) :
    qf N Y m (Atil N (fun e => Real.sqrt N * A' e)) ≤ 3 * κ * nrmY Y A' := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hκ0 : 0 < κ := by linarith
  set a : CS n N × Fin 3 → ℝ := fun e => Real.sqrt N * A' e with ha
  set Z := plaqsY N Y with hZ
  have e1 : dotP Z (dT (Atil N a)) (dT (Atil N a)) = ∑ u ∈ Z, dT (Atil N a) u ^ 2 :=
    Finset.sum_congr rfl (fun u _ => by ring)
  have h1 : qf N Y m (Atil N a) ≤ κ * ∑ u ∈ Z, dT (Atil N a) u ^ 2 := by
    have := hup (dT (Atil N a)); rw [e1] at this; exact this
  have h2 := (plaq_cover hN1 hd hge Y (fun u => dT (Atil N a) u ^ 2) (fun _ => sq_nonneg _)).1
  have h3 : ∀ c ∈ Y, ∑ u ∈ plaqsOf N c, dT (Atil N a) u ^ 2 ≤
      ((N : ℝ) + 1) / N * ∑ y : Fin 3 × Bool, dC A' (gf (c, y)) ^ 2 := by
    intro c _
    refine (interp_energy hN1 hd hge c a).trans ?_
    rw [face_sum_eq c (fun p => dC A' p ^ 2)]
    have : ∀ p, dC a p ^ 2 = N * dC A' p ^ 2 := fun p => by
      rw [ha, dC_sqrt, mul_pow, Real.sq_sqrt hN0.le]
    simp only [this, ← mul_add]
    rw [← Finset.mul_sum]
    apply le_of_eq
    field_simp
  have h4 := Finset.sum_le_sum h3
  rw [← Finset.mul_sum] at h4
  have h5 : ∑ c ∈ Y, ∑ y : Fin 3 × Bool, dC A' (gf (c, y)) ^ 2 =
      ∑ x ∈ Y ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), dC A' (gf x) ^ 2 := by
    rw [Finset.sum_product]
  rw [h5] at h4
  have h6 := (sum_gf_cover Y (fun p => dC A' p ^ 2) (fun _ => sq_nonneg _)).2
  have hfac : ((N : ℝ) + 1) / N ≤ 3 / 2 := by
    rw [div_le_div_iff₀ hN0 (by norm_num)]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    nlinarith
  have hnn : 0 ≤ ∑ p ∈ CPY Y, dC A' p ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hfn : 0 ≤ ((N : ℝ) + 1) / N := by positivity
  have h7 : ((N : ℝ) + 1) / N * ∑ x ∈ Y ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), dC A' (gf x) ^ 2 ≤
      3 * nrmY Y A' := by
    unfold nrmY
    calc _ ≤ ((N : ℝ) + 1) / N * (2 * ∑ p ∈ CPY Y, dC A' p ^ 2) := mul_le_mul_of_nonneg_left h6 hfn
      _ = (((N : ℝ) + 1) / N * 2) * ∑ p ∈ CPY Y, dC A' p ^ 2 := by ring
      _ ≤ 3 * ∑ p ∈ CPY Y, dC A' p ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hnn
  have h8 : ∑ u ∈ Z, dT (Atil N a) u ^ 2 ≤ 3 * nrmY Y A' := h2.trans (h4.trans h7)
  calc qf N Y m (Atil N a) ≤ κ * ∑ u ∈ Z, dT (Atil N a) u ^ 2 := h1
    _ ≤ κ * (3 * nrmY Y A') := mul_le_mul_of_nonneg_left h8 hκ0.le
    _ = 3 * κ * nrmY Y A' := by ring

end
end Cube
end UVLean
