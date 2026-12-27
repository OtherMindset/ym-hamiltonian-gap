/- Reply 18, Lemma 6.6 (ii): `‖w dA^b‖ ≤ (1 + 8κ²) ‖w dÃ‖`.  No `sorry`. -/
import LongTable.Min1

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem mink {ι : Type*} (P : Finset ι) (w p q : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∑ u ∈ P, w u ^ 2 * p u ^ 2 ≤ c ^ 2 * ∑ u ∈ P, w u ^ 2 * q u ^ 2) :
    ∑ u ∈ P, w u ^ 2 * (p u + q u) ^ 2 ≤ (c + 1) ^ 2 * ∑ u ∈ P, w u ^ 2 * q u ^ 2 := by
  set Sx := ∑ u ∈ P, w u ^ 2 * p u ^ 2
  set Sj := ∑ u ∈ P, w u ^ 2 * q u ^ 2
  have hSj : 0 ≤ Sj := Finset.sum_nonneg (fun u _ => by positivity)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun u => w u * p u) (fun u => w u * q u)
  have e1 : ∑ u ∈ P, (w u * p u) * (w u * q u) = ∑ u ∈ P, w u ^ 2 * (p u * q u) :=
    Finset.sum_congr rfl (fun u _ => by ring)
  have e2 : ∑ u ∈ P, (w u * p u) ^ 2 = Sx := Finset.sum_congr rfl (fun u _ => by ring)
  have e3 : ∑ u ∈ P, (w u * q u) ^ 2 = Sj := Finset.sum_congr rfl (fun u _ => by ring)
  rw [e1, e2, e3] at hcs
  set Cr := ∑ u ∈ P, w u ^ 2 * (p u * q u)
  have hsq : Cr ^ 2 ≤ (c * Sj) ^ 2 := by
    calc Cr ^ 2 ≤ Sx * Sj := hcs
      _ ≤ (c ^ 2 * Sj) * Sj := mul_le_mul_of_nonneg_right h hSj
      _ = (c * Sj) ^ 2 := by ring
  have hCr : Cr ≤ c * Sj := le_trans (le_abs_self _) (abs_le_of_sq_le_sq hsq (by positivity))
  have hexp : ∑ u ∈ P, w u ^ 2 * (p u + q u) ^ 2 = Sx + 2 * Cr + Sj := by
    simp only [Sx, Sj, Cr, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u _ => by ring)
  rw [hexp]
  nlinarith

theorem lemma66_ii : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n : Lat3.Tor) [∀ i, NeZero (n i)] (N : ℕ), 2 ≤ N →
    (∀ j, N ∣ n j) → (∀ j, 4 ≤ n j / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → ∀ κ : ℝ, 1 ≤ κ →
    ∀ (Y : Finset (CS n N)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ),
    (∀ u v, m u v = m v u) → (∀ u v, R < dst u.1 v.1 → m u v = 0) →
    (∀ F, κ⁻¹ * dotP (plaqsY N Y) F F ≤ dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F)) →
    (∀ F, dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F) ≤ κ * dotP (plaqsY N Y) F F) →
    ∀ (a : CS n N × Fin 3 → ℝ) (Ab : Lat3.Link n → ℝ), Feas N Y a Ab →
    (∀ A, Feas N Y a A → qf N Y m Ab ≤ qf N Y m A) →
    ∀ W : ℝ, C0 * κ ^ 2 * Real.log (2 * N) ≤ W → ∀ w : Lat3.Site n → ℝ, WeightOK N W w →
    ∑ u ∈ plaqsY N Y, w u.1 ^ 2 * dT Ab u ^ 2 ≤
      (1 + 8 * κ ^ 2) ^ 2 * ∑ u ∈ plaqsY N Y, w u.1 ^ 2 * dT (Atil N a) u ^ 2 := by
  obtain ⟨C0, hC0, H⟩ := decay65a
  refine ⟨C0, hC0, ?_⟩
  intro n _ N hN2 hd hge R hR hRN κ hκ Y m hsym hrange hlow hup a Ab hAb hmin W hW w hw
  have hN1 : 1 ≤ N := by omega
  have hκ0 : 0 < κ := by linarith
  have hAt : Feas N Y a (Atil N a) := fun c _ => decCell_Atil hN1 hd hge c a
  have hX : Adm N Y Y (fun l => Ab l - Atil N a l) := feas_sub hAb hAt
  have hlow' : ∀ F, 0 ≤ dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F) := fun F =>
    le_trans (mul_nonneg (inv_nonneg.mpr hκ0.le) (dotP_self_nonneg _ F)) (hlow F)
  have hE := min_E Y a m hsym hlow' Ab (Atil N a) hAb hAt hmin
  have h1 := H n N hN2 hd hge R hR hRN κ hκ Y Y m hsym hrange hlow hup _ hX (fun u => - dT (Atil N a) u) hE W hW w hw
  have hdx : ∀ u, dT (fun l => Ab l - Atil N a l) u = dT Ab u - dT (Atil N a) u := fun u => by
    rw [dT_sub]
  simp only [hdx, neg_sq] at h1
  have h2 : ∑ u ∈ plaqsY N Y, w u.1 ^ 2 * (dT Ab u - dT (Atil N a) u) ^ 2 ≤
      (8 * κ ^ 2) ^ 2 * ∑ u ∈ plaqsY N Y, w u.1 ^ 2 * dT (Atil N a) u ^ 2 := by
    calc _ ≤ 64 * κ ^ 4 * ∑ u ∈ plaqsY N Y, w u.1 ^ 2 * dT (Atil N a) u ^ 2 := h1
      _ = _ := by ring
  have h3 := mink (plaqsY N Y) (fun u => w u.1) (fun u => dT Ab u - dT (Atil N a) u) (fun u => dT (Atil N a) u)
    (8 * κ ^ 2) (by positivity) h2
  simp only [sub_add_cancel] at h3
  calc _ ≤ _ := h3
    _ = _ := by ring

end
end Cube
end UVLean
