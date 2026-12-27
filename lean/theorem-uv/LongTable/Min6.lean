/- Reply 18, Lemma 6.6, assembled.  No `sorry`. -/
import LongTable.Min5

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- (i), the energy of the interpolation inside a cell -/
theorem interp_cell {n : Lat3.Tor} {N : ℕ} (hN1 : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : CS n N) (A' : CS n N × Fin 3 → ℝ) :
    ∑ u ∈ plaqsOf N c, dT (Atil N (fun e => Real.sqrt N * A' e)) u ^ 2 ≤
      2 * ∑ y : Fin 3 × Bool, dC A' (gf (c, y)) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set a : CS n N × Fin 3 → ℝ := fun e => Real.sqrt N * A' e with ha
  refine (interp_energy hN1 hd hge c a).trans ?_
  rw [face_sum_eq c (fun p => dC A' p ^ 2)]
  have : ∀ p, dC a p ^ 2 = N * dC A' p ^ 2 := fun p => by
    rw [ha, dC_sqrt, mul_pow, Real.sq_sqrt hN0.le]
  simp only [this, ← mul_add]
  rw [← Finset.mul_sum]
  have hnn : 0 ≤ ∑ I : Fin 3, (dC A' (c, I) ^ 2 + dC A' (cshift (normal I) c, I) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hf : ((N : ℝ) + 1) / N ^ 2 * N ≤ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc ((N : ℝ) + 1) / N ^ 2 * (N * ∑ I : Fin 3, (dC A' (c, I) ^ 2 + dC A' (cshift (normal I) c, I) ^ 2))
      = (((N : ℝ) + 1) / N ^ 2 * N) * ∑ I : Fin 3, (dC A' (c, I) ^ 2 + dC A' (cshift (normal I) c, I) ^ 2) := by ring
    _ ≤ 2 * _ := mul_le_mul_of_nonneg_right hf hnn

/-- **Lemma 6.6** -/
theorem lemma66 : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n : Lat3.Tor) [∀ i, NeZero (n i)] (N : ℕ), 2 ≤ N →
    (∀ j, N ∣ n j) → (∀ j, 4 ≤ n j / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → ∀ κ : ℝ, 1 ≤ κ →
    ∀ (Y : Finset (CS n N)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ),
    (∀ u v, m u v = m v u) → (∀ u v, R < dst u.1 v.1 → m u v = 0) →
    (∀ F, κ⁻¹ * dotP (plaqsY N Y) F F ≤ dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F)) →
    (∀ F, dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F) ≤ κ * dotP (plaqsY N Y) F F) →
    ∀ (A' : CS n N × Fin 3 → ℝ),
    -- (i) the interpolation
    (∀ c : CS n N, DecCell N c (Atil N (fun e => Real.sqrt N * A' e)) (fun e => Real.sqrt N * A' e)) ∧
    (∀ c : CS n N, ∑ u ∈ plaqsOf N c, dT (Atil N (fun e => Real.sqrt N * A' e)) u ^ 2 ≤
      2 * ∑ y : Fin 3 × Bool, dC A' (gf (c, y)) ^ 2) ∧
    -- (iii) every face of a cell
    (∀ (c : CS n N) (A : Lat3.Link n → ℝ), DecCell N c A (fun e => Real.sqrt N * A' e) →
      ∀ y : Fin 3 × Bool, dC A' (gf (c, y)) ^ 2 ≤ 256 * Real.log (2 * N) * Ener N (Xc N c A)) ∧
    -- a minimiser exists
    (∃ Ab, Feas N Y (fun e => Real.sqrt N * A' e) Ab ∧
      ∀ A, Feas N Y (fun e => Real.sqrt N * A' e) A → qf N Y m Ab ≤ qf N Y m A) ∧
    -- (ii) and (iv) for every minimiser
    (∀ Ab, Feas N Y (fun e => Real.sqrt N * A' e) Ab →
      (∀ A, Feas N Y (fun e => Real.sqrt N * A' e) A → qf N Y m Ab ≤ qf N Y m A) →
      (∀ W : ℝ, C0 * κ ^ 2 * Real.log (2 * N) ≤ W → ∀ w : Lat3.Site n → ℝ, WeightOK N W w →
        ∑ u ∈ plaqsY N Y, w u.1 ^ 2 * dT Ab u ^ 2 ≤
          (1 + 8 * κ ^ 2) ^ 2 * ∑ u ∈ plaqsY N Y, w u.1 ^ 2 *
            dT (Atil N (fun e => Real.sqrt N * A' e)) u ^ 2) ∧
      (3072 * κ * Real.log (2 * N))⁻¹ * nrmY Y A' ≤ qf N Y m Ab ∧ qf N Y m Ab ≤ 3 * κ * nrmY Y A') := by
  obtain ⟨C0, hC0, H⟩ := lemma66_ii
  refine ⟨C0, hC0, ?_⟩
  intro n _ N hN2 hd hge R hR hRN κ hκ Y m hsym hrange hlow hup A'
  have hN1 : 1 ≤ N := by omega
  have hκ0 : 0 < κ := by linarith
  set a : CS n N × Fin 3 → ℝ := fun e => Real.sqrt N * A' e with ha
  have hAt : Feas N Y a (Atil N a) := fun c _ => decCell_Atil hN1 hd hge c a
  have hL1 : 1 ≤ Real.log (2 * N) := log_ge_one hN2
  have hex := exists_min Y m κ hκ hlow a (Atil N a) hAt
  refine ⟨fun c => decCell_Atil hN1 hd hge c a, fun c => interp_cell hN1 hd hge c A',
    fun c A hA y => face_energy hN2 c A' A hA y.1 y.2, hex, ?_⟩
  intro Ab hAb hmin
  refine ⟨H n N hN2 hd hge R hR hRN κ hκ Y m hsym hrange hlow hup a Ab hAb hmin, ?_, ?_⟩
  · have := lower_bound hN2 hd hge κ Y m hlow A' Ab hAb hκ
    have hp : 0 < 3072 * κ * Real.log (2 * N) := by positivity
    rw [inv_mul_le_iff₀ hp]
    linarith
  · exact (hmin _ hAt).trans (upper_bound hN2 hd hge κ hκ Y m hup A')

end
end Cube
end UVLean
