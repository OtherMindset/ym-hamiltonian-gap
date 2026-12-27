/- Reply 18, Lemma 6.6 (iv): comparison of the minimal energy with `‖dA'‖²_Y`.  No `sorry`. -/
import LongTable.Min2

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- the coarse plaquette `(I, h)` of the cell `c` (`h` selects the face at `c` or at `c + e_ρ`) -/
def gf {n : Lat3.Tor} {N : ℕ} (x : CS n N × (Fin 3 × Bool)) : CS n N × Fin 3 :=
  ((if x.2.2 then cshift (normal x.2.1) x.1 else x.1), x.2.1)

/-- the coarse plaquettes of the cells of `Y` -/
def CPY {n : Lat3.Tor} {N : ℕ} (Y : Finset (CS n N)) : Finset (CS n N × Fin 3) :=
  (Y ×ˢ (Finset.univ : Finset (Fin 3 × Bool))).image gf

/-- `‖dA'‖²_Y` -/
def nrmY {n : Lat3.Tor} {N : ℕ} (Y : Finset (CS n N)) (A' : CS n N × Fin 3 → ℝ) : ℝ :=
  ∑ p ∈ CPY Y, dC A' p ^ 2

def cunshift {n : Lat3.Tor} {N : ℕ} (ρ : Fin 3) (c : CS n N) : CS n N :=
  fun j => c j - (if j = ρ then 1 else 0)

theorem gf_mult {n : Lat3.Tor} {N : ℕ} (Y : Finset (CS n N)) (p : CS n N × Fin 3) :
    ((Y ×ˢ (Finset.univ : Finset (Fin 3 × Bool))).filter (fun x => p ∈ ({gf x} : Finset (CS n N × Fin 3)))).card ≤ 2 := by
  have hsub : ((Y ×ˢ (Finset.univ : Finset (Fin 3 × Bool))).filter (fun x => p ∈ ({gf x} : Finset (CS n N × Fin 3)))) ⊆
      {(p.1, (p.2, false)), (cunshift (normal p.2) p.1, (p.2, true))} := by
    intro x hx
    obtain ⟨_, hx2⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_singleton] at hx2
    obtain ⟨c, I, h⟩ := x
    unfold gf at hx2
    have hp1 := congrArg Prod.fst hx2
    have hp2 := congrArg Prod.snd hx2
    simp only at hp1 hp2
    cases h
    · simp only [Bool.false_eq_true, ite_false] at hp1
      simp [hp1, hp2]
    · simp only [ite_true] at hp1
      have hc : c = cunshift (normal p.2) p.1 := by
        funext j
        rw [hp2, hp1]
        unfold cunshift cshift
        simp
      simp [hc, hp2]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem cfc_zero {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (c : CS n N) (ρ : Fin 3) : cfc c ρ 0 = c := by
  funext j; unfold cfc
  have : (0 : ℤ) ≠ N := by exact_mod_cast (by omega : 0 ≠ N)
  simp [this]

theorem cfc_N {n : Lat3.Tor} {N : ℕ} (c : CS n N) (ρ : Fin 3) : cfc c ρ N = cshift ρ c := by
  funext j; unfold cfc cshift; simp

theorem dC_sqrt {n : Lat3.Tor} {N : ℕ} (A' : CS n N × Fin 3 → ℝ) (p : CS n N × Fin 3) :
    dC (fun e => Real.sqrt N * A' e) p = Real.sqrt N * dC A' p := by
  unfold dC; ring

theorem face_energy {n : Lat3.Tor} {N : ℕ} (hN2 : 2 ≤ N) (c : CS n N) (A' : CS n N × Fin 3 → ℝ)
    (A : Lat3.Link n → ℝ) (hA : DecCell N c A (fun e => Real.sqrt N * A' e)) (I : Fin 3) (h : Bool) :
    dC A' (gf (c, (I, h))) ^ 2 ≤ 256 * Real.log (2 * N) * Ener N (Xc N c A) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have key : ∀ t : ℤ, (t = 0 ∨ t = N) → dC (fun e => Real.sqrt N * A' e) (cfc c (normal I) t, I) ^ 2 ≤
      256 * N * Real.log (2 * N) * Ener N (Xc N c A) := fun t ht => face_bound6 hN2 c A _ hA I ht
  have hfin : ∀ t : ℤ, (t = 0 ∨ t = N) → dC A' (cfc c (normal I) t, I) ^ 2 ≤
      256 * Real.log (2 * N) * Ener N (Xc N c A) := by
    intro t ht
    have := key t ht
    rw [dC_sqrt, mul_pow, Real.sq_sqrt hN0.le] at this
    have h2 : (N : ℝ) * dC A' (cfc c (normal I) t, I) ^ 2 ≤ N * (256 * Real.log (2 * N) * Ener N (Xc N c A)) := by
      linarith
    exact le_of_mul_le_mul_left h2 hN0
  cases h
  · have := hfin 0 (Or.inl rfl)
    rw [cfc_zero hN1] at this
    simpa [gf] using this
  · have := hfin N (Or.inr rfl)
    rw [cfc_N] at this
    simpa [gf] using this

theorem sum_gf_cover {n : Lat3.Tor} {N : ℕ} (Y : Finset (CS n N)) (f : CS n N × Fin 3 → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ p ∈ CPY Y, f p ≤ ∑ x ∈ Y ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), f (gf x) ∧
    ∑ x ∈ Y ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), f (gf x) ≤ 2 * ∑ p ∈ CPY Y, f p := by
  have := sum_cover (Y ×ˢ (Finset.univ : Finset (Fin 3 × Bool))) (fun x => ({gf x} : Finset (CS n N × Fin 3))) f hf 2 (gf_mult Y)
  simpa [CPY, Finset.biUnion_singleton] using this

/-- (iv), lower bound: every feasible field has energy at least `(3072 κ log 2N)⁻¹ ‖dA'‖²_Y` -/
theorem lower_bound {n : Lat3.Tor} {N : ℕ} (hN2 : 2 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) (κ : ℝ)
    (Y : Finset (CS n N)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ)
    (hlow : ∀ F, κ⁻¹ * dotP (plaqsY N Y) F F ≤ dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F))
    (A' : CS n N × Fin 3 → ℝ) (A : Lat3.Link n → ℝ) (hA : Feas N Y (fun e => Real.sqrt N * A' e) A) (hκ : 1 ≤ κ) :
    nrmY Y A' ≤ 3072 * κ * Real.log (2 * N) * qf N Y m A := by
  have hN1 : 1 ≤ N := by omega
  have hL : 0 ≤ Real.log (2 * N) := le_trans zero_le_one (log_ge_one hN2)
  have hκ0 : 0 < κ := by linarith
  have h1 := (sum_gf_cover Y (fun p => dC A' p ^ 2) (fun _ => sq_nonneg _)).1
  unfold nrmY
  refine h1.trans ?_
  rw [Finset.sum_product]
  have h2 : ∀ c ∈ Y, ∑ y : Fin 3 × Bool, dC A' (gf (c, y)) ^ 2 ≤
      6 * (256 * Real.log (2 * N) * Ener N (Xc N c A)) := by
    intro c hc
    have : ∑ y : Fin 3 × Bool, dC A' (gf (c, y)) ^ 2 ≤
        ∑ y : Fin 3 × Bool, 256 * Real.log (2 * N) * Ener N (Xc N c A) :=
      Finset.sum_le_sum (fun y _ => face_energy hN2 c A' A (hA c hc) y.1 y.2)
    simpa using this
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  have h3 : ∑ c ∈ Y, 256 * Real.log (2 * N) * Ener N (Xc N c A) =
      256 * Real.log (2 * N) * ∑ c ∈ Y, ∑ u ∈ plaqsOf N c, dT A u ^ 2 := by
    rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun c _ => plaq_norm hN1 hd hge c A)
  rw [h3]
  have h4 := (plaq_cover hN1 hd hge Y (fun u => dT A u ^ 2) (fun _ => sq_nonneg _)).2
  have h5 : ∑ u ∈ plaqsY N Y, dT A u ^ 2 ≤ κ * qf N Y m A := by
    have := hlow (dT A)
    unfold qf
    have e : dotP (plaqsY N Y) (dT A) (dT A) = ∑ u ∈ plaqsY N Y, dT A u ^ 2 :=
      Finset.sum_congr rfl (fun u _ => by ring)
    rw [e] at this
    have h6 : κ * (κ⁻¹ * ∑ u ∈ plaqsY N Y, dT A u ^ 2) ≤ κ * dotP (plaqsY N Y) (dT A) (mulP (plaqsY N Y) m (dT A)) :=
      mul_le_mul_of_nonneg_left this hκ0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hκ0.ne', one_mul] at h6
  have h7 : 0 ≤ 256 * Real.log (2 * N) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 (by norm_num : (0:ℝ) ≤ 2))) h7]

end
end Cube
end UVLean
