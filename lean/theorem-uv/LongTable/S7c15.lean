/- Section 7, job C (part 15): properties of `E(c) = E_q(extZ c)`: gauge invariance, inversion,
   vanishing at `1`, and the bound on good cubes.  No `sorry`. -/
import LongTable.S7c14
import LongTable.S7c12

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

theorem extC_inv {R : ℕ} (c : CubeLink R → G) (p : (Fin 3 → ℕ) × Fin 3) :
    extC (fun l => (c l)⁻¹) p = (extC c p)⁻¹ := by
  unfold extC
  by_cases h : (∀ i, p.1 i ≤ R) ∧ p.1 p.2 < R
  · simp [h]
  · simp [h]

theorem extZ_inv {R : ℕ} (c : CubeLink R → G) (p : ZP) (μ : Fin 3) :
    extZ (fun l => (c l)⁻¹) p μ = (extZ c p μ)⁻¹ := by
  unfold extZ
  by_cases h : ∀ i, 0 ≤ p i
  · simp only [dif_pos h]; exact extC_inv c _
  · simp only [dif_neg h]; simp

theorem extZ_one (R : ℕ) : extZ (fun _ : CubeLink R => (1 : G)) = fun _ _ => 1 := by
  funext p μ
  unfold extZ extC
  by_cases h : ∀ i, 0 ≤ p i
  · simp only [dif_pos h]; split_ifs <;> rfl
  · simp only [dif_neg h]

theorem Fhol_inv (Lg : LieData G) (g : G) : Fhol Lg g⁻¹ = - Fhol Lg g := by
  unfold Fhol
  by_cases hg : Lg.dist1 g < 1 / 4
  · have hc : Lg.dist1 g⁻¹ < 1 / 4 := by rw [Lg.dist1_inv]; exact hg
    simp only [hg, hc, ↓reduceIte]
    exact Lg.Log_inv g hg
  · have hc : ¬ Lg.dist1 g⁻¹ < 1 / 4 := by rw [Lg.dist1_inv]; exact hg
    simp only [hg, hc, ↓reduceIte, neg_zero]

theorem holZ_inv (hc : ∀ a b : G, a * b = b * a) (L : ZC G) (z : ZP) (I : Fin 3) :
    holZ (fun p μ => (L p μ)⁻¹) z I = (holZ L z I)⁻¹ := by
  letI : CommGroup G := { ‹Group G› with mul_comm := hc }
  unfold holZ
  simp only [mul_inv_rev, inv_inv]
  ac_rfl

/-- `E` is invariant under inversion of the field when the group is commutative -/
theorem EZ_inv (Lg : LieData G) (E2 : LieEst2 Lg) (hc : ∀ a b : G, a * b = b * a)
    (τ σ : Fin 3 → ZP → ℝ) (L : ZC G) (q : ZP) :
    EZ Lg τ σ (fun p μ => (L p μ)⁻¹) q = EZ Lg τ σ L q := by
  have h : ∀ z i j d, PZ Lg (fun p μ => (L p μ)⁻¹) z i j d = PZ Lg L z i j d := by
    intro z i j d
    unfold PZ phiZ
    simp only [holZ_inv hc, Fhol_inv, smul_neg, E2.Ad_comm hc, inner_neg_left, inner_neg_right, neg_neg]
  unfold EZ
  simp only [h]

theorem EZ_one (Lg : LieData G) (R : ℕ) (τ σ : Fin 3 → ZP → ℝ) (q : ZP) :
    EZ Lg τ σ (extZ (fun _ : CubeLink R => (1 : G))) q = 0 := by
  rw [extZ_one]
  have h : ∀ z i j d, PZ Lg (fun (_ : ZP) (_ : Fin 3) => (1 : G)) z i j d = 0 := by
    intro z i j d
    unfold PZ phiZ holZ
    have : Fhol Lg (1 : G) = 0 := by
      unfold Fhol
      rw [if_pos (by rw [Lg.dist1_one]; norm_num), Lg.Log_one]
    simp [this]
  unfold EZ EP
  simp [h]

/-- the local term as a function on cubes of side `W`, at the point `q` -/
noncomputable def Ec (Lg : LieData G) (τ σ : Fin 3 → ZP → ℝ) (W : ℕ) (q : ZP) (c : CubeLink W → G) : ℝ :=
  EZ Lg τ σ (extZ c) q

theorem Ec_gauge (Lg : LieData G) (R W : ℕ) (τ σ : Fin 3 → ZP → ℝ)
    (hτ : ∀ i d, τ i d ≠ 0 → d ∈ Bx R) (hσ : ∀ j d, σ j d ≠ 0 → d ∈ Bx R) (q : ZP)
    (hq : Marg R (W : ℤ) q) (h : (Fin 3 → ℕ) → G) (c : CubeLink W → G) :
    Ec Lg τ σ W q (gactC h c) = Ec Lg τ σ W q c := by
  unfold Ec
  rw [EZ_congr Lg R (W : ℤ) τ σ hτ hσ _ (gactZ (Hz h) (extZ c)) (fun p μ hin => extZ_gact c h p μ hin) q hq]
  exact EZ_gact Lg τ σ _ _ q

theorem Ec_inv (Lg : LieData G) (E2 : LieEst2 Lg) (hc : ∀ a b : G, a * b = b * a) (W : ℕ)
    (τ σ : Fin 3 → ZP → ℝ) (q : ZP) (c : CubeLink W → G) :
    Ec Lg τ σ W q (fun l => (c l)⁻¹) = Ec Lg τ σ W q c := by
  unfold Ec
  have : extZ (fun l => (c l)⁻¹) = fun p μ => (extZ c p μ)⁻¹ := by
    funext p μ; exact extZ_inv c p μ
  rw [this]
  exact EZ_inv Lg E2 hc τ σ _ q

/-- `Good` as in the class data -/
def GoodC (Lg : LieData G) (W : ℕ) (p g : ℝ) (c : CubeLink W → G) : Prop :=
  ∀ w I, plaqInCube W w I → Lg.dist1 (holC c w I) < 1 / 4 ∧ ‖Fhol Lg (holC c w I)‖ ≤ p * g

theorem good_dist (Lg : LieData G) (E2 : LieEst2 Lg) {h : G} (hh : Lg.dist1 h < 1 / 4) {s : ℝ}
    (hs : 0 ≤ s) (hn : ‖Fhol Lg h‖ ≤ s) : Lg.dist1 h ≤ s := by
  rw [Fhol_eq Lg hh] at hn
  have := dist_le_log Lg hh
  have h1 : ‖Lg.Log h‖ / Lg.ρ ≤ ‖Lg.Log h‖ := by
    have := norm_nonneg (Lg.Log h)
    rw [div_le_iff₀ Lg.ρ_pos]
    nlinarith [E2.ρ_ge]
  linarith

/-- the bound on good cubes -/
theorem Ec_bound (Lg : LieData G) (E : LieEst Lg) (E2 : LieEst2 Lg) (R W : ℕ) (p g ν : ℝ)
    (hpg0 : 0 ≤ p * g) (hpg : p * g ≤ 1 / 100) (hν : 0 ≤ ν)
    (τ σ : Fin 3 → ZP → ℝ) (hτ : ∀ i d, τ i d ≠ 0 → d ∈ Bx R) (hσ : ∀ j d, σ j d ≠ 0 → d ∈ Bx R)
    (hτν : ∀ i d, |τ i d| ≤ ν) (hσν : ∀ j d, |σ j d| ≤ ν) (q : ZP) (hq : Marg R (W : ℤ) q)
    (c : CubeLink W → G) (hg : GoodC Lg W p g c) :
    |Ec Lg τ σ W q c| ≤ Kc E.C R W * ν * (p * g) ^ 3 := by
  unfold Ec
  refine E_bound Lg E R W (p * g) ν hpg0 hpg hν (extZ c) ?_ τ σ hτ hσ hτν hσν q hq
  intro z I hz
  have hz0 : ∀ i, 0 ≤ z i := fun i => (hz.1 i).1
  have hzw : z = fun i => (((fun i => (z i).toNat) i : ℕ) : ℤ) := by
    funext i; have := hz0 i; simp; omega
  set w : Fin 3 → ℕ := fun i => (z i).toNat with hw
  have hpl : plaqInCube W w I := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have := (hz.1 i).2; simp [hw]; omega
    · have := hz.2.1; have := hz0 (planeDirs I).1; simp [hw]; omega
    · have := hz.2.2; have := hz0 (planeDirs I).2; simp [hw]; omega
  have e : holZ (extZ c) z I = holC c w I := by
    rw [hzw]; exact holZ_extZ c w I
  rw [e]
  obtain ⟨h1, h2⟩ := hg w I hpl
  exact ⟨good_dist Lg E2 h1 hpg0 h2, h2⟩

end Cube7
end Lat3
end UVLean
