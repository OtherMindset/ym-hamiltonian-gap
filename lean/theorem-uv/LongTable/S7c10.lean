/- Section 7, job C (part 10): the two pointwise bounds `X` and `Y`.  No `sorry`. -/
import LongTable.S7c9

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

def Int1 (W : ℤ) (z : ZP) : Prop := ∀ i, 0 ≤ z i ∧ z i + 1 ≤ W

theorem plaq_of_int1 {W : ℤ} {z : ZP} (h : Int1 W z) (I : Fin 3) : PlaqIn W z I :=
  ⟨fun i => ⟨(h i).1, by have := h i; omega⟩, (h _).2, (h _).2⟩

theorem ptIn_of_int1 {W : ℤ} {z : ZP} (h : Int1 W z) : PtIn W z :=
  fun i => ⟨(h i).1, by have := h i; omega⟩

theorem inCube_of_int1 {W : ℤ} {z : ZP} (h : Int1 W z) (μ : Fin 3) : InCube W z μ :=
  ⟨fun i => ⟨(h i).1, by have := h i; omega⟩, (h _).2⟩

/-- `q` is at distance `≥ R + 2` from the boundary of the cube `[0,W]³` -/
def Marg (R : ℕ) (W : ℤ) (q : ZP) : Prop := ∀ i, (R : ℤ) + 2 ≤ q i ∧ q i + R + 2 ≤ W

theorem int1_near {R : ℕ} {W : ℤ} {q : ZP} (hq : Marg R W q) (z : ZP)
    (hz : ∀ k, -((R : ℤ) + 1) ≤ z k - q k ∧ z k - q k ≤ R + 1) : Int1 W z := by
  intro k
  have := hq k
  have := hz k
  omega

theorem n1_le (R : ℕ) (d : ZP) (h : ∀ k, -((R : ℤ) + 1) ≤ d k ∧ d k ≤ R + 1) : (n1 d : ℝ) ≤ 3 * ((R : ℝ) + 1) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have : n1 d ≤ 3 * (R + 1) := by unfold n1; omega
  exact_mod_cast this

theorem X_bound (Lg : LieData G) (E : LieEst Lg) (R : ℕ) (W : ℤ) (s B : ℝ) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 100) (hB : 0 ≤ B) (L : ZC G)
    (hsmall : ∀ p μ, InCube W p μ → Lg.dist1 (L p μ) ≤ B)
    (hplaq : ∀ z I, PlaqIn W z I → Lg.dist1 (holZ L z I) ≤ s ∧ ‖Fhol Lg (holZ L z I)‖ ≤ s)
    (q d : ZP) (hq : Marg R W q) (hd : ∀ k, -(R : ℤ) ≤ d k ∧ d k ≤ R) (i : Fin 3) :
    |∑ j, (PZ Lg L (q - d) i j (d + eZ j) - PZ Lg L (q - d) i j d)| ≤
      s * (E.C * s ^ 2 + 3 * (2 * E.C * (6 * ((R : ℝ) + 1) * B) * s)) := by
  have hC : 0 ≤ E.C := le_trans zero_le_one E.C_ge
  have hΓ : 0 ≤ 6 * ((R : ℝ) + 1) * B := by positivity
  have i_z : Int1 W (q - d) := int1_near hq _ (by
    intro k; have := hd k; simp only [Pi.sub_apply]; omega)
  have i_q : Int1 W q := int1_near hq _ (by intro k; omega)
  have i_qe : ∀ j, Int1 W (q + eZ j) := fun j => int1_near hq _ (by
    intro k; simp only [Pi.add_apply, eZ_apply]; split_ifs <;> omega)
  have hp : ∀ z, Int1 W z → ∀ I, Lg.dist1 (holZ L z I) ≤ s ∧ ‖Fhol Lg (holZ L z I)‖ ≤ s :=
    fun z hz I => hplaq z I (plaq_of_int1 hz I)
  have e1 : ∀ j, q - d + (d + eZ j) = q + eZ j := fun j => by abel
  have e2 : q - d + d = q := by abel
  -- bounds on the paths
  have T0 : Lg.dist1 (TstZ L (q - d) d) ≤ 3 * ((R : ℝ) + 1) * B := by
    refine le_trans (TstZ_dist Lg E W B L hsmall _ _ (ptIn_of_int1 i_z) (by rw [e2]; exact ptIn_of_int1 i_q)) ?_
    exact mul_le_mul_of_nonneg_right (n1_le R d (fun k => by have := hd k; omega)) hB
  have T1 : ∀ j, Lg.dist1 (TstZ L (q - d) (d + eZ j)) ≤ 3 * ((R : ℝ) + 1) * B := by
    intro j
    refine le_trans (TstZ_dist Lg E W B L hsmall _ _ (ptIn_of_int1 i_z) (by rw [e1]; exact ptIn_of_int1 (i_qe j))) ?_
    refine mul_le_mul_of_nonneg_right (n1_le R _ (fun k => ?_)) hB
    have := hd k
    simp only [Pi.add_apply, eZ_apply]; split_ifs <;> omega
  set T0g := TstZ L (q - d) d with hT0g
  set g : Fin 3 → G := fun j => (T0g)⁻¹ * TstZ L (q - d) (d + eZ j) with hg
  have hgd : ∀ j, Lg.dist1 (g j) ≤ 6 * ((R : ℝ) + 1) * B := by
    intro j
    refine le_trans (E.dist_mul _ _) ?_
    rw [Lg.dist1_inv]
    linarith [T0, T1 j]
  have hUd : ∀ j, Lg.dist1 (L q j) ≤ 6 * ((R : ℝ) + 1) * B := by
    intro j
    refine le_trans (hsmall q j (inCube_of_int1 i_q j)) ?_
    have : (1 : ℝ) ≤ 6 * ((R : ℝ) + 1) := by
      have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      linarith
    nlinarith
  have hw : ∀ j, ‖phiZ Lg L (q + eZ j) j‖ ≤ s := by
    intro j; rw [phiZ_norm]; exact (hp _ (i_qe j) _).2
  have bv := bianchi_vec Lg E L q s hs0 hs (hp q i_q 0).1 (hp _ (i_qe 1) 1).1 (hp q i_q 2).1
    (hp _ (i_qe 2) 0).1 (hp q i_q 1).1 (hp _ (i_qe 0) 2).1
  have ab := adsum_bound Lg E g (fun j => L q j) (fun j => phiZ Lg L (q + eZ j) j)
    (fun j => phiZ Lg L q j) s _ hΓ hs0 hw hgd hUd
  have key : ∑ j, (PZ Lg L (q - d) i j (d + eZ j) - PZ Lg L (q - d) i j d) =
      inner ℝ (phiZ Lg L (q - d) i) (Lg.Ad T0g (∑ j, (Lg.Ad (g j) (phiZ Lg L (q + eZ j) j) - phiZ Lg L q j))) := by
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_sub, inner_sub_right]
    unfold PZ
    rw [e1 j, e2, ← Ad_mul_apply]
    simp only [hg, mul_inv_cancel_left]
    rfl
  rw [key]
  refine le_trans (abs_real_inner_le_norm _ _) ?_
  rw [LinearIsometryEquiv.norm_map, phiZ_norm]
  have h1 := (hp _ i_z (Fin.rev i)).2
  refine mul_le_mul h1 ?_ (norm_nonneg _) hs0
  refine le_trans ab ?_
  linarith

theorem Y_bound (Lg : LieData G) (E : LieEst Lg) (R : ℕ) (W : ℤ) (s B : ℝ) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 100) (hB : 0 ≤ B) (L : ZC G)
    (hsmall : ∀ p μ, InCube W p μ → Lg.dist1 (L p μ) ≤ B)
    (hplaq : ∀ z I, PlaqIn W z I → Lg.dist1 (holZ L z I) ≤ s ∧ ‖Fhol Lg (holZ L z I)‖ ≤ s)
    (q d : ZP) (hq : Marg R W q) (hd : ∀ k, -(R : ℤ) ≤ d k ∧ d k ≤ R) (j : Fin 3) :
    |∑ i, (PZ Lg L (q + eZ i) i j (d - eZ i) - PZ Lg L q i j d)| ≤
      s * (E.C * s ^ 2 + 3 * (2 * E.C * (6 * ((R : ℝ) + 1) * B) * s)) := by
  have hC : 0 ≤ E.C := le_trans zero_le_one E.C_ge
  have hΓ : 0 ≤ 6 * ((R : ℝ) + 1) * B := by positivity
  have i_d : Int1 W (q + d) := int1_near hq _ (by
    intro k; have := hd k; simp only [Pi.add_apply]; omega)
  have i_q : Int1 W q := int1_near hq _ (by intro k; omega)
  have i_qe : ∀ j, Int1 W (q + eZ j) := fun j => int1_near hq _ (by
    intro k; simp only [Pi.add_apply, eZ_apply]; split_ifs <;> omega)
  have hp : ∀ z, Int1 W z → ∀ I, Lg.dist1 (holZ L z I) ≤ s ∧ ‖Fhol Lg (holZ L z I)‖ ≤ s :=
    fun z hz I => hplaq z I (plaq_of_int1 hz I)
  have e1 : ∀ i, q + eZ i + (d - eZ i) = q + d := fun i => by abel
  have T0 : Lg.dist1 (TstZ L q d) ≤ 3 * ((R : ℝ) + 1) * B := by
    refine le_trans (TstZ_dist Lg E W B L hsmall _ _ (ptIn_of_int1 i_q) (ptIn_of_int1 i_d)) ?_
    exact mul_le_mul_of_nonneg_right (n1_le R d (fun k => by have := hd k; omega)) hB
  have T1 : ∀ i, Lg.dist1 (TstZ L (q + eZ i) (d - eZ i)) ≤ 3 * ((R : ℝ) + 1) * B := by
    intro i
    refine le_trans (TstZ_dist Lg E W B L hsmall _ _ (ptIn_of_int1 (i_qe i)) (by rw [e1]; exact ptIn_of_int1 i_d)) ?_
    refine mul_le_mul_of_nonneg_right (n1_le R _ (fun k => ?_)) hB
    have := hd k
    simp only [Pi.sub_apply, eZ_apply]; split_ifs <;> omega
  set T0g := TstZ L q d with hT0g
  set h : Fin 3 → G := fun i => T0g * (TstZ L (q + eZ i) (d - eZ i))⁻¹ with hh
  have hgd : ∀ i, Lg.dist1 (h i) ≤ 6 * ((R : ℝ) + 1) * B := by
    intro i
    refine le_trans (E.dist_mul _ _) ?_
    rw [Lg.dist1_inv]
    linarith [T0, T1 i]
  have hUd : ∀ i, Lg.dist1 (L q i) ≤ 6 * ((R : ℝ) + 1) * B := by
    intro i
    refine le_trans (hsmall q i (inCube_of_int1 i_q i)) ?_
    have : (1 : ℝ) ≤ 6 * ((R : ℝ) + 1) := by
      have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      linarith
    nlinarith
  have hw : ∀ i, ‖phiZ Lg L (q + eZ i) i‖ ≤ s := by
    intro i; rw [phiZ_norm]; exact (hp _ (i_qe i) _).2
  have bv := bianchi_vec Lg E L q s hs0 hs (hp q i_q 0).1 (hp _ (i_qe 1) 1).1 (hp q i_q 2).1
    (hp _ (i_qe 2) 0).1 (hp q i_q 1).1 (hp _ (i_qe 0) 2).1
  have ab := adsum_bound Lg E h (fun i => L q i) (fun i => phiZ Lg L (q + eZ i) i)
    (fun i => phiZ Lg L q i) s _ hΓ hs0 hw hgd hUd
  have key : ∑ i, (PZ Lg L (q + eZ i) i j (d - eZ i) - PZ Lg L q i j d) =
      inner ℝ (Lg.Ad T0g⁻¹ (∑ i, (Lg.Ad (h i) (phiZ Lg L (q + eZ i) i) - phiZ Lg L q i)))
        (phiZ Lg L (q + d) j) := by
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_sub, inner_sub_left]
    unfold PZ
    rw [e1 i, inner_Ad, inner_Ad, ← Ad_mul_apply]
    simp only [hh, inv_mul_cancel_left, inv_inv]
    rfl
  rw [key]
  refine le_trans (abs_real_inner_le_norm _ _) ?_
  rw [LinearIsometryEquiv.norm_map, phiZ_norm]
  have h1 := (hp _ i_d (Fin.rev j)).2
  rw [mul_comm]
  refine mul_le_mul h1 ?_ (norm_nonneg _) hs0
  refine le_trans ab ?_
  linarith

end Cube7
end Lat3
end UVLean
