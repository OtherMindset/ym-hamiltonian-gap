/- Section 7, job C (part 6): `dist1` bounds for the standard paths in a cube whose links are small.
   No `sorry`. -/
import LongTable.S7c2
import LongTable.S7a8

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

theorem dist1_listprod (Lg : LieData G) (E : LieEst Lg) {α : Type} (f : α → G) (B : ℝ) :
    ∀ l : List α, (∀ x ∈ l, Lg.dist1 (f x) ≤ B) → Lg.dist1 (l.map f).prod ≤ l.length * B := by
  intro l
  induction l with
  | nil => intro _; simp [Lg.dist1_one]
  | cons a l ih =>
    intro h
    rw [List.map_cons, List.prod_cons]
    refine le_trans (E.dist_mul _ _) ?_
    have h1 := h a (List.mem_cons_self)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons]
    push_cast
    linarith

/-- the `ℓ¹` length of a displacement -/
def n1 (d : ZP) : ℕ := (d 0).natAbs + (d 1).natAbs + (d 2).natAbs

theorem segZ_dist (Lg : LieData G) (E : LieEst Lg) (W : ℤ) (B : ℝ) (L : ZC G)
    (hL : ∀ p μ, InCube W p μ → Lg.dist1 (L p μ) ≤ B) (w : ZP) (μ : Fin 3) (k : ℤ)
    (h0 : PtIn W w) (h1 : PtIn W (w + k • eZ μ)) :
    Lg.dist1 (segZ L w μ k) ≤ (k.natAbs : ℝ) * B := by
  unfold segZ
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    have := dist1_listprod Lg E (fun j : ℕ => L (w + j • eZ μ) μ) B (List.range k.toNat) ?_
    · have e : k.toNat = k.natAbs := by omega
      simpa [e] using this
    intro j hj
    rw [List.mem_range] at hj
    apply hL
    have hj' : (j : ℤ) < k := by omega
    refine ⟨fun i => ?_, ?_⟩
    · have a := h0 i
      have b := h1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eZ_apply] at b ⊢
      by_cases hi : i = μ
      · subst hi; simp at b ⊢; omega
      · simp [hi] at b ⊢; omega
    · have b := h1 μ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eZ_apply] at b ⊢
      simp at b ⊢; omega
  · simp only [hk, ↓reduceIte]
    have := dist1_listprod Lg E (fun j : ℕ => (L (w - (j + 1) • eZ μ) μ)⁻¹) B (List.range (-k).toNat) ?_
    · have e : (-k).toNat = k.natAbs := by omega
      simpa [e] using this
    intro j hj
    rw [List.mem_range] at hj
    have hj' : (j : ℤ) < -k := by omega
    show Lg.dist1 (L (w - (j + 1) • eZ μ) μ)⁻¹ ≤ B
    rw [Lg.dist1_inv]
    apply hL
    refine ⟨fun i => ?_, ?_⟩
    · have a := h0 i
      have b := h1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eZ_apply] at a b ⊢
      by_cases hi : i = μ
      · subst hi; simp at a b ⊢; omega
      · simp [hi] at a b ⊢; omega
    · have a := h0 μ
      have b := h1 μ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eZ_apply] at a b ⊢
      simp at a b ⊢; omega

theorem rawZ_dist (Lg : LieData G) (E : LieEst Lg) (W : ℤ) (B : ℝ) (L : ZC G)
    (hL : ∀ p μ, InCube W p μ → Lg.dist1 (L p μ) ≤ B) (z d : ZP)
    (h0 : PtIn W z) (h1 : PtIn W (z + d)) :
    Lg.dist1 (rawZ L z d) ≤ (n1 d : ℝ) * B := by
  unfold rawZ
  have m1 := ptIn_mid1 W z d h0 h1
  have m2 := ptIn_mid2 W z d h0 h1
  have e1 : z + (d 0) • eZ 0 + (d 1) • eZ 1 + (d 2) • eZ 2 = z + d := by
    funext i; fin_cases i <;> simp [eZ_apply]
  have a := segZ_dist Lg E W B L hL z 0 (d 0) h0 m1
  have b := segZ_dist Lg E W B L hL _ 1 (d 1) m1 m2
  have c := segZ_dist Lg E W B L hL _ 2 (d 2) m2 (by rw [e1]; exact h1)
  refine le_trans (E.dist_mul _ _) ?_
  have := E.dist_mul (segZ L z 0 (d 0)) (segZ L (z + d 0 • eZ 0) 1 (d 1))
  unfold n1
  push_cast
  nlinarith [this, a, b, c]

theorem TstZ_dist (Lg : LieData G) (E : LieEst Lg) (W : ℤ) (B : ℝ) (L : ZC G)
    (hL : ∀ p μ, InCube W p μ → Lg.dist1 (L p μ) ≤ B) (z d : ZP)
    (h0 : PtIn W z) (h1 : PtIn W (z + d)) :
    Lg.dist1 (TstZ L z d) ≤ (n1 d : ℝ) * B := by
  classical
  unfold TstZ
  by_cases h : lexPos d
  · simp only [h, ↓reduceIte]; exact rawZ_dist Lg E W B L hL z d h0 h1
  · simp only [h, ↓reduceIte]
    rw [Lg.dist1_inv]
    have := rawZ_dist Lg E W B L hL (z + d) (-d) h1 (by rw [show z + d + -d = z by abel]; exact h0)
    have e : n1 (-d) = n1 d := by unfold n1; simp
    rwa [e] at this

end Cube7
end Lat3
end UVLean
