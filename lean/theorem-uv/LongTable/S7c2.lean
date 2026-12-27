/- Section 7, job C (part 2): locality of standard paths in a cube, pullback from a torus, and
   covariance of the chart.  No `sorry`. -/
import LongTable.S7c1

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G]

theorem eZ_apply (μ i : Fin 3) : eZ μ i = if i = μ then 1 else 0 := by
  unfold eZ; rw [Pi.single_apply]

/-- the link `(p, μ)` lies in the cube `[0,W]³` -/
def InCube (W : ℤ) (p : ZP) (μ : Fin 3) : Prop :=
  (∀ i, 0 ≤ p i ∧ p i ≤ W) ∧ p μ + 1 ≤ W

/-- a point of the cube -/
def PtIn (W : ℤ) (p : ZP) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ W

theorem segZ_congr (W : ℤ) (L L' : ZC G) (hL : ∀ p μ, InCube W p μ → L p μ = L' p μ)
    (w : ZP) (μ : Fin 3) (k : ℤ) (h0 : PtIn W w) (h1 : PtIn W (w + k • eZ μ)) :
    segZ L w μ k = segZ L' w μ k := by
  unfold segZ
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    congr 1
    apply List.map_congr_left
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
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have hj' : (j : ℤ) < -k := by omega
    have := hL (w - (j + 1) • eZ μ) μ ?_
    · rw [this]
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

theorem ptIn_mid1 (W : ℤ) (z d : ZP) (h0 : PtIn W z) (h1 : PtIn W (z + d)) :
    PtIn W (z + (d 0) • eZ 0) := by
  intro i
  have a := h0 i
  have b := h1 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eZ_apply] at a b ⊢
  fin_cases i <;> simp at a b ⊢ <;> omega

theorem ptIn_mid2 (W : ℤ) (z d : ZP) (h0 : PtIn W z) (h1 : PtIn W (z + d)) :
    PtIn W (z + (d 0) • eZ 0 + (d 1) • eZ 1) := by
  intro i
  have a := h0 i
  have b := h1 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eZ_apply] at a b ⊢
  fin_cases i <;> simp at a b ⊢ <;> omega

theorem rawZ_congr (W : ℤ) (L L' : ZC G) (hL : ∀ p μ, InCube W p μ → L p μ = L' p μ)
    (z d : ZP) (h0 : PtIn W z) (h1 : PtIn W (z + d)) : rawZ L z d = rawZ L' z d := by
  unfold rawZ
  have m1 := ptIn_mid1 W z d h0 h1
  have m2 := ptIn_mid2 W z d h0 h1
  have e1 : z + (d 0) • eZ 0 + (d 1) • eZ 1 + (d 2) • eZ 2 = z + d := by
    funext i; fin_cases i <;> simp [eZ_apply]
  rw [segZ_congr W L L' hL z 0 (d 0) h0 m1, segZ_congr W L L' hL _ 1 (d 1) m1 m2,
    segZ_congr W L L' hL _ 2 (d 2) m2 (by rw [e1]; exact h1)]

theorem TstZ_congr (W : ℤ) (L L' : ZC G) (hL : ∀ p μ, InCube W p μ → L p μ = L' p μ)
    (z d : ZP) (h0 : PtIn W z) (h1 : PtIn W (z + d)) : TstZ L z d = TstZ L' z d := by
  classical
  unfold TstZ
  by_cases h : lexPos d
  · simp only [h, ↓reduceIte]; exact rawZ_congr W L L' hL z d h0 h1
  · simp only [h, ↓reduceIte]
    rw [rawZ_congr W L L' hL (z + d) (-d) h1 (by rw [show z + d + -d = z by abel]; exact h0)]

end Cube7
end Lat3
end UVLean
