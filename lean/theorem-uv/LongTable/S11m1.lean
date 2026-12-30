/- Reply 24, job B2 (part 6): difference of two local Dirichlet minimisers decays away from the boundary. No `sorry`. -/
import LongTable.S11l2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- **B2, difference.**  `x` stationary on `𝓧_{S₁}`, `x'` stationary on `𝓧_{S₂}` (same `g`, same `V`), `S₀ ⊆ S₁ ∩ S₂`.
`D₀` = `x − x'` with the links of closed cells outside `S₀` set to `0`.  Then at every link `l₀` within `N` of `z₀`
not in a closed cell outside `S₀`:  `‖D_{l₀}‖² ≤ 4 C_B1 e^{2/W} e^{-2ϱ/W} Cup² Σ‖x−x'‖²`
provided the links of closed cells outside `S₀` are at distance `≥ (ϱ+1)N` from `z₀`. -/
theorem B2_diff (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n' : Tor) (N : ℕ) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → R + 2 ≤ N →
    (∀ i, R + 2 ≤ n' i / 2) →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    ∀ (M : ℝ), 0 ≤ M → (∀ I J d, |m I J d| ≤ M) →
    ∀ (V : Conf n' G) (hh : Site n' → G) (t : ℝ), 0 ≤ t →
    ∀ (S₀ S₁ S₂ : Finset (Cube.CS n' N)), S₀ ⊆ S₁ → S₀ ⊆ S₂ →
    (∀ l : Link n', isFree N l → (∀ c, c ∉ S₀ → ¬ linkInClosedCell N c l) →
      ∀ e' ∈ Bx (R + 1), ∀ ν, Lg.dist1 (gact hh V (l.1 + dsp n' e', ν)) ≤ t) →
    8 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
      (432 * M * (Bx R).card * E.C * (t + 3 * R * t)) ^ 2 * (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3) ^ 2 ≤ 1 / 2 →
    ∀ (g : ℝ) (Cup : ℝ), 0 ≤ Cup →
    (∀ y, 0 ≤ Ext.Hb Lg R m V y y) → (∀ y, Ext.Hb Lg R m V y y ≤ Cup * ∑ l, ‖y l‖ ^ 2) →
    ∀ (x x' : Link n' → Lg.𝔤), DirStat Lg R m g V N S₁ x → DirStat Lg R m g V N S₂ x' →
    ∀ W : ℝ, 0 < W → C0 * κ ^ 2 * Real.log (2 * N) ≤ W →
    ∀ (z0 : Site n') (ϱ : ℝ),
    (∀ l', (∃ c, c ∉ S₀ ∧ linkInClosedCell N c l') → (ϱ + 1) * N ≤ Cube.dst l'.1 z0) →
    ∀ (a : ℕ) (l0 : Link n'), Cube.dst l0.1 z0 ≤ a * N → (∀ c, c ∉ S₀ → ¬ linkInClosedCell N c l0) →
    ‖(x - x') l0‖ ^ 2 ≤ 4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) * (Real.exp (2 * a / W) * Real.exp (-2 * ϱ / W)) *
      (Cup ^ 2 * ∑ l, ‖(x - x') l‖ ^ 2) := by
  obtain ⟨C0, hC0, hB⟩ := B1_decay Lg E E3 hρ
  refine ⟨C0, hC0, ?_⟩
  intro n' N _ _ hN2 hd h4 R hR hRN hRN2 hn2 κ m hm Wa hWa1 hWa hn' M hM0 hmM V hh t ht S₀ S₁ S₂ h01 h02 hgood hsmall
    g Cup hCup hP hUp x x' hx hx' W hWpos hW z0 ϱ hfar a l0 hl0 hl0'
  set D : Link n' → Lg.𝔤 := x - x' with hD
  set D₀ : Link n' → Lg.𝔤 := fun l => if ∃ c, c ∉ S₀ ∧ linkInClosedCell N c l then 0 else D l with hD₀
  have hDfree : ∀ l, ¬ isFree N l → D l = 0 := fun l hl => by
    simp [hD, hx.1.1 l hl, hx'.1.1 l hl]
  have hD₀1 : ∀ l, ¬ isFree N l → D₀ l = 0 := fun l hl => by
    simp only [hD₀]; split_ifs <;> simp [hDfree l hl]
  have hD₀2 : ∀ c, c ∉ S₀ → ∀ l, linkInClosedCell N c l → D₀ l = 0 := fun c hc l hl => by
    simp only [hD₀]; rw [if_pos ⟨c, hc, hl⟩]
  -- stationarity of D on 𝓧_{S₀}
  have hstat : ∀ y, (∀ l, ¬ isFree N l → y l = 0) → (∀ c, c ∉ S₀ → ∀ l, linkInClosedCell N c l → y l = 0) →
      Ext.Hb Lg R m V D y = 0 := by
    intro y hy1 hy2
    have e1 := hx.2 y ⟨hy1, fun c hc l hl => hy2 c (fun h => hc (h01 h)) l hl⟩
    have e2 := hx'.2 y ⟨hy1, fun c hc l hl => hy2 c (fun h => hc (h02 h)) l hl⟩
    have : x - x' = x + (-1 : ℝ) • x' := by simp [sub_eq_add_neg]
    rw [hD, this, Ext.Hb_add_left, Ext.Hb_smul_left]; linarith
  set z : Link n' → Lg.𝔤 := D - D₀ with hz
  set j : Link n' → Lg.𝔤 := fun l => -(rv Lg R m V z l) with hj
  have hHb : ∀ y, (∀ l, ¬ isFree N l → y l = 0) → (∀ c, c ∉ S₀ → ∀ l, linkInClosedCell N c l → y l = 0) →
      Ext.Hb Lg R m V D₀ y = ∑ l, inner ℝ (y l) (j l) := by
    intro y hy1 hy2
    have e : D = D₀ + z := by simp [hz]
    have h1 := hstat y hy1 hy2
    rw [e, Ext.Hb_add_left] at h1
    rw [Hb_eq_rv Lg R m V z y] at h1
    have : ∑ l, inner ℝ (y l) (j l) = -∑ l, inner ℝ (y l) (rv Lg R m V z l) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by simp [hj]
    rw [this]; linarith
  have hzsupp : ∀ l', z l' ≠ 0 → ∃ c, c ∉ S₀ ∧ linkInClosedCell N c l' := by
    intro l' hl'
    by_contra hc
    apply hl'
    simp only [hz, Pi.sub_apply, hD₀]
    rw [if_neg hc]; simp
  have hjsupp : ∀ l, j l ≠ 0 → ϱ * N ≤ Cube.dst l.1 z0 := by
    intro l hl
    have hr : rv Lg R m V z l ≠ 0 := fun h => hl (by simp [hj, h])
    obtain ⟨l', hl'z, hdl⟩ := rv_local Lg R m V z hn2 l hr
    have h1 := hfar l' (hzsupp l' hl'z)
    have h2 : Cube.dst l'.1 z0 ≤ Cube.dst l'.1 l.1 + Cube.dst l.1 z0 := dst_tri l'.1 l.1 z0
    have h3 : Cube.dst l'.1 l.1 ≤ R + 2 := by rw [Cube.dst_symm]; exact hdl
    have h4 : (Cube.dst l'.1 z0 : ℝ) ≤ (R + 2 : ℕ) + Cube.dst l.1 z0 := by exact_mod_cast h2.trans (by omega)
    have h5 : ((R + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hRN2
    nlinarith
  have hl2 : ∑ l, ‖j l‖ ^ 2 ≤ Cup ^ 2 * ∑ l, ‖D l‖ ^ 2 := by
    have h1 : ∑ l, ‖j l‖ ^ 2 ≤ Cup ^ 2 * ∑ l, ‖z l‖ ^ 2 := by
      simpa [hj] using rv_l2 Lg R m V z hP Cup hCup hUp
    refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by positivity))
    have : ‖z l‖ ≤ ‖D l‖ := by
      simp only [hz, Pi.sub_apply, hD₀]
      split_ifs <;> simp
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have key := hB n' N hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' M hM0 hmM V hh t ht S₀ hgood hsmall D₀ hD₀1 hD₀2 j hHb
    W hWpos hW z0 ϱ hjsupp a l0 hl0
  have hDl : D₀ l0 = D l0 := by
    simp only [hD₀]; rw [if_neg (by rintro ⟨c, hc, h⟩; exact hl0' c hc h)]
  rw [hDl] at key
  refine key.trans ?_
  have hK : 0 ≤ 4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) * (Real.exp (2 * a / W) * Real.exp (-2 * ϱ / W)) := by
    have : 0 < Lg.ρ := lt_of_lt_of_le one_pos hρ
    have : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  exact mul_le_mul_of_nonneg_left hl2 hK

end Blk
end Lat3
end UVLean
