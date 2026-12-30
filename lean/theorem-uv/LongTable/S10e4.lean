/- Reply 22, A7 (second half), part 4: the entries of `H_V` and `H_1` in a good region. No `sorry`. -/
import LongTable.S10e3

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

theorem dsp_neg_single (μ : Fin 3) : dsp n (-(Pi.single μ (1 : ℤ))) = -ee n μ := by
  funext i
  by_cases h : i = μ
  · subst h; simp [dsp, ee]
  · simp [dsp, ee, Pi.single_apply, h]

theorem neg_single_range (μ : Fin 3) : ∀ i, -1 ≤ (-(Pi.single μ (1 : ℤ)) : Fin 3 → ℤ) i ∧
    (-(Pi.single μ (1 : ℤ)) : Fin 3 → ℤ) i ≤ 1 := by
  intro i
  by_cases h : i = μ
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem back_shift (z : Site n) (μ : Fin 3) : z = shift μ z + dsp n (-(Pi.single μ (1 : ℤ))) := by
  rw [dsp_neg_single, shift]; abel

/-- if `L⁰x` is non-zero at `z` then `z` is within one step of the base of a link where `x ≠ 0` -/
theorem L0_ne_zero (x : Link n → Lg.𝔤) (z : Site n) (I : Fin 3) (h : L0 Lg 1 x z I ≠ 0) :
    ∃ l : Link n, x l ≠ 0 ∧ ∃ δ : Fin 3 → ℤ, (∀ i, -1 ≤ δ i ∧ δ i ≤ 1) ∧ z = l.1 + dsp n δ := by
  rw [L0_one] at h
  set μ := (planeDirs I).1
  set ν := (planeDirs I).2
  by_contra hcon
  push_neg at hcon
  have key : ∀ l : Link n, ∀ δ : Fin 3 → ℤ, (∀ i, -1 ≤ δ i ∧ δ i ≤ 1) → z = l.1 + dsp n δ → x l = 0 := by
    intro l δ hδ hz
    by_contra hx
    exact hcon l hx δ hδ hz
  have z0 : dsp n (0 : Fin 3 → ℤ) = 0 := by funext i; simp [dsp]
  have a1 : x (z, μ) = 0 := key (z, μ) 0 (fun i => by simp) (by rw [z0]; simp)
  have a2 : x (z, ν) = 0 := key (z, ν) 0 (fun i => by simp) (by rw [z0]; simp)
  have a3 : x (shift μ z, ν) = 0 := key (shift μ z, ν) _ (neg_single_range μ) (back_shift z μ)
  have a4 : x (shift ν z, μ) = 0 := key (shift ν z, μ) _ (neg_single_range ν) (back_shift z ν)
  apply h
  rw [a1, a2, a3, a4]; simp

theorem v_loc (x : Link n → Lg.𝔤) (z : Site n) (μ ν : Fin 3) (h : x (shift μ z, ν) ≠ 0) :
    ∃ l : Link n, x l ≠ 0 ∧ ∃ δ : Fin 3 → ℤ, (∀ i, -1 ≤ δ i ∧ δ i ≤ 1) ∧ z = l.1 + dsp n δ :=
  ⟨(shift μ z, ν), h, _, neg_single_range μ, back_shift z μ⟩

/-- A7 (second half): if all links of `V` within `R+1` of a support link of `x` or `y` are `t`-close
to `1`, then `⟨y, (H_V − H_1) x⟩` is bounded by `432 M |B_R| C (1 + 3R) t ‖x‖₁‖y‖₁`. -/
theorem Hb_close_loc (E : LieEst Lg) (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (M : ℝ)
    (hm : ∀ I J d, |m I J d| ≤ M) (V : Conf n G) (x y : Link n → Lg.𝔤) (t : ℝ) (ht : 0 ≤ t)
    (hgood : ∀ l : Link n, (x l ≠ 0 ∨ y l ≠ 0) → ∀ e ∈ Bx (R + 1), ∀ ν, Lg.dist1 (V (l.1 + dsp n e, ν)) ≤ t) :
    |Hb Lg R m V x y - Hb Lg R m 1 x y| ≤
      432 * M * (Bx R).card * E.C * (t + 3 * R * t) * nx1 Lg x * nx1 Lg y := by
  have hδ : ∀ δ : Fin 3 → ℤ, (∀ i, -1 ≤ δ i ∧ δ i ≤ 1) → δ ∈ Bx (R + 1) := by
    intro δ h; rw [mem_Bx]; intro i; have := h i; push_cast; omega
  have hloc : ∀ (w : Link n → Lg.𝔤), (∀ l, w l ≠ 0 → x l ≠ 0 ∨ y l ≠ 0) → ∀ z : Site n, ∀ I : Fin 3, L0 Lg 1 w z I ≠ 0 →
      ∀ d ∈ Bx R, ∀ ν, Lg.dist1 (V (z + dsp n d, ν)) ≤ t := by
    intro w hw z I h d hd ν
    obtain ⟨l, hl, δ, hδ1, hz⟩ := L0_ne_zero Lg w z I h
    have : z + dsp n d = l.1 + dsp n (δ + d) := by rw [hz, dsp_add, add_assoc]
    rw [this]
    refine hgood l (hw l hl) (δ + d) ?_ ν
    have h1 := (mem_Bx R d).1 hd
    rw [mem_Bx]; intro i; have := hδ1 i; have := h1 i; simp only [Pi.add_apply]; push_cast; omega
  have hlocv : ∀ (w : Link n → Lg.𝔤), (∀ l, w l ≠ 0 → x l ≠ 0 ∨ y l ≠ 0) → ∀ z μ ν, w (shift μ z, ν) ≠ 0 →
      Lg.dist1 (V (z, μ)) ≤ t := by
    intro w hw z μ ν h
    obtain ⟨l, hl, δ, hδ1, hz⟩ := v_loc Lg w z μ ν h
    have z0 : z = l.1 + dsp n δ := hz
    rw [z0]
    exact hgood l (hw l hl) δ (hδ _ hδ1) μ
  have hx : ∀ l, x l ≠ 0 → x l ≠ 0 ∨ y l ≠ 0 := fun l h => Or.inl h
  have hy : ∀ l, y l ≠ 0 → x l ≠ 0 ∨ y l ≠ 0 := fun l h => Or.inr h
  refine Hb_close Lg E R m M hm V x y t (3 * R * t) ht (by positivity) (hlocv x hx) (hlocv y hy) ?_ ?_
  · intro z d hd I J h1 h2
    exact Tst_dist Lg E R V z d hd t ht (hloc x hx z I h1)
  · intro z d hd I J h1 h2
    exact Tst_dist Lg E R V z d hd t ht (hloc y hy z I h1)

end Ext
end Lat3
end UVLean
