/- Reply 24, job B2 (part 5): Riesz source of `y ↦ Hb(z,y)`, with locality and `ℓ²` bound. No `sorry`. -/
import LongTable.S11l1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)

/-- Cauchy–Schwarz for the positive semidefinite form `Hb` -/
theorem Hb_cs (U : Conf n G) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y) (a b : Link n → Lg.𝔤) :
    (Ext.Hb Lg R m U a b) ^ 2 ≤ Ext.Hb Lg R m U a a * Ext.Hb Lg R m U b b := by
  have h := discrim_le_zero (a := Ext.Hb Lg R m U b b) (b := 2 * Ext.Hb Lg R m U a b)
    (c := Ext.Hb Lg R m U a a) (fun t => by
      have := hP (a + t • b)
      rw [Ext.Hb_add_left, Ext.Hb_add_right, Ext.Hb_add_right, Ext.Hb_smul_left, Ext.Hb_smul_right,
        Ext.Hb_smul_left, Ext.Hb_smul_right, Ext.Hb_symm Lg R m U b a] at this
      nlinarith)
  unfold discrim at h
  nlinarith

/-- `b ↦ Hb(z, e ⊗ b)` -/
noncomputable def fH (U : Conf n G) (z : Link n → Lg.𝔤) (e : Link n) : Lg.𝔤 →ₗ[ℝ] ℝ where
  toFun b := Ext.Hb Lg R m U z (Pi.single e b)
  map_add' b b' := by
    have : (Pi.single e (b + b') : Link n → Lg.𝔤) = Pi.single e b + Pi.single e b' := by
      funext l; by_cases h : l = e
      · subst h; simp
      · simp [h]
    rw [this, Ext.Hb_add_right]
  map_smul' c b := by
    have : (Pi.single e (c • b) : Link n → Lg.𝔤) = c • Pi.single e b := by
      funext l; by_cases h : l = e
      · subst h; simp
      · simp [Pi.single_apply, h]
    rw [this, Ext.Hb_smul_right]; simp

/-- Riesz vector of `y ↦ Hb(z,y)` -/
noncomputable def rv (U : Conf n G) (z : Link n → Lg.𝔤) (e : Link n) : Lg.𝔤 :=
  (InnerProductSpace.toDual ℝ Lg.𝔤).symm (LinearMap.toContinuousLinearMap (fH Lg R m U z e))

theorem inner_rv (U : Conf n G) (z : Link n → Lg.𝔤) (e : Link n) (b : Lg.𝔤) :
    inner ℝ b (rv Lg R m U z e) = Ext.Hb Lg R m U z (Pi.single e b) := by
  unfold rv
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rfl

theorem Hb_eq_rv (U : Conf n G) (z y : Link n → Lg.𝔤) :
    Ext.Hb Lg R m U z y = ∑ l, inner ℝ (y l) (rv Lg R m U z l) := by
  have hsum : y = ∑ l, (Pi.single l (y l) : Link n → Lg.𝔤) := (Finset.univ_sum_single y).symm
  conv_lhs => rw [hsum]
  rw [show Ext.Hb Lg R m U z (∑ l, (Pi.single l (y l) : Link n → Lg.𝔤)) =
      ∑ l, Ext.Hb Lg R m U z (Pi.single l (y l)) from map_sum (Ext.HbR Lg R m U z) _ _]
  exact Finset.sum_congr rfl fun l _ => (inner_rv Lg R m U z l (y l)).symm

theorem rv_local (U : Conf n G) (z : Link n → Lg.𝔤) (hn : ∀ i, R + 2 ≤ n i / 2) (e : Link n)
    (hne : rv Lg R m U z e ≠ 0) : ∃ l', z l' ≠ 0 ∧ Cube.dst e.1 l'.1 ≤ R + 2 := by
  by_contra hc
  push Not at hc
  apply hne
  have : ∀ b, inner ℝ b (rv Lg R m U z e) = 0 := fun b => by
    rw [inner_rv]
    refine Ext.Hb_far Lg R m U z _ hn fun l l' hl hl' => ?_
    have : l' = e := by
      by_contra h; exact hl' (by simp [Pi.single_apply, h])
    subst this
    have := hc l hl
    rw [Cube.dst_symm]; exact this
  exact inner_self_eq_zero.1 (this _)

theorem rv_l2 (U : Conf n G) (z : Link n → Lg.𝔤) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y) (Cup : ℝ) (hC : 0 ≤ Cup)
    (hUp : ∀ y, Ext.Hb Lg R m U y y ≤ Cup * ∑ l, ‖y l‖ ^ 2) :
    ∑ l, ‖rv Lg R m U z l‖ ^ 2 ≤ Cup ^ 2 * ∑ l, ‖z l‖ ^ 2 := by
  set j : Link n → Lg.𝔤 := fun l => rv Lg R m U z l with hj
  set P := ∑ l, ‖j l‖ ^ 2 with hPdef
  set Z := ∑ l, ‖z l‖ ^ 2 with hZ
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => by positivity
  have hPe : Ext.Hb Lg R m U z j = P := by
    rw [Hb_eq_rv Lg R m U z j]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [hj, real_inner_self_eq_norm_sq]
  have hcs := Hb_cs Lg R m U hP z j
  rw [hPe] at hcs
  have h1 := hUp z
  have h2 := hUp j
  have h3 : P ^ 2 ≤ Cup * Z * (Cup * P) := by
    calc P ^ 2 ≤ Ext.Hb Lg R m U z z * Ext.Hb Lg R m U j j := hcs
      _ ≤ (Cup * Z) * (Cup * P) := mul_le_mul h1 h2 (hP j) (by positivity)
  rcases hP0.eq_or_lt with h0 | h0
  · rw [← h0] at *; simp only [hPdef] at *; positivity
  · have : P ≤ Cup ^ 2 * Z := by nlinarith
    exact this

end Blk
end Lat3
end UVLean
