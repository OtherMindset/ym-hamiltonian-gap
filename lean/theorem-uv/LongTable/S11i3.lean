/- Reply 24, job B1, general `V` (part 3): the source `δ = (H_V - H_1) x` as a vector field.
No `sorry`. -/
import LongTable.S11i2

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov
open scoped Classical

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]
  (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)

theorem Hb_add_right (v : Conf n G) (x y y' : Link n → Lg.𝔤) :
    Hb Lg R m v x (y + y') = Hb Lg R m v x y + Hb Lg R m v x y' := by
  rw [Hb_symm, Hb_add_left, Hb_symm Lg R m v y x, Hb_symm Lg R m v y' x]

theorem Hb_smul_right (v : Conf n G) (c : ℝ) (x y : Link n → Lg.𝔤) :
    Hb Lg R m v x (c • y) = c * Hb Lg R m v x y := by
  rw [Hb_symm, Hb_smul_left, Hb_symm Lg R m v y x]

theorem Hb_zero_right (v : Conf n G) (x : Link n → Lg.𝔤) : Hb Lg R m v x 0 = 0 := by
  have := Hb_smul_right Lg R m v 0 x 0
  simpa using this

/-- `b ↦ ⟨(H_V − H_1) x, e ⊗ b⟩` -/
noncomputable def fl (v : Conf n G) (x : Link n → Lg.𝔤) (e : Link n) : Lg.𝔤 →ₗ[ℝ] ℝ where
  toFun b := Hb Lg R m v x (Pi.single e b) - Hb Lg R m 1 x (Pi.single e b)
  map_add' b b' := by
    have : (Pi.single e (b + b') : Link n → Lg.𝔤) = Pi.single e b + Pi.single e b' := by
      funext l; by_cases h : l = e
      · subst h; simp
      · simp [h]
    rw [this, Hb_add_right, Hb_add_right]; ring
  map_smul' c b := by
    have : (Pi.single e (c • b) : Link n → Lg.𝔤) = c • Pi.single e b := by
      funext l; by_cases h : l = e
      · subst h; simp
      · simp [Pi.single_apply, h]
    rw [this, Hb_smul_right, Hb_smul_right]; simp only [RingHom.id_apply, smul_eq_mul]; ring

/-- the Riesz vector of `fl` at the links of `A`, `0` elsewhere -/
noncomputable def delta (v : Conf n G) (x : Link n → Lg.𝔤) (A : Link n → Prop) (e : Link n) : Lg.𝔤 :=
  if A e then (InnerProductSpace.toDual ℝ Lg.𝔤).symm (LinearMap.toContinuousLinearMap (fl Lg R m v x e))
  else 0

theorem inner_delta (v : Conf n G) (x : Link n → Lg.𝔤) (A : Link n → Prop) (e : Link n) (he : A e)
    (b : Lg.𝔤) : inner ℝ b (delta Lg R m v x A e) = fl Lg R m v x e b := by
  unfold delta
  rw [if_pos he, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rfl

theorem norm_delta (v : Conf n G) (x : Link n → Lg.𝔤) (A : Link n → Prop) (e : Link n) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ b : Lg.𝔤, |fl Lg R m v x e b| ≤ B * ‖b‖) : ‖delta Lg R m v x A e‖ ≤ B := by
  by_cases he : A e
  · set d := delta Lg R m v x A e with hd
    have h1 : ‖d‖ ^ 2 ≤ B * ‖d‖ := by
      have := hB d
      have h2 : inner ℝ d d = fl Lg R m v x e d := inner_delta Lg R m v x A e he d
      rw [real_inner_self_eq_norm_sq] at h2
      rw [← h2] at this
      exact (le_abs_self _).trans this
    rcases (norm_nonneg d).eq_or_lt with h0 | h0
    · rw [← h0]; exact hB0
    · nlinarith
  · unfold delta; rw [if_neg he]; simpa using hB0

/-- `Hb v x` as an additive map in the second argument -/
noncomputable def HbR (v : Conf n G) (x : Link n → Lg.𝔤) : (Link n → Lg.𝔤) →+ ℝ :=
  AddMonoidHom.mk' (fun y => Hb Lg R m v x y) (fun y y' => Hb_add_right Lg R m v x y y')

theorem Hb_diff_eq (v : Conf n G) (x : Link n → Lg.𝔤) (A : Link n → Prop) (y : Link n → Lg.𝔤)
    (hy : ∀ l, y l ≠ 0 → A l) :
    Hb Lg R m v x y - Hb Lg R m 1 x y = ∑ l, inner ℝ (y l) (delta Lg R m v x A l) := by
  have hsum : y = ∑ l, (Pi.single l (y l) : Link n → Lg.𝔤) := (Finset.univ_sum_single y).symm
  have e1 : Hb Lg R m v x y = ∑ l, Hb Lg R m v x (Pi.single l (y l)) := by
    conv_lhs => rw [hsum]
    exact map_sum (HbR Lg R m v x) _ _
  have e2 : Hb Lg R m 1 x y = ∑ l, Hb Lg R m 1 x (Pi.single l (y l)) := by
    conv_lhs => rw [hsum]
    exact map_sum (HbR Lg R m 1 x) _ _
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : y l = 0
  · rw [h]; simp [Hb_zero_right]
  · rw [inner_delta Lg R m v x A l (hy l h)]; rfl

theorem fl_bound (E : LieEst Lg) (M : ℝ) (hm : ∀ I J d, |m I J d| ≤ M) (V : Conf n G)
    (x : Link n → Lg.𝔤) (A : Link n → Prop) (t : ℝ) (ht : 0 ≤ t) (hn : ∀ i, R + 2 ≤ n i / 2)
    (hxA : ∀ l, x l ≠ 0 → A l)
    (hgood : ∀ l, A l → ∀ e' ∈ Bx (R + 1), ∀ ν, Lg.dist1 (V (l.1 + dsp n e', ν)) ≤ t)
    (e : Link n) (he : A e) (b : Lg.𝔤) :
    |fl Lg R m V x e b| ≤
      (432 * M * (Bx R).card * E.C * (t + 3 * R * t) *
        ∑ l ∈ Finset.univ.filter (fun l : Link n => Cube.dst l.1 e.1 ≤ R + 2), ‖x l‖) * ‖b‖ := by
  set y : Link n → Lg.𝔤 := Pi.single e b with hy
  set x' : Link n → Lg.𝔤 := fun l => if Cube.dst l.1 e.1 ≤ R + 2 then x l else 0 with hx'
  have hy0 : ∀ l, y l ≠ 0 → l = e := fun l hl => by
    by_contra h; exact hl (by simp [hy, h])
  have hfar : ∀ w : Link n → Lg.𝔤, w = x - x' → ∀ V' : Conf n G, Hb Lg R m V' w y = 0 := by
    intro w hw V'
    refine Hb_far Lg R m V' w y hn fun l l' h1 h2 => ?_
    have hl' := hy0 l' h2
    subst hl'
    by_contra hc
    push Not at hc
    apply h1
    rw [hw]
    simp [hx', hc]
  have hsplit : ∀ V' : Conf n G, Hb Lg R m V' x y = Hb Lg R m V' x' y := by
    intro V'
    have e1 : x = x' + (x - x') := by abel
    conv_lhs => rw [e1]
    rw [Hb_add_left, hfar (x - x') rfl V']; ring
  have hcl := Hb_close_loc Lg E R m M hm V x' y t ht (fun l hl e' he' ν => by
    rcases hl with hl | hl
    · have : x l ≠ 0 := by
        intro h0; apply hl; simp [hx', h0]
      exact hgood l (hxA l this) e' he' ν
    · rw [hy0 l hl] at *; exact hgood e he e' he' ν)
  have hn1 : nx1 Lg y = ‖b‖ := by
    unfold nx1
    rw [Finset.sum_eq_single e]
    · simp [hy]
    · intro l _ hl; simp [hy, hl]
    · intro h; exact absurd (Finset.mem_univ e) h
  have hn2 : nx1 Lg x' = ∑ l ∈ Finset.univ.filter (fun l : Link n => Cube.dst l.1 e.1 ≤ R + 2), ‖x l‖ := by
    unfold nx1
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ => by simp [hx']; split_ifs <;> simp
  show |Hb Lg R m V x y - Hb Lg R m 1 x y| ≤ _
  rw [hsplit V, hsplit 1]
  refine hcl.trans (le_of_eq ?_)
  rw [hn1, hn2]

end Ext
end Lat3
end UVLean
