/- Reply 24, B2 (gradient): local estimate of the residual `(H x♭ + ℓ)_e` from the pointwise difference of the
neighbouring minimisers. No `sorry`. -/
import LongTable.S11n2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)

theorem grad_local (U : Conf n G) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y) (Cup : ℝ) (hC : 0 ≤ Cup)
    (hUp : ∀ y, Ext.Hb Lg R m U y y ≤ Cup * ∑ l, ‖y l‖ ^ 2) (hn : ∀ i, R + 2 ≤ n i / 2)
    (X Xc : Link n → Lg.𝔤) (g : ℝ) (e : Link n) (b : Lg.𝔤)
    (hstat : Ext.Hb Lg R m U Xc (Pi.single e b) + Ext.lb Lg R m g U (Pi.single e b) = 0)
    (δ2 : ℝ) (hδ : ∀ e' : Link n, Cube.dst e.1 e'.1 ≤ R + 2 → ‖(X - Xc) e'‖ ^ 2 ≤ δ2)
    (Nn : ℝ) (hcard : ((Finset.univ.filter (fun e' : Link n => Cube.dst e.1 e'.1 ≤ R + 2)).card : ℝ) ≤ Nn)
    (hδ0 : 0 ≤ δ2) :
    |Ext.Hb Lg R m U X (Pi.single e b) + Ext.lb Lg R m g U (Pi.single e b)| ≤
      Cup * Real.sqrt (Nn * δ2) * ‖b‖ := by
  set y : Link n → Lg.𝔤 := Pi.single e b with hy
  set z : Link n → Lg.𝔤 := X - Xc with hz
  set z' : Link n → Lg.𝔤 := fun l => if Cube.dst e.1 l.1 ≤ R + 2 then z l else 0 with hz'
  have hX : X = Xc + z := by simp [hz]
  have h1 : Ext.Hb Lg R m U X y + Ext.lb Lg R m g U y = Ext.Hb Lg R m U z y := by
    rw [hX, Ext.Hb_add_left]; linarith
  have h2 : Ext.Hb Lg R m U z y = Ext.Hb Lg R m U z' y := by
    have hfar : Ext.Hb Lg R m U (z - z') y = 0 := by
      refine Ext.Hb_far Lg R m U _ _ hn fun l l' hl hl' => ?_
      have hl'e : l' = e := by
        by_contra h; exact hl' (by simp [hy, h])
      subst hl'e
      by_contra hcon
      push Not at hcon
      apply hl
      simp only [Pi.sub_apply, hz']
      rw [if_pos (by rw [Cube.dst_symm]; exact hcon)]; simp
    have : z = z' + (z - z') := by abel
    conv_lhs => rw [this]
    rw [Ext.Hb_add_left, hfar]; ring
  have hy2 : ∑ l, ‖y l‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [Finset.sum_eq_single e]
    · simp [hy]
    · intro l _ hl; simp [hy, hl]
    · simp
  have hz2 : ∑ l, ‖z' l‖ ^ 2 ≤ Nn * δ2 := by
    calc ∑ l, ‖z' l‖ ^ 2 ≤ ∑ l ∈ Finset.univ.filter (fun e' : Link n => Cube.dst e.1 e'.1 ≤ R + 2), δ2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e' : Link n => Cube.dst e.1 e'.1 ≤ R + 2)]
          have h0 : ∑ l ∈ Finset.univ.filter (fun e' : Link n => ¬ Cube.dst e.1 e'.1 ≤ R + 2), ‖z' l‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun l hl => by
              have := (Finset.mem_filter.1 hl).2
              simp [hz', this]
          rw [h0, add_zero]
          exact Finset.sum_le_sum fun l hl => by
            have := (Finset.mem_filter.1 hl).2
            simp only [hz', if_pos this]; exact hδ l this
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Nn * δ2 := mul_le_mul_of_nonneg_right hcard hδ0
  have hNn : 0 ≤ Nn * δ2 := le_trans (Finset.sum_nonneg fun _ _ => by positivity) hz2
  have hcs := Hb_cs Lg R m U hP z' y
  have hb2 : (Ext.Hb Lg R m U z' y) ^ 2 ≤ (Cup * Real.sqrt (Nn * δ2) * ‖b‖) ^ 2 := by
    calc (Ext.Hb Lg R m U z' y) ^ 2 ≤ Ext.Hb Lg R m U z' z' * Ext.Hb Lg R m U y y := hcs
      _ ≤ (Cup * ∑ l, ‖z' l‖ ^ 2) * (Cup * ∑ l, ‖y l‖ ^ 2) :=
          mul_le_mul (hUp z') (hUp y) (hP y) (by positivity)
      _ ≤ (Cup * (Nn * δ2)) * (Cup * ‖b‖ ^ 2) := by
          rw [hy2]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hz2 hC) le_rfl (by positivity) (by positivity)
      _ = (Cup * Real.sqrt (Nn * δ2) * ‖b‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hNn]; ring
  rw [h1, h2]
  exact abs_le_of_sq_le_sq hb2 (by positivity)

end Blk
end Lat3
end UVLean
