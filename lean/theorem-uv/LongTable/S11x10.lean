/- C5, instantiation (2): counting and measurability helpers. No `sorry`. -/
import LongTable.S11x9
import LongTable.S11r7
import LongTable.S11n2

open scoped Classical
open MeasureTheory Module

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 UVLean.Lat3.Cov

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] in
/-- the number of cells `c'` whose `(r+2)`-ball meets the `(r+2)`-ball of `c0` is at most `(4r+9)³` -/
theorem M_count (c0 : Cube.CS n' N) :
    (Finset.univ.filter fun c' : Cube.CS n' N => ¬ Disjoint (Ball N (r + 2) c') (Ball N (r + 2) c0)).card
      ≤ (4 * r + 9) ^ 3 := by
  have hsub : (Finset.univ.filter fun c' : Cube.CS n' N => ¬ Disjoint (Ball N (r + 2) c') (Ball N (r + 2) c0)) ⊆
      Finset.univ.filter fun c' : Cube.CS n' N => Cube.cdc c0 c' ≤ 2 * r + 4 := by
    intro c' hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
    rw [Finset.not_disjoint_iff] at hc'
    obtain ⟨c'', h1, h2⟩ := hc'
    rw [mem_Ball] at h1 h2
    have t := Cube.cdc_tri c0 c'' c'
    have s := Cube.cdc_symm c'' c0
    have s' := Cube.cdc_symm c' c''
    omega
  have h := cdc_ball_card N c0 (2 * r + 4)
  have h2 := Finset.card_le_card hsub
  have : ((Finset.univ.filter fun c' : Cube.CS n' N => ¬ Disjoint (Ball N (r + 2) c') (Ball N (r + 2) c0)).card : ℝ)
      ≤ ((4 * r + 9) ^ 3 : ℕ) := by
    refine (Nat.cast_le.2 h2).trans (h.trans ?_)
    push_cast; apply le_of_eq; ring
  exact_mod_cast this

variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)

/-- `y ↦ (L⁰ extZ y)(z,I)` as a linear map -/
noncomputable def LuE (z : Site n') (I : Fin 3) : (Fr N n' → Lg.𝔤) →ₗ[ℝ] Lg.𝔤 where
  toFun y := Ext.L0 Lg U (extZ Lg N y) z I
  map_add' a b := by simp only [map_add, Ext.L0_add, Pi.add_apply]
  map_smul' c a := by simp only [map_smul, Ext.L0_smul, Pi.smul_apply, RingHom.id_apply]

theorem measurable_LuE (z : Site n') (I : Fin 3) : Measurable (fun y : Fr N n' → Lg.𝔤 => Ext.L0 Lg U (extZ Lg N y) z I) :=
  (LinearMap.continuous_of_finiteDimensional (LuE Lg U N z I)).measurable

end Blk
end Lat3
end UVLean
