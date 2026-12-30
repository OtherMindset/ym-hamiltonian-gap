/- Reply 24, job B1 step 1 (part 2): at `V = 1`, `L⁰`, `qb` and `H_1` on colour-`e` fields are
the scalar objects `dT`, `m_P`. No `sorry`. -/
import LongTable.S11h1
import LongTable.S10f2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem qb_one_eq (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (φ ψ : Site n' → Fin 3 → Lg.𝔤) :
    Ext.qb Lg R m (Ext.T0 Lg (1 : Conf n' G)) φ ψ =
      ∑ z : Site n', ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, m I J d * inner ℝ (φ z I) (ψ (z + dsp n' d) J) := by
  unfold Ext.qb Ext.T0
  simp [Ext.Tst_one]

theorem L0_one_smul (e : Lg.𝔤) (X : Link n' → ℝ) (z : Site n') (I : Fin 3) :
    Ext.L0 Lg (1 : Conf n' G) (fun l => X l • e) z I = Cube.dT X (z, I) • e := by
  unfold Ext.L0 Cube.dT
  simp only [Pi.one_apply, map_one]
  simp [sub_smul, add_smul]

theorem inner_L0_one (e : Lg.𝔤) (x : Link n' → Lg.𝔤) (z : Site n') (I : Fin 3) :
    inner ℝ (Ext.L0 Lg (1 : Conf n' G) x z I) e = Cube.dT (fun l => inner ℝ (x l) e) (z, I) := by
  unfold Ext.L0 Cube.dT
  simp only [Pi.one_apply, map_one]
  simp [inner_sub_left, inner_add_left]


theorem dotP_mulP_comm (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (hs : ∀ I J d, m I J d = m J I (-d))
    (F F' : Site n' × Fin 3 → ℝ) :
    Decay.dotP Finset.univ F (Decay.mulP Finset.univ (mP R m) F') =
      Decay.dotP Finset.univ F' (Decay.mulP Finset.univ (mP R m) F) := by
  unfold Decay.dotP Decay.mulP
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [mP_symm R m hs u v]; ring

theorem qb_scalar (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (e : Lg.𝔤) (he : ‖e‖ = 1)
    (F F' : Site n' × Fin 3 → ℝ) :
    Ext.qb Lg R m (Ext.T0 Lg (1 : Conf n' G)) (fun z I => F (z, I) • e) (fun z I => F' (z, I) • e) =
      Decay.dotP Finset.univ F (Decay.mulP Finset.univ (mP R m) F') := by
  rw [qb_one_eq, form_mP]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun d _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring

theorem sq_scalar (e : Lg.𝔤) (he : ‖e‖ = 1) (F : Site n' × Fin 3 → ℝ) :
    Cov.sq (fun z I => F (z, I) • e) = Decay.dotP Finset.univ F F := by
  unfold Cov.sq Decay.dotP
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun I _ => ?_
  rw [norm_smul, he]; simp; ring

theorem Hb_scalar (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (hs : ∀ I J d, m I J d = m J I (-d))
    (e : Lg.𝔤) (he : ‖e‖ = 1) (x : Link n' → Lg.𝔤) (y : Link n' → ℝ) :
    Ext.Hb Lg R m (1 : Conf n' G) x (fun l => y l • e) =
      Decay.dotP Finset.univ (Cube.dT y)
        (Decay.mulP Finset.univ (mP R m) (Cube.dT (fun l => inner ℝ (x l) e))) := by
  have hL : Ext.L0 Lg (1 : Conf n' G) (fun l => y l • e) = fun z I => Cube.dT y (z, I) • e := by
    funext z I; exact L0_one_smul Lg e y z I
  unfold Ext.Hb
  rw [hL]
  have h1 : Ext.qb Lg R m (Ext.T0 Lg (1 : Conf n' G)) (fun z I => Cube.dT y (z, I) • e)
      (Ext.L0 Lg (1 : Conf n' G) x) =
      Decay.dotP Finset.univ (Cube.dT y)
        (Decay.mulP Finset.univ (mP R m) (Cube.dT (fun l => inner ℝ (x l) e))) := by
    rw [qb_one_eq, form_mP]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
      Finset.sum_congr rfl fun d _ => ?_
    rw [real_inner_smul_left, ← real_inner_comm, inner_L0_one]; ring
  have h2 : Ext.qb Lg R m (Ext.T0 Lg (1 : Conf n' G)) (Ext.L0 Lg (1 : Conf n' G) x)
      (fun z I => Cube.dT y (z, I) • e) =
      Decay.dotP Finset.univ (Cube.dT (fun l => inner ℝ (x l) e))
        (Decay.mulP Finset.univ (mP R m) (Cube.dT y)) := by
    rw [qb_one_eq, form_mP]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
      Finset.sum_congr rfl fun d _ => ?_
    rw [real_inner_smul_right, inner_L0_one]; ring
  rw [h1, h2, dotP_mulP_comm R m hs (Cube.dT (fun l => inner ℝ (x l) e)) (Cube.dT y)]
  ring

end Blk
end Lat3
end UVLean
