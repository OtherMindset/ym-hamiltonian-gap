/- Reply 24, job B1 step 1 (part 1): the scalar kernel `m_P` on plaquettes. No `sorry`. -/
import LongTable.S11g2
import LongTable.S7c11

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {n' : Tor} [∀ i, NeZero (n' i)]

/-- `m_P(u,v) = Σ_{d ∈ B_R, v.1 = u.1 + d} m_{u.2,v.2}(d)` -/
noncomputable def mP (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) :
    (Site n' × Fin 3) → (Site n' × Fin 3) → ℝ :=
  fun u v => ∑ d ∈ Bx R, if v.1 = u.1 + dsp n' d then m u.2 v.2 d else 0

theorem sum_mP (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (F : Site n' × Fin 3 → ℝ) (u : Site n' × Fin 3) :
    ∑ v, mP R m u v * F v = ∑ J : Fin 3, ∑ d ∈ Bx R, m u.2 J d * F (u.1 + dsp n' d, J) := by
  unfold mP
  simp_rw [Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (u.1 + dsp n' d) (fun z => m u.2 J d * F (z, J))]
  simp

theorem form_mP (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (F F' : Site n' × Fin 3 → ℝ) :
    Decay.dotP Finset.univ F (Decay.mulP Finset.univ (mP R m) F') =
      ∑ z : Site n', ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, m I J d * F (z, I) * F' (z + dsp n' d, J) := by
  unfold Decay.dotP Decay.mulP
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun I _ => ?_
  have := sum_mP R m F' (z, I)
  simp only at this ⊢
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring


theorem mem_Bx_neg (R : ℕ) (d : ZP) : -d ∈ Bx R ↔ d ∈ Bx R := by
  rw [mem_Bx, mem_Bx]
  constructor
  · intro h k; have := h k; simp only [Pi.neg_apply] at this; omega
  · intro h k; have := h k; simp only [Pi.neg_apply]; omega

theorem dsp_neg (d : ZP) : dsp n' (-d) = - dsp n' d := by
  funext i; simp [dsp]

theorem mP_symm (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (hs : ∀ I J d, m I J d = m J I (-d))
    (u v : Site n' × Fin 3) : mP R m u v = mP R m v u := by
  unfold mP
  refine Finset.sum_nbij' (fun d => -d) (fun d => -d) (fun d hd => (mem_Bx_neg R d).mpr hd)
    (fun d hd => (mem_Bx_neg R d).mpr hd) (fun d _ => neg_neg d) (fun d _ => neg_neg d) (fun d _ => ?_)
  rw [dsp_neg, hs u.2 v.2 d]
  have : (v.1 = u.1 + dsp n' d) ↔ (u.1 = v.1 + - dsp n' d) := by
    constructor <;> intro h <;> [rw [h]; rw [h]] <;> abel
  simp only [this]

theorem mP_range (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (hR : ∀ i, R ≤ n' i / 2) (u v : Site n' × Fin 3)
    (h : R < Cube.dst u.1 v.1) : mP R m u v = 0 := by
  unfold mP
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [if_neg]
  intro hv
  have hd' := (mem_Bx R d).mp hd
  have : Cube.dst u.1 v.1 ≤ R := by
    apply Cube.dst_le
    intro i
    rw [hv]
    have e : u.1 i - (u.1 + dsp n' d) i = ((-(d i) : ℤ) : ZMod (n' i)) := by
      simp [dsp]
    rw [e]
    have hb : (-(d i)).natAbs ≤ R := by have := hd' i; omega
    rw [Cube.cd_of_int (n' i) _ (hb.trans (hR i))]
    exact hb
  omega

end Blk
end Lat3
end UVLean
