/- Reply 22, job A1(2), part 3: the map `Ψ(w) = re(w)·expo(im w)` and its derivative. No `sorry`. -/
import LongTable.S10b2

open MeasureTheory

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

local notation "ℍ" => Quaternion ℝ

/-- `C(t) = cos(√t/2)` -/
noncomputable def Cf (t : ℝ) : ℝ := Real.cos (Real.sqrt t / 2)
/-- `K(t) = sin(√t/2)/√t` -/
noncomputable def Kf (t : ℝ) : ℝ := Real.sin (Real.sqrt t / 2) / Real.sqrt t

theorem hasDerivAt_Cf {t : ℝ} (ht : 0 < t) : HasDerivAt Cf (-(Kf t) / 4) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.sqrt t) (1 / (2 * Real.sqrt t)) t := by
    simpa using Real.hasDerivAt_sqrt ht.ne'
  have h2 : HasDerivAt Cf _ t := (h1.div_const 2).cos
  refine h2.congr_deriv ?_
  unfold Kf
  have : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  field_simp
  ring

theorem hasDerivAt_Kf {t : ℝ} (ht : 0 < t) :
    HasDerivAt Kf (Cf t / (4 * t) - Kf t / (2 * t)) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h1 : HasDerivAt (fun t : ℝ => Real.sqrt t) (1 / (2 * Real.sqrt t)) t := by
    simpa using Real.hasDerivAt_sqrt ht.ne'
  have h2 := (h1.div_const 2).sin
  have h3 : HasDerivAt Kf _ t := h2.div h1 hs.ne'
  refine h3.congr_deriv ?_
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  unfold Cf Kf
  set s := Real.sqrt t with hsd
  have ht' : t = s ^ 2 := hsq.symm
  rw [ht']
  field_simp
  ring

theorem Cf_Kf (t : ℝ) (ht : 0 < t) : Cf t ^ 2 + t * Kf t ^ 2 = 1 := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  unfold Cf Kf
  have := Real.cos_sq_add_sin_sq (Real.sqrt t / 2)
  have e : t * (Real.sin (Real.sqrt t / 2) / Real.sqrt t) ^ 2 = Real.sin (Real.sqrt t / 2) ^ 2 := by
    rw [div_pow, hsq]; field_simp
  rw [e]; exact this

end LieSU2
end Lat3
end UVLean
