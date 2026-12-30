/- Reply 22, job A1(2), part 5: `det DΨ = a³K²/2`. No `sorry`. -/
import LongTable.S10b4

open MeasureTheory

namespace UVLean
namespace Lat3
namespace LieSU2
open SU2k

local notation "ℍ" => Quaternion ℝ

theorem DPsi_re (w h : ℍ) : (DPsi w h).re = Cf (tq w) * h.re + w.re * (-(Kf (tq w)) / 4) *
    (2 * w.imI * h.imI + 2 * w.imJ * h.imJ + 2 * w.imK * h.imK) := by
  simp [DPsi, tD, imq]; ring

theorem DPsi_imI (w h : ℍ) : (DPsi w h).imI = Kf (tq w) * h.re * w.imI +
    w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) *
    (2 * w.imI * h.imI + 2 * w.imJ * h.imJ + 2 * w.imK * h.imK) * w.imI + w.re * Kf (tq w) * h.imI := by
  simp [DPsi, tD, imq]; ring

theorem DPsi_imJ (w h : ℍ) : (DPsi w h).imJ = Kf (tq w) * h.re * w.imJ +
    w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) *
    (2 * w.imI * h.imI + 2 * w.imJ * h.imJ + 2 * w.imK * h.imK) * w.imJ + w.re * Kf (tq w) * h.imJ := by
  simp [DPsi, tD, imq]; ring

theorem DPsi_imK (w h : ℍ) : (DPsi w h).imK = Kf (tq w) * h.re * w.imK +
    w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) *
    (2 * w.imI * h.imI + 2 * w.imJ * h.imJ + 2 * w.imK * h.imK) * w.imK + w.re * Kf (tq w) * h.imK := by
  simp [DPsi, tD, imq]; ring

open QuaternionAlgebra in
theorem basis_eq (j : Fin 4) (q : ℍ) (hq : ∀ i : Fin 4, ![q.re, q.imI, q.imJ, q.imK] i = if i = j then 1 else 0) :
    (basisOneIJK (-1 : ℝ) 0 (-1)) j = q := by
  have h := (basisOneIJK (-1 : ℝ) 0 (-1)).repr_self j
  apply (basisOneIJK (-1 : ℝ) 0 (-1)).repr.injective
  rw [h]
  ext i
  rw [coe_basisOneIJK_repr]
  simp only [Finsupp.single_apply]
  rw [hq i]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

open QuaternionAlgebra in
theorem basis_fun (j : Fin 4) : (basisOneIJK (-1 : ℝ) 0 (-1)) j =
    ⟨if j = 0 then 1 else 0, if j = 1 then 1 else 0, if j = 2 then 1 else 0, if j = 3 then 1 else 0⟩ := by
  apply basis_eq
  intro i
  fin_cases i <;> fin_cases j <;> simp

theorem det4 (a b c d C K Cp Kp : ℝ) :
    Matrix.det !![C, a * Cp * (2 * b), a * Cp * (2 * c), a * Cp * (2 * d);
         K * b, a * Kp * (2 * b) * b + a * K, a * Kp * (2 * c) * b, a * Kp * (2 * d) * b;
         K * c, a * Kp * (2 * b) * c, a * Kp * (2 * c) * c + a * K, a * Kp * (2 * d) * c;
         K * d, a * Kp * (2 * b) * d, a * Kp * (2 * c) * d, a * Kp * (2 * d) * d + a * K] =
      a ^ 3 * K ^ 2 * (C * (K + 2 * (b ^ 2 + c ^ 2 + d ^ 2) * Kp) - 2 * (b ^ 2 + c ^ 2 + d ^ 2) * Cp * K) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem det_DPsi (w : ℍ) (ht : 0 < tq w) : (DPsi w).det = w.re ^ 3 * Kf (tq w) ^ 2 / 2 := by
  have hb := LinearMap.det_toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
    (DPsi w : ℍ →ₗ[ℝ] ℍ)
  have hd : (DPsi w).det = LinearMap.det (DPsi w : ℍ →ₗ[ℝ] ℍ) := rfl
  rw [hd, ← hb]
  have M : LinearMap.toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
      (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)) (DPsi w : ℍ →ₗ[ℝ] ℍ) =
      !![Cf (tq w), w.re * (-(Kf (tq w)) / 4) * (2 * w.imI), w.re * (-(Kf (tq w)) / 4) * (2 * w.imJ), w.re * (-(Kf (tq w)) / 4) * (2 * w.imK);
         Kf (tq w) * w.imI, w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imI) * w.imI + w.re * Kf (tq w),
           w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imJ) * w.imI,
           w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imK) * w.imI;
         Kf (tq w) * w.imJ, w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imI) * w.imJ,
           w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imJ) * w.imJ + w.re * Kf (tq w),
           w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imK) * w.imJ;
         Kf (tq w) * w.imK, w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imI) * w.imK,
           w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imJ) * w.imK,
           w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imK) * w.imK + w.re * Kf (tq w)] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [basis_fun, QuaternionAlgebra.coe_basisOneIJK_repr, DPsi_re, DPsi_imI, DPsi_imJ, DPsi_imK] <;> ring
  rw [M]
  rw [show (!![Cf (tq w), w.re * (-(Kf (tq w)) / 4) * (2 * w.imI), w.re * (-(Kf (tq w)) / 4) * (2 * w.imJ), w.re * (-(Kf (tq w)) / 4) * (2 * w.imK);
         Kf (tq w) * w.imI, w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imI) * w.imI + w.re * Kf (tq w),
           w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imJ) * w.imI,
           w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imK) * w.imI;
         Kf (tq w) * w.imJ, w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imI) * w.imJ,
           w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imJ) * w.imJ + w.re * Kf (tq w),
           w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imK) * w.imJ;
         Kf (tq w) * w.imK, w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imI) * w.imK,
           w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imJ) * w.imK,
           w.re * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w)) * (2 * w.imK) * w.imK + w.re * Kf (tq w)] : Matrix (Fin 4) (Fin 4) ℝ) = _ from rfl]
  rw [det4]
  have hq : tq w = w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 := rfl
  rw [← hq]
  have h1 := Cf_Kf (tq w) ht
  have hne : tq w ≠ 0 := ht.ne'
  have key : Cf (tq w) * (Kf (tq w) + 2 * tq w * (Cf (tq w) / (4 * tq w) - Kf (tq w) / (2 * tq w))) -
      2 * tq w * (-(Kf (tq w)) / 4) * Kf (tq w) = 1 / 2 := by
    field_simp
    nlinarith [h1]
  rw [key]; ring

end LieSU2
end Lat3
end UVLean
