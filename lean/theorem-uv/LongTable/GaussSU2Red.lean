/- `GaussSU2` reduced to a real-variable inequality about the odd theta sum.

`NIneq` is the claim `N_t(r) e^{r²/8t} ≤ 16 N_{4t}(r)`, `0 < t ≤ 1/4`, `0 < r < 2π`,
with `N_s(r) = Σ_{k∈ℤ} (r+4πk) e^{-(r+4πk)²/2s}`.  Everything else (Poisson/odd-kernel identity, the prefactor
`(8π/t)^{3/2}`, the endpoints `g = ±1`) is proved here. -/
import LongTable.SU2Pos
import LongTable.Gauss

open Real

namespace UVLean
namespace GaussSU2Red

/-- `N_s(r) = Σ_{k∈ℤ} (r+4πk) e^{-(r+4πk)²/(2s)}`. -/
noncomputable def Nsum (s r : ℝ) : ℝ := ∑' k : ℤ, (r + 4 * π * k) * Real.exp (-(r + 4 * π * k) ^ 2 / (2 * s))

/-- The real-variable inequality (NOT proved here). -/
def NIneq : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 / 4 → ∀ r : ℝ, 0 < r → r < 2 * π →
    Nsum t r * Real.exp (r ^ 2 / (8 * t)) ≤ 16 * Nsum (4 * t) r

/-- `N_s(r) = 4π · oddKernel`. -/
theorem Nsum_eq {s φ : ℝ} (hs : 0 < s) :
    Nsum s (2 * φ) = 4 * π * HurwitzZeta.oddKernel ((φ / (2 * π) : ℝ) : UnitAddCircle) (8 * π / s) := by
  have hX : 0 < 8 * π / s := by positivity
  have h := (HurwitzZeta.hasSum_int_oddKernel (φ / (2 * π)) hX).mul_left (4 * π)
  rw [← h.tsum_eq]
  unfold Nsum
  refine tsum_congr fun k => ?_
  have hpi := Real.pi_pos
  have e1 : 4 * π * (((k : ℝ) + φ / (2 * π)) * Real.exp (-π * ((k : ℝ) + φ / (2 * π)) ^ 2 * (8 * π / s))) =
      (2 * φ + 4 * π * k) * Real.exp (-π * ((k : ℝ) + φ / (2 * π)) ^ 2 * (8 * π / s)) := by
    field_simp
    ring
  rw [e1]
  congr 2
  field_simp
  ring

theorem Nsum_pos {s φ : ℝ} (hs : 0 < s) (hs4 : s ≤ π / 2) (hφ0 : 0 < φ) (hφ : φ < π) : 0 < Nsum s (2 * φ) := by
  have hpi := Real.pi_pos
  rw [Nsum_eq hs]
  have hX : 4 ≤ 8 * π / s := by rw [le_div_iff₀ hs]; nlinarith
  have := SU2k.oddKernel_pos (a := φ / (2 * π)) (X := 8 * π / s) (by positivity)
    (by rw [div_lt_iff₀ (by positivity)]; nlinarith) hX
  positivity

theorem rpow_three_half {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx (by norm_num)]; norm_num

/-- The Gauss bound at `g = gam φ`, `0 < φ < π`, from `NIneq`. -/
theorem gauss_interior (hN : NIneq) {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) {φ : ℝ} (hφ0 : 0 < φ) (hφ : φ < π) :
    SU2.p t (SU2k.gam φ) * Real.exp ((2 * φ) ^ 2 / (8 * t)) ≤ 128 * SU2.p (4 * t) (SU2k.gam φ) := by
  have hpi := Real.pi_pos
  have hg : (S3.val (SU2k.gam φ)).re = Real.cos φ := by rw [SU2k.val_gam, SU2k.gamq_re]
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφ
  have ht4' : 0 < 4 * t := by linarith
  have hp1 := SU2k.p_oddKernel ht hφ0 hφ _ hg
  have hp4 := SU2k.p_oddKernel ht4' hφ0 hφ _ hg
  rw [hp1, hp4]
  have h1 := Nsum_eq (φ := φ) ht
  have h4 := Nsum_eq (φ := φ) ht4'
  have hpos4 : 0 < Nsum (4 * t) (2 * φ) := Nsum_pos ht4' (by linarith [Real.pi_gt_three]) hφ0 hφ
  have hineq := hN t ht ht4 (2 * φ) (by linarith) (by linarith)
  -- express oddKernels through `Nsum`
  have o1 : HurwitzZeta.oddKernel ((φ / (2 * π) : ℝ) : UnitAddCircle) (8 * π / t) = Nsum t (2 * φ) / (4 * π) := by
    rw [h1]; field_simp
  have o4 : HurwitzZeta.oddKernel ((φ / (2 * π) : ℝ) : UnitAddCircle) (8 * π / (4 * t)) =
      Nsum (4 * t) (2 * φ) / (4 * π) := by
    rw [h4]; field_simp
  rw [o1, o4]
  set Y : ℝ := 8 * π / (4 * t) with hY
  have hY0 : 0 < Y := by positivity
  have hXY : 8 * π / t = 4 * Y := by rw [hY]; field_simp
  rw [hXY, rpow_three_half (by positivity), rpow_three_half hY0.le,
    Real.sqrt_mul (by norm_num) Y, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  have hexp : Real.exp (t / 8) ≤ Real.exp (4 * t / 8) := Real.exp_le_exp.2 (by linarith)
  have hYs : 0 < Y * Real.sqrt Y := by positivity
  have hK : 0 ≤ Real.exp (t / 8) * ((4 * Y * (2 * Real.sqrt Y)) / (2 * Real.sin φ)) / (4 * π) := by positivity
  calc _ = (Real.exp (t / 8) * ((4 * Y * (2 * Real.sqrt Y)) / (2 * Real.sin φ)) / (4 * π)) *
        (Nsum t (2 * φ) * Real.exp ((2 * φ) ^ 2 / (8 * t))) := by ring
    _ ≤ (Real.exp (t / 8) * ((4 * Y * (2 * Real.sqrt Y)) / (2 * Real.sin φ)) / (4 * π)) * (16 * Nsum (4 * t) (2 * φ)) :=
        mul_le_mul_of_nonneg_left hineq hK
    _ ≤ _ := by
      have hc : 0 ≤ (Y * Real.sqrt Y) / (2 * Real.sin φ) / (4 * π) * Nsum (4 * t) (2 * φ) := by positivity
      have e1 : (Real.exp (t / 8) * ((4 * Y * (2 * Real.sqrt Y)) / (2 * Real.sin φ)) / (4 * π)) *
          (16 * Nsum (4 * t) (2 * φ)) =
          (128 * Real.exp (t / 8)) * ((Y * Real.sqrt Y) / (2 * Real.sin φ) / (4 * π) * Nsum (4 * t) (2 * φ)) := by
        field_simp; ring
      have e2 : 128 * (Real.exp (4 * t / 8) * ((Y * (Real.sqrt Y)) / (2 * Real.sin φ)) *
          (Nsum (4 * t) (2 * φ) / (4 * π))) =
          (128 * Real.exp (4 * t / 8)) * ((Y * Real.sqrt Y) / (2 * Real.sin φ) / (4 * π) * Nsum (4 * t) (2 * φ)) := by
        field_simp
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith) hc

/-- **`GaussSU2` from `NIneq`** (`C = 128`). -/
theorem gaussSU2_of_NIneq (hN : NIneq) : Gauss.GaussSU2 := by
  refine ⟨128, fun t ht ht4 g => ?_⟩
  have hpi := Real.pi_pos
  have hb := abs_le.1 (SU2_re_bound g)
  set θ := Real.arccos (S3.val g).re with hθ
  have hcos : Real.cos θ = (S3.val g).re := Real.cos_arccos hb.1 hb.2
  have hmem : θ ∈ Set.Icc 0 π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have e1 : ∀ s, SU2.p s g = SU2.p s (SU2k.gam θ) := fun s =>
    SU2k.p_eq_of_re (by rw [SU2k.val_gam, SU2k.gamq_re, hcos])
  have hd : Gauss.dist2 g = 2 * θ := rfl
  rw [e1, e1, hd]
  have ht4' : 0 < 4 * t := by linarith
  have hcl : IsClosed {x : ℝ | SU2.p t (SU2k.gam x) * Real.exp ((2 * x) ^ 2 / (8 * t)) ≤
      128 * SU2.p (4 * t) (SU2k.gam x)} :=
    isClosed_le (((SU2k.cont_pt ht).comp SU2k.cont_gam).mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).pow 2 |>.div_const _)))
      (continuous_const.mul ((SU2k.cont_pt ht4').comp SU2k.cont_gam))
  have hsub : Set.Ioo 0 π ⊆ {x : ℝ | SU2.p t (SU2k.gam x) * Real.exp ((2 * x) ^ 2 / (8 * t)) ≤
      128 * SU2.p (4 * t) (SU2k.gam x)} := fun x hx => gauss_interior hN ht ht4 hx.1 hx.2
  have := closure_minimal hsub hcl
  rw [closure_Ioo Real.pi_pos.ne] at this
  exact this hmem

end GaussSU2Red
end UVLean
