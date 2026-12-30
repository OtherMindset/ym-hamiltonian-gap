/- Reply 26, job G3 (main). No `sorry`. -/
import LongTable.S11s3

open MeasureTheory Module Real

namespace UVLean
namespace Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem PD.nonneg {a : E → ℝ} (h : PD a) (x : E) : 0 ≤ a x := by
  obtain ⟨l, hl, hlow⟩ := h.low
  nlinarith [hlow x, sq_nonneg ‖x‖]

/-- **G3.** `(1−δ)a₁ ≤ a₂ ≤ (1−δ)⁻¹a₁` on a space of dimension `d` gives
`|E_{a₂}f − E_{a₁}f| ≤ 2dδ` for measurable `|f| ≤ 1`. -/
theorem G3 {a1 a2 : E → ℝ} (h1 : PD a1) (h2 : PD a2) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hle : ∀ x, (1 - δ) * a1 x ≤ a2 x) (hge : ∀ x, a2 x ≤ (1 - δ)⁻¹ * a1 x)
    {f : E → ℝ} (hf : Measurable f) (hfb : ∀ x, |f x| ≤ 1) :
    |Eav μ a2 f - Eav μ a1 f| ≤ 2 * (finrank ℝ E : ℝ) * δ := by
  have hd0 : 0 < 1 - δ := by linarith
  set d := finrank ℝ E with hd
  set a0 : E → ℝ := fun x => (1 - δ)⁻¹ * a1 x with ha0
  have h0 : PD a0 := h1.smul (inv_pos.2 hd0)
  set r : ℝ := (Real.sqrt (1 - δ)) ^ d with hr
  have hrpos : 0 < r := by positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (by linarith))
  have hrr : r * r = (1 - δ) ^ d := by
    rw [hr, ← mul_pow, Real.mul_self_sqrt hd0.le]
  have hZ0 : Zg μ a0 = r * Zg μ a1 := by
    have := Zg_smul μ h1 (s := (1 - δ)⁻¹) (inv_pos.2 hd0)
    rw [show a0 = fun x => (1 - δ)⁻¹ * a1 x from rfl, this, Real.sqrt_inv, inv_pow, inv_inv]
  have hZ1 := Zg_pos μ h1
  have hZ2 := Zg_pos μ h2
  have hZ2le : Zg μ a2 ≤ r⁻¹ * Zg μ a1 := by
    have := Zg_smul μ h1 (s := 1 - δ) hd0
    rw [← hr] at this
    rw [← this]
    unfold Zg
    refine integral_mono (gw_integrable μ h2) (gw_integrable μ (h1.smul hd0)) fun x => ?_
    simp only [gw]
    exact Real.exp_le_exp.2 (by nlinarith [hle x])
  have hgw0 : ∀ x, gw a0 x ≤ gw a1 x := fun x => by
    simp only [gw, ha0]
    refine Real.exp_le_exp.2 ?_
    have := h1.nonneg x
    have hi : 1 ≤ (1 - δ)⁻¹ := by rw [one_le_inv₀ hd0]; linarith
    nlinarith
  have hgw02 : ∀ x, gw a0 x ≤ gw a2 x := fun x => by
    simp only [gw, ha0]
    exact Real.exp_le_exp.2 (by nlinarith [hge x])
  obtain ⟨i0, m0⟩ := normalised μ h0
  obtain ⟨i1, m1⟩ := normalised μ h1
  obtain ⟨i2, m2⟩ := normalised μ h2
  have hθ : (1 - δ) ^ d ≤ 1 := pow_le_one₀ hd0.le (by linarith)
  have hθ0 : 0 ≤ (1 - δ) ^ d := by positivity
  have key := close_of_common μ (p0 := fun x => gw a0 x / Zg μ a0) (p1 := fun x => gw a2 x / Zg μ a2)
    (p2 := fun x => gw a1 x / Zg μ a1) (f := f) hθ i0 i2 i1 m0 m2 m1
    (fun x => div_nonneg (Real.exp_pos _).le (Zg_pos μ h0).le) hθ0 ?_ ?_ hf hfb
  · have hb : 1 - (1 - δ) ^ d ≤ d * δ := by
      have := one_add_mul_le_pow (a := -δ) (by linarith : (-2 : ℝ) ≤ -δ) d
      rw [← sub_eq_add_neg] at this
      linarith
    unfold Eav
    calc _ ≤ 2 * (1 - (1 - δ) ^ d) := key
      _ ≤ 2 * (d * δ) := by linarith
      _ = _ := by ring
  · intro x
    rw [← hrr, hZ0]
    have hg := hgw02 x
    have hgz : gw a0 x / Zg μ a0 * (r * r) = r * gw a0 x / Zg μ a1 / 1 := by
      rw [hZ0]; field_simp
    show r * r * (gw a0 x / (r * Zg μ a1)) ≤ gw a2 x / Zg μ a2
    have e1 : r * r * (gw a0 x / (r * Zg μ a1)) = r * gw a0 x / Zg μ a1 := by field_simp
    rw [e1, div_le_div_iff₀ hZ1 hZ2]
    have : Zg μ a2 * r ≤ Zg μ a1 := by
      have := mul_le_mul_of_nonneg_right hZ2le hrpos.le
      rwa [mul_assoc, mul_comm (Zg μ a1), ← mul_assoc, inv_mul_cancel₀ hrpos.ne', one_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left hg hrpos.le, Real.exp_pos (-((1 / 2) * a0 x)),
      mul_pos hZ1 hZ2, show 0 ≤ gw a0 x from (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_left this (show 0 ≤ gw a0 x from (Real.exp_pos _).le)]
  · intro x
    rw [← hrr, hZ0]
    show r * r * (gw a0 x / (r * Zg μ a1)) ≤ gw a1 x / Zg μ a1
    have e1 : r * r * (gw a0 x / (r * Zg μ a1)) = r * gw a0 x / Zg μ a1 := by field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hZ1.le
    nlinarith [hgw0 x, show 0 ≤ gw a0 x from (Real.exp_pos _).le]

end Gauss
end UVLean
