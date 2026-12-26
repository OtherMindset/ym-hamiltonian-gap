/- `lieSU2 : LieData S3`: `𝔤` = pure quaternions (an `ℝ³`), `Ad` = conjugation, `Log` and `expo`
   explicit. Normalisation as in the basis `-iσ_a/2`: coordinates `y` correspond to the quaternion
   `y/2`, so `Log g = 2 · (arccos(re g) / ‖im g‖) • im g` and `expo y = cos(‖y‖/2) + ½ sinc(‖y‖/2) y`,
   `ρ = 2`. -/
import LongTable.Lattice3
import LongTable.SU2Moments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LieSU2
open SU2k

/-- The Borel structure on `ℍ` (the only `MeasurableSpace` instance on `ℍ` in the library). -/
noncomputable instance msQ : MeasurableSpace (Quaternion ℝ) := borel _
instance bsQ : BorelSpace (Quaternion ℝ) := ⟨rfl⟩

/-- The pure quaternions. -/
def pureQ : Submodule ℝ (Quaternion ℝ) where
  carrier := {q | q.re = 0}
  add_mem' := fun {a b} ha hb => by simp_all
  zero_mem' := by simp
  smul_mem' := fun c x hx => by simp_all

abbrev P := ↥pureQ

theorem mem_pureQ {q : Quaternion ℝ} : q ∈ pureQ ↔ q.re = 0 := Iff.rfl

theorem norm_cj (g : S3) (q : Quaternion ℝ) : ‖cj g q‖ = ‖q‖ := by
  unfold cj
  rw [norm_mul, norm_mul, norm_star, S3.norm_val]; ring

theorem cj_mem (g : S3) (y : P) : cj g (y : Quaternion ℝ) ∈ pureQ := by
  rw [mem_pureQ, re_cj]; exact y.2

/-- `Ad g` on the pure quaternions. -/
noncomputable def adLin (g : S3) : P ≃ₗᵢ[ℝ] P where
  toFun y := ⟨cj g y, cj_mem g y⟩
  invFun y := ⟨cj g⁻¹ y, cj_mem g⁻¹ y⟩
  map_add' := fun a b => Subtype.ext (cj_add g a b)
  map_smul' := fun c a => Subtype.ext (cj_smul g c a)
  left_inv := fun y => Subtype.ext (cj_inv_cj g y)
  right_inv := fun y => Subtype.ext (cj_cj_inv g y)
  norm_map' := fun y => by
    show ‖cj g (y : Quaternion ℝ)‖ = ‖y‖
    rw [norm_cj]; rfl

theorem adLin_apply (g : S3) (y : P) : ((adLin g y : P) : Quaternion ℝ) = cj g y := rfl

noncomputable def adHom : S3 →* (P ≃ₗᵢ[ℝ] P) where
  toFun := adLin
  map_one' := by
    refine LinearIsometryEquiv.ext fun y => Subtype.ext ?_
    show cj 1 (y : Quaternion ℝ) = y; exact cj_one _
  map_mul' := fun g h => by
    refine LinearIsometryEquiv.ext fun y => Subtype.ext ?_
    show cj (g * h) (y : Quaternion ℝ) = cj g (cj h y); exact cj_mul g h _

/-! ### Logarithm -/

/-- `‖im q‖² = 1 - re²` for a unit quaternion. -/
theorem im_sq (g : S3) : ‖(S3.val g).im‖ ^ 2 = 1 - (S3.val g).re ^ 2 := by
  have h1 := Quaternion.normSq_eq_norm_mul_self (S3.val g).im
  rw [Quaternion.normSq_def'] at h1
  have h2 := normSq_val g
  have e0 : (S3.val g).im.re = 0 := by simp
  have e1 : (S3.val g).im.imI = (S3.val g).imI := by simp
  have e2 : (S3.val g).im.imJ = (S3.val g).imJ := by simp
  have e3 : (S3.val g).im.imK = (S3.val g).imK := by simp
  rw [e0, e1, e2, e3] at h1
  nlinarith

/-- `‖g - 1‖² = 2 - 2 re g`. -/
theorem dist_sq (g : S3) : ‖S3.val g - 1‖ ^ 2 = 2 - 2 * (S3.val g).re := by
  have h1 := Quaternion.normSq_eq_norm_mul_self (S3.val g - 1)
  rw [Quaternion.normSq_def'] at h1
  have h2 := normSq_val g
  have e0 : (S3.val g - 1).re = (S3.val g).re - 1 := by simp
  have e1 : (S3.val g - 1).imI = (S3.val g).imI := by simp
  have e2 : (S3.val g - 1).imJ = (S3.val g).imJ := by simp
  have e3 : (S3.val g - 1).imK = (S3.val g).imK := by simp
  rw [e0, e1, e2, e3] at h1
  nlinarith

/-- The quaternionic logarithm, scaled by `2` (coordinates in the basis `-iσ_a/2`). -/
noncomputable def logq (g : S3) : Quaternion ℝ :=
  (2 * (Real.arccos (S3.val g).re / ‖(S3.val g).im‖)) • (S3.val g).im

theorem logq_mem (g : S3) : logq g ∈ pureQ := by
  rw [mem_pureQ]; simp [logq]

theorem im_cj (h : S3) (v : Quaternion ℝ) : (cj h v).im = cj h v.im := by
  have e : v = (v.re : Quaternion ℝ) + v.im := (Quaternion.re_add_im v).symm
  have hc : ∀ r : ℝ, cj h (r : Quaternion ℝ) = r := by
    intro r
    unfold cj
    rw [← Quaternion.coe_commutes r, mul_assoc, mul_star_val, mul_one]
  conv_lhs => rw [e, cj_add, hc]
  have hr : (cj h v.im).re = 0 := by rw [re_cj]; simp
  have : (↑v.re + cj h v.im : Quaternion ℝ).im = (cj h v.im).im := by simp
  rw [this]
  ext <;> simp [hr]

theorem val_conj (h g : S3) : S3.val (h * g * h⁻¹) = cj h (S3.val g) := by
  unfold cj
  rw [val_mul, val_mul, val_inv]

theorem logq_conj (h g : S3) : logq (h * g * h⁻¹) = cj h (logq g) := by
  unfold logq
  rw [val_conj, re_cj, im_cj, norm_cj, cj_smul]

theorem logq_inv (g : S3) : logq g⁻¹ = - logq g := by
  unfold logq
  rw [val_inv]
  simp [Quaternion.im_star, norm_neg]

theorem logq_one : logq 1 = 0 := by
  unfold logq
  simp [val_one]

theorem re_pos_of_near {g : S3} (hg : ‖S3.val g - 1‖ < 1 / 4) : 31 / 32 < (S3.val g).re := by
  have h := dist_sq g
  nlinarith [norm_nonneg (S3.val g - 1)]

theorem norm_logq {g : S3} (hg : ‖S3.val g - 1‖ < 1 / 4) :
    ‖logq g‖ = 2 * Real.arccos (S3.val g).re := by
  have ha := re_pos_of_near hg
  by_cases hv : (S3.val g).im = 0
  · have : (S3.val g).re = 1 := by
      have := im_sq g
      rw [hv, norm_zero] at this
      nlinarith
    simp [logq, hv, this]
  · have hn : 0 < ‖(S3.val g).im‖ := norm_pos_iff.2 hv
    unfold logq
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
      have := Real.arccos_nonneg (S3.val g).re; positivity)]
    field_simp

theorem re_abs_le (g : S3) : |(S3.val g).re| ≤ 1 := by
  have := normSq_val g
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (S3.val g).imI, sq_nonneg (S3.val g).imJ,
    sq_nonneg (S3.val g).imK]

theorem dist_eq_sin {g : S3} (hg : ‖S3.val g - 1‖ < 1 / 4) :
    ‖S3.val g - 1‖ = 2 * Real.sin (‖logq g‖ / (2 * 2)) := by
  rw [norm_logq hg]
  have hab := abs_le.1 (re_abs_le g)
  set x := Real.arccos (S3.val g).re with hx
  have hx0 : 0 ≤ x := Real.arccos_nonneg _
  have hxπ : x ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos x = (S3.val g).re := Real.cos_arccos hab.1 hab.2
  have hs0 : 0 ≤ Real.sin (x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e : 2 * x / (2 * 2) = x / 2 := by ring
  rw [e]
  have h2 : Real.sin (x / 2) ^ 2 = 1 / 2 - (S3.val g).re / 2 := by
    have h4 := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, hcos] at h4
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  have h3 := dist_sq g
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [h3]; nlinarith

theorem logq_norm_le {g : S3} (hg : ‖S3.val g - 1‖ < 1 / 4) : ‖logq g‖ ≤ 2 * Real.pi := by
  rw [norm_logq hg]; linarith [Real.arccos_le_pi (S3.val g).re]

/-! ### Exponential -/

/-- `expq y = cos(‖y‖/2) + ½ sinc(‖y‖/2) y`. -/
noncomputable def expq (y : Quaternion ℝ) : Quaternion ℝ :=
  (Real.cos (‖y‖ / 2) : Quaternion ℝ) + ((1 / 2) * Real.sinc (‖y‖ / 2)) • y

theorem sinc_mul (r : ℝ) (hr : 0 ≤ r) : ((1 / 2) * Real.sinc (r / 2)) * r = Real.sin (r / 2) := by
  by_cases h : r = 0
  · simp [h]
  · have h2 : r / 2 ≠ 0 := by positivity
    simp only [Real.sinc, h2, ↓reduceIte]; field_simp

theorem norm_expq {y : Quaternion ℝ} (hy : y.re = 0) : ‖expq y‖ = 1 := by
  have hr := Quaternion.normSq_eq_norm_mul_self y
  rw [Quaternion.normSq_def', hy] at hr
  set k : ℝ := (1 / 2) * Real.sinc (‖y‖ / 2) with hk
  have hkr := sinc_mul ‖y‖ (norm_nonneg y)
  rw [← hk] at hkr
  have hq := Quaternion.normSq_eq_norm_mul_self (expq y)
  rw [Quaternion.normSq_def'] at hq
  have e0 : (expq y).re = Real.cos (‖y‖ / 2) := by simp [expq, hy]
  have e1 : (expq y).imI = k * y.imI := by simp [expq, hk]
  have e2 : (expq y).imJ = k * y.imJ := by simp [expq, hk]
  have e3 : (expq y).imK = k * y.imK := by simp [expq, hk]
  rw [e0, e1, e2, e3] at hq
  have hsum : y.imI ^ 2 + y.imJ ^ 2 + y.imK ^ 2 = ‖y‖ ^ 2 := by nlinarith
  have : ‖expq y‖ * ‖expq y‖ = 1 := by
    rw [← hq]
    have := Real.cos_sq_add_sin_sq (‖y‖ / 2)
    have e : (k * y.imI) ^ 2 + (k * y.imJ) ^ 2 + (k * y.imK) ^ 2 = Real.sin (‖y‖ / 2) ^ 2 := by
      calc (k * y.imI) ^ 2 + (k * y.imJ) ^ 2 + (k * y.imK) ^ 2
          = k ^ 2 * (y.imI ^ 2 + y.imJ ^ 2 + y.imK ^ 2) := by ring
        _ = (k * ‖y‖) ^ 2 := by rw [hsum]; ring
        _ = _ := by rw [hkr]
    linarith
  nlinarith [norm_nonneg (expq y)]

theorem cj_coe (h : S3) (r : ℝ) : cj h (r : Quaternion ℝ) = r := by
  unfold cj
  rw [← Quaternion.coe_commutes r, mul_assoc, mul_star_val, mul_one]

theorem expq_cj (h : S3) (y : Quaternion ℝ) : expq (cj h y) = cj h (expq y) := by
  unfold expq
  rw [norm_cj, cj_add, cj_coe, cj_smul]

theorem expq_zero : expq 0 = 1 := by simp [expq]

theorem expq_cont : Continuous expq := by
  unfold expq
  have h1 : Continuous (fun y : Quaternion ℝ => Real.cos (‖y‖ / 2)) := by fun_prop
  have h2 : Continuous (fun y : Quaternion ℝ => (1 / 2) * Real.sinc (‖y‖ / 2)) :=
    continuous_const.mul (Real.continuous_sinc.comp (by fun_prop))
  exact (Quaternion.continuous_coe.comp h1).add (h2.smul continuous_id)

/-- The unit quaternion as an element of `S3`. -/
def mkS3 (q : Quaternion ℝ) (h : ‖q‖ = 1) : S3 :=
  (⟨q, mem_sphere_zero_iff_norm.2 h⟩ : Metric.sphere (0 : Quaternion ℝ) 1)

theorem val_mkS3 (q : Quaternion ℝ) (h : ‖q‖ = 1) : S3.val (mkS3 q h) = q := rfl

/-- `expo : 𝔤 → S3`. -/
noncomputable def expoS (y : P) : S3 := mkS3 (expq y) (norm_expq y.2)

theorem expoS_cont : Continuous expoS := by
  have h : Continuous (fun y : P => (⟨expq y, mem_sphere_zero_iff_norm.2 (norm_expq y.2)⟩ :
      Metric.sphere (0 : Quaternion ℝ) 1)) :=
    Continuous.subtype_mk (expq_cont.comp continuous_subtype_val) _
  exact h

theorem expoS_zero : expoS 0 = 1 := by
  apply Subtype.ext
  show expq ((0 : P) : Quaternion ℝ) = 1
  exact expq_zero

theorem expoS_ad (h : S3) (y : P) : expoS (adLin h y) = h * expoS y * h⁻¹ := by
  apply Subtype.ext
  show expq (cj h (y : Quaternion ℝ)) = S3.val (h * expoS y * h⁻¹)
  rw [val_conj, expq_cj]
  rfl

theorem expoS_log {g : S3} (hg : ‖S3.val g - 1‖ < 1 / 4) :
    expoS ⟨logq g, logq_mem g⟩ = g := by
  apply Subtype.ext
  show expq (logq g) = S3.val g
  have ha := re_pos_of_near hg
  have hq := norm_logq hg
  set a := (S3.val g).re with ha_def
  set v := (S3.val g).im with hv_def
  set α := Real.arccos a with hα
  have hab := abs_le.1 (re_abs_le g)
  have hcos : Real.cos α = a := Real.cos_arccos hab.1 hab.2
  have hsq := im_sq g
  by_cases hv : v = 0
  · have h1 : a = 1 := by
      rw [← hv_def, hv, norm_zero] at hsq; nlinarith
    have hl : logq g = 0 := by simp [logq, ← hv_def, hv]
    rw [hl, expq_zero]
    have : S3.val g = ((S3.val g).re : Quaternion ℝ) + (S3.val g).im := (Quaternion.re_add_im _).symm
    rw [this, ← ha_def, ← hv_def, hv, h1]; simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hsin : Real.sin α = ‖v‖ := by
      rw [hα, Real.sin_arccos]
      have : 1 - a ^ 2 = ‖v‖ ^ 2 := by rw [hsq]
      rw [this, Real.sqrt_sq hn.le]
    have hsc : Real.sinc α * α = Real.sin α := by
      by_cases h0 : α = 0
      · simp [h0]
      · simp only [Real.sinc, h0, ↓reduceIte]; field_simp
    unfold expq
    rw [hq]
    have e : 2 * α / 2 = α := by ring
    rw [e]
    have hl : logq g = (2 * (α / ‖v‖)) • v := rfl
    rw [hl, smul_smul]
    have hc : (1 / 2 * Real.sinc α) * (2 * (α / ‖v‖)) = 1 := by
      have : (1 / 2 * Real.sinc α) * (2 * (α / ‖v‖)) = (Real.sinc α * α) / ‖v‖ := by ring
      rw [this, hsc, hsin, div_self hn.ne']
    rw [hc, one_smul, hcos]
    exact Quaternion.re_add_im _

theorem logq_meas : Measurable logq := by
  unfold logq
  have c1 : Continuous fun g : S3 => (S3.val g).re := Quaternion.continuous_re.comp S3.continuous_val
  have c2 : Continuous fun g : S3 => (S3.val g).im := Quaternion.continuous_im.comp S3.continuous_val
  exact (measurable_const.mul ((Real.continuous_arccos.comp c1).measurable.div
    c2.norm.measurable)).smul c2.measurable

end LieSU2

open LieSU2 SU2k in
/-- `SU(2)`. -/
noncomputable def lieSU2 : LieData S3 where
  𝔤 := P
  Ad := adHom
  dist1 g := ‖S3.val g - 1‖
  dist1_cont := (S3.continuous_val.sub continuous_const).norm
  dist1_nonneg := fun _ => norm_nonneg _
  dist1_one := by simp [val_one]
  dist1_conj := fun g h => by
    show ‖S3.val (h * g * h⁻¹) - 1‖ = ‖S3.val g - 1‖
    have : S3.val (h * g * h⁻¹) - 1 = cj h (S3.val g - 1) := by
      rw [val_conj]
      unfold cj
      rw [mul_sub, sub_mul, mul_one, mul_star_val]
    rw [this, norm_cj]
  dist1_inv := fun g => by
    show ‖S3.val g⁻¹ - 1‖ = ‖S3.val g - 1‖
    rw [val_inv, ← norm_star (S3.val g - 1), star_sub, star_one]
  Log g := ⟨logq g, logq_mem g⟩
  Log_meas := logq_meas.subtype_mk
  Log_one := Subtype.ext logq_one
  Log_conj := fun g h _ => Subtype.ext (logq_conj h g)
  Log_inv := fun g _ => Subtype.ext (logq_inv g)
  ρ := 2
  ρ_pos := two_pos
  norm_Log := fun g hg => dist_eq_sin hg
  Log_le := fun g hg => by
    show ‖logq g‖ ≤ 2 * Real.pi
    exact logq_norm_le hg
  expo := expoS
  expo_cont := expoS_cont
  expo_zero := expoS_zero
  expo_Log := fun g hg => expoS_log hg
  expo_Ad := fun h y => expoS_ad h y

end Lat3
end UVLean

#print axioms UVLean.Lat3.lieSU2
