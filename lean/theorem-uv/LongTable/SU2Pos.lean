/- Positivity of the SU(2) heat kernel via the odd theta kernel. -/
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import LongTable.KernelSU2
import LongTable.SU2Product
import LongTable.SU2Moments
import LongTable.ZGeneric

open Real Set

namespace UVLean
namespace SU2k

/-- Case `a ≥ 1/4` of the pairing: `f(w) < f(u)` for `1/4 ≤ u < w`, `1 ≤ u + w`. -/
theorem f_gt {c u w : ℝ} (hc : 4 * π ≤ c) (hu : 1 / 4 ≤ u) (huw : u < w) (_h1 : 1 ≤ u + w) :
    w * Real.exp (-c * w ^ 2) < u * Real.exp (-c * u ^ 2) := by
  have hu0 : 0 < u := by linarith
  have hc0 : 0 < c := by have := Real.pi_pos; linarith
  have he : Real.exp (-c * w ^ 2) = Real.exp (-c * u ^ 2) * Real.exp (-(c * (w ^ 2 - u ^ 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < Real.exp (-c * u ^ 2) := Real.exp_pos _
  have h2 : Real.exp (c * (w ^ 2 - u ^ 2)) > 1 + c * (w ^ 2 - u ^ 2) := by
    have hne : c * (w ^ 2 - u ^ 2) ≠ 0 := by
      have : 0 < w ^ 2 - u ^ 2 := by nlinarith
      positivity
    have := Real.add_one_lt_exp hne; linarith
  have h3 : w < u * Real.exp (c * (w ^ 2 - u ^ 2)) := by
    have hpi : 3 < π := by linarith [Real.pi_gt_three]
    have h4 : u * c * (u + w) ≥ 1 := by
      have : u * c ≥ 1 / 4 * (4 * π) := mul_le_mul hu hc (by positivity) hu0.le
      nlinarith
    calc w = u + (w - u) := by ring
      _ ≤ u + (w - u) * (u * c * (u + w)) := by nlinarith
      _ = u * (1 + c * (w ^ 2 - u ^ 2)) := by ring
      _ < u * Real.exp (c * (w ^ 2 - u ^ 2)) := mul_lt_mul_of_pos_left h2 hu0
  rw [he]
  have hex : Real.exp (-(c * (w ^ 2 - u ^ 2))) * Real.exp (c * (w ^ 2 - u ^ 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hepos : 0 < Real.exp (-(c * (w ^ 2 - u ^ 2))) := Real.exp_pos _
  have : w * Real.exp (-(c * (w ^ 2 - u ^ 2))) < u := by
    have := mul_lt_mul_of_pos_right h3 hepos
    calc w * Real.exp (-(c * (w ^ 2 - u ^ 2))) < u * Real.exp (c * (w ^ 2 - u ^ 2)) * Real.exp (-(c * (w ^ 2 - u ^ 2))) := this
      _ = u := by rw [mul_assoc, mul_comm (Real.exp _), hex, mul_one]
  calc w * (Real.exp (-c * u ^ 2) * Real.exp (-(c * (w ^ 2 - u ^ 2))))
      = Real.exp (-c * u ^ 2) * (w * Real.exp (-(c * (w ^ 2 - u ^ 2)))) := by ring
    _ < Real.exp (-c * u ^ 2) * u := mul_lt_mul_of_pos_left this hpos
    _ = _ := by ring

/-- The odd Gaussian term. -/
noncomputable def F (c y : ℝ) : ℝ := y * Real.exp (-c * y ^ 2)

theorem F_neg (c y : ℝ) : F c (-y) = - F c y := by
  unfold F; simp

theorem pos_big (c a : ℝ) (hc : 4 * π ≤ c) (ha1 : 1 / 4 ≤ a) (ha2 : a < 1 / 2)
    (hs : Summable (fun n : ℤ => F c ((n : ℝ) + a))) : 0 < ∑' n : ℤ, F c ((n : ℝ) + a) := by
  rw [← tsum_nat_add_neg_add_one hs]
  have hterm : ∀ n : ℕ, 0 < F c (((n : ℤ) : ℝ) + a) + F c (((-((n : ℤ) + 1) : ℤ) : ℝ) + a) := by
    intro n
    have h1 : (((-((n : ℤ) + 1) : ℤ) : ℝ) + a) = -((n : ℝ) + 1 - a) := by push_cast; ring
    rw [h1, F_neg]
    have := f_gt (c := c) (u := (n : ℝ) + a) (w := (n : ℝ) + 1 - a) hc
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) (by linarith)
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    simp only [F, Int.cast_natCast]
    simp only [F] at *
    linarith
  exact (hs.nat_add_neg_add_one).tsum_pos (fun n => (hterm n).le) 0 (hterm 0)

theorem exp_six : (400 : ℝ) ≤ Real.exp 6 := by
  have h := Real.exp_one_gt_d9
  have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h6]
  have : (2.7182818283 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) h.le 6
  have h2 : (400 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
  linarith

theorem big_exp {c : ℝ} (hc : 4 * π ≤ c) : 16 * c * Real.exp (-(c / 2)) ≤ 1 := by
  have hpi := Real.pi_gt_three
  have hx : 6 ≤ c / 2 := by linarith
  have h1 : Real.exp (c / 2) = Real.exp 6 * Real.exp (c / 2 - 6) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 1 + (c / 2 - 6) ≤ Real.exp (c / 2 - 6) := by linarith [Real.add_one_le_exp (c / 2 - 6)]
  have h3 : 400 * (1 + (c / 2 - 6)) ≤ Real.exp (c / 2) := by
    rw [h1]; exact mul_le_mul exp_six h2 (by linarith) (Real.exp_pos _).le
  have h4 : 16 * c ≤ Real.exp (c / 2) := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact h4

theorem sq_le_four_pow (m : ℕ) : (m + 1) ^ 2 ≤ 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have : ((k + 1 : ℕ) + 1) ^ 2 ≤ 4 * (k + 1) ^ 2 := by nlinarith [Nat.zero_le k, Nat.zero_le (k * k)]
    calc ((k + 1 : ℕ) + 1) ^ 2 ≤ 4 * (k + 1) ^ 2 := this
      _ ≤ 4 * 4 ^ k := by omega
      _ = 4 ^ (k + 1) := by ring

theorem eps_le {c : ℝ} (hc : 4 * π ≤ c) (m : ℕ) :
    4 * c * ((m : ℝ) + 1) ^ 2 * Real.exp (-c * ((m : ℝ) + 1) ^ 2 / 2) ≤ (1 / 4) * (1 / 2) ^ m := by
  have hpi := Real.pi_gt_three
  have hc6 : 12 ≤ c := by linarith
  have hb := big_exp hc
  have e1 : Real.exp (-c * ((m : ℝ) + 1) ^ 2 / 2) =
      Real.exp (-(c / 2)) * Real.exp (-(c / 2) * ((m : ℝ) * (m + 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(c / 2) * ((m : ℝ) * (m + 2))) ≤ (1 / 8) ^ m := by
    have hm : (2 * m : ℝ) ≤ (m : ℝ) * (m + 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have : -(c / 2) * ((m : ℝ) * (m + 2)) ≤ -12 * m := by
      have h0 : (0 : ℝ) ≤ (m : ℝ) * (m + 2) := by positivity
      nlinarith
    calc Real.exp (-(c / 2) * ((m : ℝ) * (m + 2))) ≤ Real.exp (-12 * m) := Real.exp_le_exp.2 this
      _ = (Real.exp (-12)) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 / 8) ^ m := by
        apply pow_le_pow_left₀ (Real.exp_pos _).le
        rw [Real.exp_neg]
        have : (8 : ℝ) ≤ Real.exp 12 := by
          have := Real.add_one_le_exp (12 : ℝ); linarith
        rw [one_div]; exact inv_anti₀ (by norm_num) this
  have hsq : ((m : ℝ) + 1) ^ 2 ≤ 4 ^ m := by exact_mod_cast sq_le_four_pow m
  have hpow : ((m : ℝ) + 1) ^ 2 * (1 / 8) ^ m ≤ (1 / 2) ^ m := by
    calc ((m : ℝ) + 1) ^ 2 * (1 / 8) ^ m ≤ 4 ^ m * (1 / 8) ^ m :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (1 / 2) ^ m := by rw [← mul_pow]; norm_num
  have hexp0 := Real.exp_pos (-(c / 2))
  rw [e1]
  calc 4 * c * ((m : ℝ) + 1) ^ 2 * (Real.exp (-(c / 2)) * Real.exp (-(c / 2) * ((m : ℝ) * (m + 2))))
      = (4 * c * Real.exp (-(c / 2))) * (((m : ℝ) + 1) ^ 2 * Real.exp (-(c / 2) * ((m : ℝ) * (m + 2)))) := by ring
    _ ≤ (1 / 4) * (((m : ℝ) + 1) ^ 2 * (1 / 8) ^ m) := by
        apply mul_le_mul (by linarith) _ (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_left e2 (by positivity)
    _ ≤ (1 / 4) * (1 / 2) ^ m := mul_le_mul_of_nonneg_left hpow (by norm_num)

theorem diff_le {c a n : ℝ} (hc : 0 < c) (ha0 : 0 < a) (ha : a ≤ 1 / 4) (hn : 1 ≤ n) :
    F c (n - a) - F c (n + a) ≤ F c a * (4 * c * n ^ 2 * Real.exp (-c * n ^ 2 / 2)) := by
  set y := 2 * c * n * a with hy
  have hy0 : 0 ≤ y := by positivity
  have hyle : y ≤ c * n ^ 2 / 2 := by
    have : a * n ≤ n ^ 2 / 4 := by nlinarith
    nlinarith
  have e1 : F c (n - a) = (n - a) * Real.exp (-c * (n ^ 2 + a ^ 2)) * Real.exp y := by
    unfold F; rw [mul_assoc, ← Real.exp_add]; congr 2; rw [hy]; ring
  have e2 : F c (n + a) = (n + a) * Real.exp (-c * (n ^ 2 + a ^ 2)) * Real.exp (-y) := by
    unfold F; rw [mul_assoc, ← Real.exp_add]; congr 2; rw [hy]; ring
  have hE := Real.exp_pos (-c * (n ^ 2 + a ^ 2))
  have h3 : Real.exp y - Real.exp (-y) ≤ 2 * y * Real.exp y := by
    have : 1 - 2 * y ≤ Real.exp (-(2 * y)) := by linarith [Real.add_one_le_exp (-(2 * y))]
    have h5 : Real.exp (-y) = Real.exp y * Real.exp (-(2 * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h5]
    nlinarith [Real.exp_pos y]
  have h4 : F c (n - a) - F c (n + a) ≤ n * Real.exp (-c * (n ^ 2 + a ^ 2)) * (Real.exp y - Real.exp (-y)) := by
    rw [e1, e2]
    have : 0 ≤ a * Real.exp (-c * (n ^ 2 + a ^ 2)) * (Real.exp y + Real.exp (-y)) := by positivity
    nlinarith
  have h5 : n * Real.exp (-c * (n ^ 2 + a ^ 2)) * (Real.exp y - Real.exp (-y)) ≤
      n * Real.exp (-c * (n ^ 2 + a ^ 2)) * (2 * y * Real.exp y) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h6 : Real.exp (-c * (n ^ 2 + a ^ 2)) * Real.exp y =
      Real.exp (-c * a ^ 2) * Real.exp (-c * n ^ 2 + y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h7 : Real.exp (-c * n ^ 2 + y) ≤ Real.exp (-c * n ^ 2 / 2) :=
    Real.exp_le_exp.2 (by linarith)
  have h8 : n * Real.exp (-c * (n ^ 2 + a ^ 2)) * (2 * y * Real.exp y) =
      (4 * c * n ^ 2 * a) * (Real.exp (-c * a ^ 2) * Real.exp (-c * n ^ 2 + y)) := by
    rw [hy, show n * Real.exp (-c * (n ^ 2 + a ^ 2)) * (2 * (2 * c * n * a) * Real.exp (2 * c * n * a))
        = (4 * c * n ^ 2 * a) * (Real.exp (-c * (n ^ 2 + a ^ 2)) * Real.exp (2 * c * n * a)) by ring, ← hy, h6]
  have h9 : (4 * c * n ^ 2 * a) * (Real.exp (-c * a ^ 2) * Real.exp (-c * n ^ 2 + y)) ≤
      F c a * (4 * c * n ^ 2 * Real.exp (-c * n ^ 2 / 2)) := by
    unfold F
    have hb : 0 ≤ 4 * c * n ^ 2 * a * Real.exp (-c * a ^ 2) := by positivity
    calc (4 * c * n ^ 2 * a) * (Real.exp (-c * a ^ 2) * Real.exp (-c * n ^ 2 + y))
        = (4 * c * n ^ 2 * a * Real.exp (-c * a ^ 2)) * Real.exp (-c * n ^ 2 + y) := by ring
      _ ≤ (4 * c * n ^ 2 * a * Real.exp (-c * a ^ 2)) * Real.exp (-c * n ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h7 hb
      _ = _ := by ring
  linarith

theorem pos_small (c a : ℝ) (hc : 4 * π ≤ c) (ha0 : 0 < a) (ha : a ≤ 1 / 4)
    (hs : Summable (fun n : ℤ => F c ((n : ℝ) + a))) : 0 < ∑' n : ℤ, F c ((n : ℝ) + a) := by
  have hpi := Real.pi_gt_three
  have hc0 : 0 < c := by linarith
  have hsA : Summable (fun n : ℕ => F c (((n : ℤ) : ℝ) + a)) :=
    hs.comp_injective Nat.cast_injective
  have hsB : Summable (fun n : ℕ => F c (((-((n : ℤ) + 1) : ℤ) : ℝ) + a)) :=
    hs.comp_injective (fun x y h => by simpa using h)
  have hS : ∑' n : ℤ, F c ((n : ℝ) + a)
      = ∑' n : ℕ, (F c (((n : ℤ) : ℝ) + a) + F c (((-((n : ℤ) + 1) : ℤ) : ℝ) + a)) :=
    (tsum_nat_add_neg_add_one hs).symm
  rw [hS, hsA.tsum_add hsB, hsA.tsum_eq_zero_add]
  have hF0 : 0 < F c a := by unfold F; positivity
  -- the shifted terms
  have hsA1 : Summable (fun m : ℕ => F c (((m + 1 : ℕ) : ℝ) + a)) := (summable_nat_add_iff 1).2 hsA
  have hlow : ∀ m : ℕ, -(F c a * ((1 / 4) * (1 / 2) ^ m)) ≤
      F c (((m + 1 : ℕ) : ℝ) + a) + F c (((-((m : ℤ) + 1) : ℤ) : ℝ) + a) := by
    intro m
    have h1 : (((-((m : ℤ) + 1) : ℤ) : ℝ) + a) = -((m : ℝ) + 1 - a) := by push_cast; ring
    have h2 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [h1, F_neg, h2]
    have hd := diff_le (c := c) (a := a) (n := (m : ℝ) + 1) hc0 ha0 ha (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have he := eps_le hc m
    have : F c a * (4 * c * ((m : ℝ) + 1) ^ 2 * Real.exp (-c * ((m : ℝ) + 1) ^ 2 / 2)) ≤
        F c a * ((1 / 4) * (1 / 2) ^ m) := mul_le_mul_of_nonneg_left he hF0.le
    linarith
  have hgeo : Summable (fun m : ℕ => F c a * ((1 / 4) * (1 / 2 : ℝ) ^ m)) :=
    (summable_geometric_two.mul_left (1 / 4)).mul_left _ |>.congr (fun m => by ring)
  have hsum_geo : ∑' m : ℕ, F c a * ((1 / 4) * (1 / 2 : ℝ) ^ m) = F c a / 2 := by
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_two]; ring
  have hsT : Summable (fun m : ℕ => F c (((m + 1 : ℕ) : ℝ) + a) + F c (((-((m : ℤ) + 1) : ℤ) : ℝ) + a)) :=
    hsA1.add hsB
  have hle : ∑' m : ℕ, (-(F c a * ((1 / 4) * (1 / 2 : ℝ) ^ m))) ≤
      ∑' m : ℕ, (F c (((m + 1 : ℕ) : ℝ) + a) + F c (((-((m : ℤ) + 1) : ℤ) : ℝ) + a)) :=
    hgeo.neg.tsum_le_tsum hlow hsT
  rw [tsum_neg, hsum_geo] at hle
  rw [hsA1.tsum_add hsB] at hle
  simp only [Nat.cast_zero, Int.cast_zero, zero_add, Int.cast_natCast] at hle ⊢
  linarith

theorem oddKernel_pos {a X : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2) (hX : 4 ≤ X) :
    0 < HurwitzZeta.oddKernel (a : UnitAddCircle) X := by
  have hX0 : 0 < X := by linarith
  have hs := HurwitzZeta.hasSum_int_oddKernel a hX0
  have e : (fun n : ℤ => ((n : ℝ) + a) * Real.exp (-π * ((n : ℝ) + a) ^ 2 * X)) =
      fun n : ℤ => F (π * X) ((n : ℝ) + a) := by
    funext n; unfold F; congr 2; ring
  rw [e] at hs
  have hc : 4 * π ≤ π * X := by nlinarith [Real.pi_pos]
  rw [← hs.tsum_eq]
  rcases le_total a (1 / 4) with h | h
  · exact pos_small _ _ hc ha0 h hs.summable
  · exact pos_big _ _ hc h ha hs.summable

/-- Step 1: the SU(2) heat kernel for small times in terms of the odd theta kernel. -/
theorem p_oddKernel {t φ : ℝ} (ht : 0 < t) (hφ0 : 0 < φ) (hφ : φ < π) (g : S3)
    (hg : (S3.val g).re = Real.cos φ) :
    SU2.p t g = Real.exp (t / 8) * ((8 * π / t) ^ (3 / 2 : ℝ) / (2 * Real.sin φ)) *
      HurwitzZeta.oddKernel ((φ / (2 * π) : ℝ) : UnitAddCircle) (8 * π / t) := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφ
  set X := 8 * π / t with hXdef
  have hX0 : 0 < X := by positivity
  have hfe := HurwitzZeta.oddKernel_functional_equation ((φ / (2 * π) : ℝ) : UnitAddCircle) X
  set a := φ / (2 * π) with ha
  have ht' : 0 < 1 / X := by positivity
  have hS := (HurwitzZeta.hasSum_nat_sinKernel a ht')
  have hS1 := (hasSum_nat_add_iff' 1).2 hS
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul,
    Real.sin_zero, sub_zero] at hS1
  have hX3 : (X ^ (3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hX0 _).ne'
  have hodd : HurwitzZeta.sinKernel (a : UnitAddCircle) (1 / X) =
      X ^ (3 / 2 : ℝ) * HurwitzZeta.oddKernel (a : UnitAddCircle) X := by
    rw [hfe]; field_simp
  have hterm : ∀ n : ℕ, acoef t n * chi n g =
      (Real.exp (t / 8) / (2 * Real.sin φ)) *
        (2 * ((n + 1 : ℕ) : ℝ) * Real.sin (2 * π * a * ((n + 1 : ℕ) : ℝ)) *
          Real.exp (-π * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / X))) := by
    intro n
    have hch : chi n g = Real.sin (((n : ℝ) + 1) * φ) / Real.sin φ := by
      unfold chi; rw [hg]
      have := Un_cos n φ
      field_simp; linarith
    have h2 : 2 * π * a = φ := by rw [ha]; field_simp
    have h3 : π * (1 / X) = t / 8 := by rw [hXdef]; field_simp
    rw [hch, h2]
    unfold acoef
    push_cast
    have h4 : Real.exp (-π * ((n : ℝ) + 1) ^ 2 * (1 / X)) = Real.exp (-(t / 8) * ((n : ℝ) + 1) ^ 2) := by
      congr 1; rw [← h3]; ring
    rw [h4]
    have h5 : Real.exp (-t * (((n : ℝ) + 1) ^ 2 - 1) / 8) =
        Real.exp (t / 8) * Real.exp (-(t / 8) * ((n : ℝ) + 1) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h5]; field_simp
  rw [SU2_p_eq]
  rw [tsum_congr hterm, ((hS1.mul_left (Real.exp (t / 8) / (2 * Real.sin φ)))).tsum_eq, hodd]
  field_simp

/-- Step 1 positivity: small times, away from `±1`. -/
theorem pos_away {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2 * π) (g : S3) (hg : |(S3.val g).re| < 1) :
    0 < SU2.p t g := by
  have hpi := Real.pi_pos
  have h1 := abs_lt.1 hg
  set φ := Real.arccos (S3.val g).re with hφ
  have hcos : Real.cos φ = (S3.val g).re := Real.cos_arccos h1.1.le h1.2.le
  have hφ0 : 0 < φ := Real.arccos_pos.2 h1.2
  have hφπ : φ < π := Real.arccos_lt_pi.2 h1.1
  rw [p_oddKernel ht hφ0 hφπ g hcos.symm]
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hX : 4 ≤ 8 * π / t := by
    rw [le_div_iff₀ ht]; nlinarith
  have hodd := oddKernel_pos (a := φ / (2 * π)) (X := 8 * π / t) (by positivity)
    (by rw [div_lt_iff₀ (by positivity)]; nlinarith) hX
  have hX0 : 0 < 8 * π / t := by positivity
  have := Real.rpow_pos_of_pos hX0 (3 / 2 : ℝ)
  positivity

/-- A path in `S3` through `cos θ + sin θ i`. -/
noncomputable def gamq (θ : ℝ) : Quaternion ℝ := (Real.cos θ : Quaternion ℝ) + Real.sin θ • qi

theorem gamq_re (θ : ℝ) : (gamq θ).re = Real.cos θ := by simp [gamq, qi]

theorem cont_gamq : Continuous gamq := by
  unfold gamq
  exact (Quaternion.continuous_coe.comp Real.continuous_cos).add
    (Real.continuous_sin.smul continuous_const)

noncomputable def gam (θ : ℝ) : S3 :=
  ⟨gamq θ, by
    rw [mem_sphere_zero_iff_norm]
    apply norm_eq_one_of
    simp [gamq, qi]⟩

theorem cont_gam : Continuous gam := by
  unfold gam
  exact Continuous.subtype_mk cont_gamq _

theorem val_gam (θ : ℝ) : S3.val (gam θ) = gamq θ := rfl

theorem p_eq_of_re {t : ℝ} {g h : S3} (e : (S3.val g).re = (S3.val h).re) : SU2.p t g = SU2.p t h := by
  rw [SU2_p_eq, SU2_p_eq]
  refine tsum_congr fun n => ?_
  unfold chi; rw [e]

/-- Nonnegativity everywhere for small times (closure argument along the path `gam`). -/
theorem nonneg_small {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2 * π) (g : S3) : 0 ≤ SU2.p t g := by
  have hb := abs_le.1 (SU2_re_bound g)
  set θ := Real.arccos (S3.val g).re with hθ
  have hcos : Real.cos θ = (S3.val g).re := Real.cos_arccos hb.1 hb.2
  have hmem : θ ∈ Set.Icc 0 π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have e : SU2.p t g = SU2.p t (gam θ) := p_eq_of_re (by rw [val_gam, gamq_re, hcos])
  rw [e]
  have hcl : IsClosed {x : ℝ | 0 ≤ SU2.p t (gam x)} :=
    isClosed_le continuous_const ((cont_pt ht).comp cont_gam)
  have hsub : Set.Ioo 0 π ⊆ {x : ℝ | 0 ≤ SU2.p t (gam x)} := by
    intro x hx
    refine (pos_away ht ht2 (gam x) ?_).le
    rw [val_gam, gamq_re, abs_lt]
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hx.2.le hx.1
    have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi hx.1.le (le_refl π) hx.2
    rw [Real.cos_zero] at h1
    rw [Real.cos_pi] at h2
    exact ⟨h2, h1⟩
  have := closure_minimal hsub hcl
  rw [closure_Ioo Real.pi_pos.ne] at this
  exact this hmem

theorem cont_conv (t : ℝ) (ht : 0 < t) (g : S3) :
    Continuous (fun h : S3 => SU2.p t h * SU2.p t (h⁻¹ * g)) :=
  (cont_pt ht).mul ((cont_pt ht).comp (continuous_inv.mul continuous_const))

theorem int_pos {t : ℝ} (ht : 0 < t) (g : S3) (hnn : ∀ h, 0 ≤ SU2.p t h * SU2.p t (h⁻¹ * g))
    (h0 : S3) (hne : SU2.p t h0 * SU2.p t (h0⁻¹ * g) ≠ 0) :
    0 < SU2.p (t + t) g := by
  rw [← semigroup ht ht g]
  exact (cont_conv t ht g).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) hnn hne

theorem double_pos {t : ℝ} (ht : 0 < t) (h : ∀ g, 0 < SU2.p t g) (g : S3) : 0 < SU2.p (t + t) g :=
  int_pos ht g (fun x => (mul_pos (h x) (h _)).le) 1 (mul_pos (h _) (h _)).ne'

theorem pos_le_two_pi {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2 * π) (g : S3) : 0 < SU2.p t g := by
  by_cases hg : |(S3.val g).re| < 1
  · exact pos_away ht ht2 g hg
  · have hs : 0 < t / 2 := by positivity
    have hs2 : t / 2 ≤ 2 * π := by linarith [Real.pi_pos]
    have hq := normSq_val g
    have hb := abs_le.1 (SU2_re_bound g)
    have hre2 : (S3.val g).re ^ 2 = 1 := by
      have : |(S3.val g).re| = 1 := le_antisymm (SU2_re_bound g) (not_lt.1 hg)
      have := sq_abs (S3.val g).re
      nlinarith
    have hI := sq_nonneg (S3.val g).imI
    have hJ2 := sq_nonneg (S3.val g).imJ
    have hK := sq_nonneg (S3.val g).imK
    have hJ : (S3.val g).imJ = 0 := by
      have : (S3.val g).imJ ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have vsj : S3.val sj = qj := rfl
    have hre0 : (S3.val sj).re = 0 := by rw [vsj]; simp [qj]
    have hre1 : (S3.val (sj⁻¹ * g)).re = 0 := by
      rw [val_mul, val_inv]
      rw [vsj]; simp [qj, hJ]
    have e1 : 0 < SU2.p (t / 2) sj := pos_away hs hs2 sj (by rw [hre0]; simp)
    have e2 : 0 < SU2.p (t / 2) (sj⁻¹ * g) := pos_away hs hs2 _ (by rw [hre1]; simp)
    have := int_pos hs g (fun x => mul_nonneg (nonneg_small hs hs2 x) (nonneg_small hs hs2 _))
      sj (mul_pos e1 e2).ne'
    rwa [add_halves] at this

theorem pos_all : ∀ t : ℝ, 0 < t → ∀ g : S3, 0 < SU2.p t g := by
  have key : ∀ k : ℕ, ∀ t : ℝ, 0 < t → t ≤ 2 * π * 2 ^ k → ∀ g : S3, 0 < SU2.p t g := by
    intro k
    induction k with
    | zero => intro t ht h g; exact pos_le_two_pi ht (by simpa using h) g
    | succ k ih =>
      intro t ht h g
      have hs : 0 < t / 2 := by positivity
      have hs2 : t / 2 ≤ 2 * π * 2 ^ k := by rw [pow_succ] at h; linarith
      have := double_pos hs (ih (t / 2) hs hs2) g
      rwa [add_halves] at this
  intro t ht g
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t / (2 * π)) (by norm_num : (1 : ℝ) < 2)
  refine key k t ht ?_ g
  have h2 : 0 < 2 * π := by positivity
  have := (div_le_iff₀ h2).1 hk.le
  linarith

theorem kernelFacts_SU2 : KernelFacts SU2 := kernelFacts_SU2_of_pos pos_all

end SU2k

/-- SU(2): with positivity proved, the kernel facts hold outright. -/
theorem TheoremUV_SU2'' (hH : PartH' (Zfun SU2)) : TheoremUV (Zfun SU2) :=
  TheoremUV_SU2' SU2k.kernelFacts_SU2 hH

end UVLean

#print axioms UVLean.SU2k.oddKernel_pos
#print axioms UVLean.SU2k.p_oddKernel
#print axioms UVLean.SU2k.pos_all
#print axioms UVLean.SU2k.kernelFacts_SU2
#print axioms UVLean.TheoremUV_SU2''
