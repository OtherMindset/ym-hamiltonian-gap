/- Reply 18, Lemma 6.5a (algebra on a finite index set, no geometry).  No `sorry`. -/
import Mathlib

open Finset

namespace UVLean
namespace Decay

noncomputable section

variable {ι : Type*} [DecidableEq ι] (P : Finset ι)

def dotP (f g : ι → ℝ) : ℝ := ∑ u ∈ P, f u * g u
def mulP (m : ι → ι → ℝ) (f : ι → ℝ) : ι → ℝ := fun u => ∑ v ∈ P, m u v * f v
def nrmP (f : ι → ℝ) : ℝ := Real.sqrt (dotP P f f)

theorem dotP_self_nonneg (f : ι → ℝ) : 0 ≤ dotP P f f :=
  Finset.sum_nonneg (fun u _ => mul_self_nonneg _)

theorem nrmP_nonneg (f : ι → ℝ) : 0 ≤ nrmP P f := Real.sqrt_nonneg _

theorem nrmP_sq (f : ι → ℝ) : nrmP P f ^ 2 = dotP P f f := Real.sq_sqrt (dotP_self_nonneg P f)

theorem dotP_cs (f g : ι → ℝ) : |dotP P f g| ≤ nrmP P f * nrmP P g := by
  unfold dotP nrmP
  calc |∑ u ∈ P, f u * g u| ≤ ∑ u ∈ P, |f u * g u| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u ∈ P, |f u| * |g u| := by simp only [abs_mul]
    _ ≤ Real.sqrt (∑ u ∈ P, |f u| ^ 2) * Real.sqrt (∑ u ∈ P, |g u| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt P _ _
    _ = Real.sqrt (∑ u ∈ P, f u * f u) * Real.sqrt (∑ u ∈ P, g u * g u) := by
        simp only [pow_two, abs_mul_abs_self]

theorem dotP_add_left (f f' g : ι → ℝ) :
    dotP P (fun u => f u + f' u) g = dotP P f g + dotP P f' g := by
  unfold dotP; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun u _ => add_mul _ _ _)

theorem dotP_mulP (m : ι → ι → ℝ) (f g : ι → ℝ) :
    dotP P f (mulP P m g) = ∑ u ∈ P, ∑ v ∈ P, f u * m u v * g v := by
  unfold dotP mulP
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)

/-- Cauchy–Schwarz for the form `⟨a, m b⟩` of a symmetric `m` with `0 ≤ ⟨F, mF⟩ ≤ κ‖F‖²`. -/
theorem q_cs (m : ι → ι → ℝ) (κ : ℝ) (hκ : 0 ≤ κ) (hsym : ∀ u v, m u v = m v u)
    (hpsd : ∀ F, 0 ≤ dotP P F (mulP P m F)) (hup : ∀ F, dotP P F (mulP P m F) ≤ κ * dotP P F F)
    (a b : ι → ℝ) : |dotP P a (mulP P m b)| ≤ κ * nrmP P a * nrmP P b := by
  have hexp : ∀ t : ℝ, dotP P (fun u => a u + t * b u) (mulP P m (fun u => a u + t * b u)) =
      dotP P b (mulP P m b) * t * t + (2 * dotP P a (mulP P m b)) * t + dotP P a (mulP P m a) := by
    intro t
    have hsw : ∑ u ∈ P, ∑ v ∈ P, b u * m u v * a v = ∑ u ∈ P, ∑ v ∈ P, a u * m u v * b v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
      rw [hsym v u]; ring
    have h1 : ∀ u v, (a u + t * b u) * m u v * (a v + t * b v) =
        a u * m u v * a v + t * (a u * m u v * b v) + t * (b u * m u v * a v) + t ^ 2 * (b u * m u v * b v) := by
      intro u v; ring
    rw [dotP_mulP, dotP_mulP, dotP_mulP, dotP_mulP]
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsw]; ring
  have hdisc : discrim (dotP P b (mulP P m b)) (2 * dotP P a (mulP P m b)) (dotP P a (mulP P m a)) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have := hpsd (fun u => a u + t * b u)
    rw [hexp t] at this
    linarith
  unfold discrim at hdisc
  have h2 : (dotP P a (mulP P m b)) ^ 2 ≤ dotP P a (mulP P m a) * dotP P b (mulP P m b) := by nlinarith
  have h3 : dotP P a (mulP P m a) * dotP P b (mulP P m b) ≤ (κ * nrmP P a ^ 2) * (κ * nrmP P b ^ 2) := by
    rw [nrmP_sq, nrmP_sq]
    exact mul_le_mul (hup a) (hup b) (hpsd b) (le_trans (hpsd a) (hup a))
  have h4 : (dotP P a (mulP P m b)) ^ 2 ≤ (κ * nrmP P a * nrmP P b) ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq h4 (mul_nonneg (mul_nonneg hκ (nrmP_nonneg P a)) (nrmP_nonneg P b))

theorem amgm (x y l : ℝ) (hl : 0 < l) : x * y ≤ (l * x ^ 2 + y ^ 2 / l) / 2 := by
  have h1 : 0 ≤ (l * x - y) ^ 2 / l := by positivity
  have h2 : (l * x - y) ^ 2 / l = l * x ^ 2 - 2 * x * y + y ^ 2 / l := by field_simp; ring
  linarith

theorem dotP_eq_zero_of {f : ι → ℝ} (h : dotP P f f = 0) : ∀ u ∈ P, f u = 0 := by
  intro u hu
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => mul_self_nonneg (f u))).mp h u hu
  exact mul_self_eq_zero.mp this

theorem schur (M : ι → ι → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hrow : ∀ u ∈ P, ∑ v ∈ P, |M u v| ≤ ε) (hcol : ∀ v ∈ P, ∑ u ∈ P, |M u v| ≤ ε) (a b : ι → ℝ) :
    |dotP P a (mulP P M b)| ≤ ε * nrmP P a * nrmP P b := by
  have key : ∀ l : ℝ, 0 < l → |dotP P a (mulP P M b)| ≤ ε / 2 * (l * dotP P a a + dotP P b b / l) := by
    intro l hl
    rw [dotP_mulP]
    have h1 : ∑ u ∈ P, ∑ v ∈ P, |M u v| * (l * a u ^ 2 / 2) ≤ ε * (l / 2 * dotP P a a) := by
      calc ∑ u ∈ P, ∑ v ∈ P, |M u v| * (l * a u ^ 2 / 2)
          = ∑ u ∈ P, (∑ v ∈ P, |M u v|) * (l * a u ^ 2 / 2) := by
            refine Finset.sum_congr rfl (fun u _ => ?_); rw [Finset.sum_mul]
        _ ≤ ∑ u ∈ P, ε * (l * a u ^ 2 / 2) :=
            Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_right (hrow u hu) (by positivity))
        _ = ε * (l / 2 * dotP P a a) := by
            unfold dotP; rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun u _ => by ring)
    have h2 : ∑ u ∈ P, ∑ v ∈ P, |M u v| * (b v ^ 2 / (2 * l)) ≤ ε * (dotP P b b / (2 * l)) := by
      calc ∑ u ∈ P, ∑ v ∈ P, |M u v| * (b v ^ 2 / (2 * l))
          = ∑ v ∈ P, ∑ u ∈ P, |M u v| * (b v ^ 2 / (2 * l)) := Finset.sum_comm
        _ = ∑ v ∈ P, (∑ u ∈ P, |M u v|) * (b v ^ 2 / (2 * l)) := by
            refine Finset.sum_congr rfl (fun v _ => ?_); rw [Finset.sum_mul]
        _ ≤ ∑ v ∈ P, ε * (b v ^ 2 / (2 * l)) :=
            Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_right (hcol v hv) (by positivity))
        _ = ε * (dotP P b b / (2 * l)) := by
            unfold dotP; rw [Finset.sum_div, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun v _ => by ring)
    calc |∑ u ∈ P, ∑ v ∈ P, a u * M u v * b v|
        ≤ ∑ u ∈ P, |∑ v ∈ P, a u * M u v * b v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ P, ∑ v ∈ P, |a u * M u v * b v| :=
          Finset.sum_le_sum (fun u _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ u ∈ P, ∑ v ∈ P, (|M u v| * (l * a u ^ 2 / 2) + |M u v| * (b v ^ 2 / (2 * l))) := by
          refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
          have := amgm |a u| |b v| l hl
          rw [abs_mul, abs_mul]
          have h3 : |a u| ^ 2 = a u ^ 2 := sq_abs _
          have h4 : |b v| ^ 2 = b v ^ 2 := sq_abs _
          rw [h3, h4] at this
          have h5 : (l * a u ^ 2 + b v ^ 2 / l) / 2 = l * a u ^ 2 / 2 + b v ^ 2 / (2 * l) := by
            field_simp
          rw [h5] at this
          nlinarith [abs_nonneg (M u v), abs_nonneg (a u), abs_nonneg (b v)]
      _ = ∑ u ∈ P, ∑ v ∈ P, |M u v| * (l * a u ^ 2 / 2) + ∑ u ∈ P, ∑ v ∈ P, |M u v| * (b v ^ 2 / (2 * l)) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ ε * (l / 2 * dotP P a a) + ε * (dotP P b b / (2 * l)) := add_le_add h1 h2
      _ = ε / 2 * (l * dotP P a a + dotP P b b / l) := by field_simp
  by_cases hA : dotP P a a = 0
  · have ha := dotP_eq_zero_of P hA
    have : dotP P a (mulP P M b) = 0 := by
      unfold dotP; exact Finset.sum_eq_zero (fun u hu => by rw [ha u hu]; ring)
    rw [this]; simp only [abs_zero]
    exact mul_nonneg (mul_nonneg hε (nrmP_nonneg P a)) (nrmP_nonneg P b)
  by_cases hB : dotP P b b = 0
  · have hb := dotP_eq_zero_of P hB
    have : dotP P a (mulP P M b) = 0 := by
      unfold dotP mulP
      refine Finset.sum_eq_zero (fun u hu => ?_)
      rw [Finset.sum_eq_zero (fun v hv => by rw [hb v hv]; ring)]; ring
    rw [this]; simp only [abs_zero]
    exact mul_nonneg (mul_nonneg hε (nrmP_nonneg P a)) (nrmP_nonneg P b)
  have hApos : 0 < nrmP P a := Real.sqrt_pos.mpr (lt_of_le_of_ne (dotP_self_nonneg P a) (Ne.symm hA))
  have hBpos : 0 < nrmP P b := Real.sqrt_pos.mpr (lt_of_le_of_ne (dotP_self_nonneg P b) (Ne.symm hB))
  have := key (nrmP P b / nrmP P a) (div_pos hBpos hApos)
  rw [← nrmP_sq, ← nrmP_sq] at this
  have e : ε / 2 * (nrmP P b / nrmP P a * nrmP P a ^ 2 + nrmP P b ^ 2 / (nrmP P b / nrmP P a)) =
      ε * nrmP P a * nrmP P b := by
    field_simp; ring
  rw [e] at this
  exact this

theorem final_ineq (K ε x y z : ℝ) (hK : 1 ≤ K) (hε0 : 0 ≤ ε) (hKε : K * ε ≤ 1 / 4) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz0 : 0 ≤ z) (hz : 8 * K ^ 2 * z ≤ x)
    (h : x ^ 2 / K ≤ (K + ε) * (x + z) * y + K * z * x + ε * x ^ 2 + ε * z * x) : x ≤ 8 * K ^ 2 * y := by
  have hK0 : 0 < K := by linarith
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hz8 : z ≤ x / 8 := by nlinarith [mul_le_mul_of_nonneg_right hK2 hz0]
  have h1 : x ^ 2 ≤ K * ((K + ε) * (x + z) * y + K * z * x + ε * x ^ 2 + ε * z * x) := by
    have := mul_le_mul_of_nonneg_left h hK0.le
    calc x ^ 2 = K * (x ^ 2 / K) := by field_simp
      _ ≤ _ := this
  have e1 : K * ε * x ^ 2 ≤ x ^ 2 / 4 := by nlinarith [sq_nonneg x]
  have e2 : K ^ 2 * z * x ≤ x ^ 2 / 8 := by nlinarith
  have e3 : K * ε * z * x ≤ x ^ 2 / 32 := by
    have : K * ε * z ≤ (1 / 4) * z := by nlinarith
    nlinarith
  have e4 : K * (K + ε) * (x + z) * y ≤ (45 / 32) * K ^ 2 * x * y := by
    have a1 : K * (K + ε) ≤ 5 / 4 * K ^ 2 := by nlinarith
    have a2 : x + z ≤ 9 / 8 * x := by linarith
    have a3 : K * (K + ε) * (x + z) ≤ 5 / 4 * K ^ 2 * (9 / 8 * x) :=
      mul_le_mul a1 a2 (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right a3 hy]
  have h2 : 19 * x ^ 2 ≤ 45 * K ^ 2 * x * y := by nlinarith
  by_cases hx0 : x = 0
  · rw [hx0]; positivity
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have : 19 * x ≤ 45 * K ^ 2 * y := by nlinarith
    nlinarith [sq_nonneg K]

theorem dotP_add_right_mulP (m : ι → ι → ℝ) (f g g' : ι → ℝ) :
    dotP P f (mulP P m (fun u => g u + g' u)) = dotP P f (mulP P m g) + dotP P f (mulP P m g') := by
  unfold dotP mulP
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun v _ => by ring)

/-- the change of weight: `⟨w²F + r, mG⟩ = ⟨a + ρ, m (wG)⟩ + ⟨a + ρ, M (wG)⟩` -/
theorem weight_identity (m : ι → ι → ℝ) (w F G r : ι → ℝ) (hw : ∀ u ∈ P, 0 < w u) :
    dotP P (fun u => w u ^ 2 * F u + r u) (mulP P m G) =
      dotP P (fun u => w u * F u + r u / w u) (mulP P m (fun v => w v * G v)) +
      dotP P (fun u => w u * F u + r u / w u)
        (mulP P (fun u v => m u v * (w u / w v - 1)) (fun v => w v * G v)) := by
  unfold dotP
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have hu' := (hw u hu).ne'
  rw [← mul_add]
  have h1 : ∑ v ∈ P, m u v * (w v * G v) + ∑ v ∈ P, m u v * (w u / w v - 1) * (w v * G v) = w u * ∑ v ∈ P, m u v * G v := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have := (hw v hv).ne'
    field_simp; ring
  unfold mulP
  rw [h1]
  field_simp

theorem alg65 (m : ι → ι → ℝ) (κ ε : ℝ) (hκ : 1 ≤ κ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (4 * κ))
    (hsym : ∀ u v, m u v = m v u) (hlow : ∀ F, κ⁻¹ * dotP P F F ≤ dotP P F (mulP P m F))
    (hup : ∀ F, dotP P F (mulP P m F) ≤ κ * dotP P F F)
    (w : ι → ℝ) (hw : ∀ u ∈ P, 0 < w u)
    (hrow : ∀ u ∈ P, ∑ v ∈ P, |m u v * (w u / w v - 1)| ≤ ε)
    (hcol : ∀ v ∈ P, ∑ u ∈ P, |m u v * (w u / w v - 1)| ≤ ε)
    (F J r : ι → ℝ)
    (hE : dotP P (fun u => w u ^ 2 * F u + r u) (mulP P m F) = dotP P (fun u => w u ^ 2 * F u + r u) (mulP P m J))
    (hr : nrmP P (fun u => r u / w u) ≤ nrmP P (fun u => w u * F u) / (8 * κ ^ 2)) :
    nrmP P (fun u => w u * F u) ≤ 8 * κ ^ 2 * nrmP P (fun u => w u * J u) := by
  have hκ0 : 0 < κ := by linarith
  set a : ι → ℝ := fun u => w u * F u with ha
  set ρ : ι → ℝ := fun u => r u / w u with hρ
  set j : ι → ℝ := fun u => w u * J u with hj
  set M : ι → ι → ℝ := fun u v => m u v * (w u / w v - 1) with hM
  have hpsd : ∀ G, 0 ≤ dotP P G (mulP P m G) := fun G =>
    le_trans (mul_nonneg (inv_nonneg.mpr hκ0.le) (dotP_self_nonneg P G)) (hlow G)
  have hqcs := q_cs P m κ hκ0.le hsym hpsd hup
  have hsch := schur P M ε hε0 hrow hcol
  rw [weight_identity P m w F F r hw, weight_identity P m w F J r hw] at hE
  simp only [dotP_add_left] at hE
  -- abbreviations
  set x := nrmP P a with hx
  set y := nrmP P j with hy
  set z := nrmP P ρ with hz
  have hx0 := nrmP_nonneg P a
  have hy0 := nrmP_nonneg P j
  have hz0 := nrmP_nonneg P ρ
  have b1 : κ⁻¹ * x ^ 2 ≤ dotP P a (mulP P m a) := by rw [hx, nrmP_sq]; exact hlow a
  have b2 := abs_le.mp (hqcs ρ a)
  have b3 := abs_le.mp (hsch a a)
  have b4 := abs_le.mp (hsch ρ a)
  have b5 := abs_le.mp (hqcs a j)
  have b6 := abs_le.mp (hqcs ρ j)
  have b7 := abs_le.mp (hsch a j)
  have b8 := abs_le.mp (hsch ρ j)
  have hineq : x ^ 2 / κ ≤ (κ + ε) * (x + z) * y + κ * z * x + ε * x ^ 2 + ε * z * x := by
    have e : x ^ 2 / κ = κ⁻¹ * x ^ 2 := by field_simp
    rw [e]
    nlinarith [b1, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2]
  have hKε : κ * ε ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hε hκ0.le
    calc κ * ε ≤ κ * (1 / (4 * κ)) := this
      _ = 1 / 4 := by field_simp
  have hzx : 8 * κ ^ 2 * z ≤ x := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ 8 * κ ^ 2)
    calc 8 * κ ^ 2 * z ≤ 8 * κ ^ 2 * (x / (8 * κ ^ 2)) := this
      _ = x := by field_simp
  exact final_ineq κ ε x y z hκ hε0 hKε hx0 hy0 hz0 hzx hineq

end
end Decay
end UVLean
