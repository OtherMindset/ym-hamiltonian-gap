/- Section 7, job D (part 7): Lemma 7.6, D1 (abstract covariant positivity).  No `sorry`. -/
import LongTable.S7d6

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cov

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem sq_nonneg' {n : Tor} [∀ i, NeZero (n i)] (ψ : Site n → Fin 3 → V) : 0 ≤ sq ψ :=
  Finset.sum_nonneg (fun z _ => Finset.sum_nonneg (fun I _ => by positivity))

/-- one cube: both bounds for the covariant form on `Q_x` -/
theorem per_x (n : Tor) [∀ i, NeZero (n i)] (κ : ℝ) (R W : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (hm : KernelOK κ R m) (hn : ∀ i, W + R + 1 ≤ n i) (T : Site n → ZP → V ≃ₗᵢ[ℝ] V)
    (hx : Site n → V ≃ₗᵢ[ℝ] V) (x : Site n)
    (hh : ∀ z d, d ∈ Bx R → inQ n W x z → inQ n W x (z + dsp n d) →
      ∀ v, ‖hx z (T z d ((hx (z + dsp n d)).symm v)) - v‖ ≤ (8 * κ ^ 2 * cR R)⁻¹ * ‖v‖)
    (ψ : Site n → Fin 3 → V) (hψ : ∀ z I, ¬ inQ n W x z → ψ z I = 0) :
    (κ⁻¹ - 1 / (8 * κ)) * sq ψ ≤ qT R m T ψ ∧ qT R m T ψ ≤ (κ + 1 / (8 * κ)) * sq ψ := by
  have hκ : 0 < κ := by linarith [hm.one_le]
  have hc := cR_pos R
  have hε : 0 ≤ (8 * κ ^ 2 * cR R)⁻¹ := by positivity
  have hcmp := cmp_flat n κ R W m hm T hx x _ hε hh ψ hψ
  have hflat := flat_bounds n κ R W m hm hn x (fun z I => hx z (ψ z I))
    (fun z I h => by simp [hψ z I h])
  have hsq : sq (fun z I => hx z (ψ z I)) = sq ψ := by
    unfold sq; simp [LinearIsometryEquiv.norm_map]
  rw [hsq] at hflat
  have hk : κ * (8 * κ ^ 2 * cR R)⁻¹ * cR R = 1 / (8 * κ) := by
    field_simp
  rw [hk] at hcmp
  have h0 := sq_nonneg' ψ
  rw [abs_le] at hcmp
  constructor <;> nlinarith [hcmp.1, hcmp.2, hflat.1, hflat.2]

theorem cov_pos (n : Tor) [∀ i, NeZero (n i)] (κ : ℝ) (R W : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (hm : KernelOK κ R m) (hW1 : 1 ≤ W) (hW : 24 * κ ^ 2 * R * cR R ≤ W)
    (hn : ∀ i, W + R + 1 ≤ n i) (T : Site n → ZP → V ≃ₗᵢ[ℝ] V)
    (h : Site n → Site n → V ≃ₗᵢ[ℝ] V)
    (hh : ∀ x z d, d ∈ Bx R → inQ n W x z → inQ n W x (z + dsp n d) →
      ∀ v, ‖h x z (T z d ((h x (z + dsp n d)).symm v)) - v‖ ≤ (8 * κ ^ 2 * cR R)⁻¹ * ‖v‖)
    (φ : Site n → Fin 3 → V) :
    3 / (4 * κ) * sq φ ≤ qT R m T φ ∧ qT R m T φ ≤ (κ + 1 / (4 * κ)) * sq φ := by
  classical
  have hκ : 0 < κ := by linarith [hm.one_le]
  have hc := cR_pos R
  have hn' : ∀ i, W ≤ n i := fun i => by have := hn i; omega
  have hWpos : (0 : ℝ) < (W : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ W := by exact_mod_cast hW1
    positivity
  have h0 := sq_nonneg' φ
  -- the sum over the cubes
  have hs := sum_sq_restr n W hn' φ
  have hq := sum_qT_restr n R W hn m T φ
  have hlo : (κ⁻¹ - 1 / (8 * κ)) * ((W : ℝ) ^ 3 * sq φ) ≤
      ∑ x : Site n, qT R m T (restr n W x φ) := by
    rw [← hs, Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => (per_x n κ R W m hm hn T (h x) x (hh x) (restr n W x φ)
      (fun z I hz => restr_zero n W x φ z I hz)).1)
  have hhi : ∑ x : Site n, qT R m T (restr n W x φ) ≤ (κ + 1 / (8 * κ)) * ((W : ℝ) ^ 3 * sq φ) := by
    rw [← hs, Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => (per_x n κ R W m hm hn T (h x) x (hh x) (restr n W x φ)
      (fun z I hz => restr_zero n W x φ z I hz)).2)
  -- the boundary term
  have hdiff : |(W : ℝ) ^ 3 * qT R m T φ - ∑ x : Site n, qT R m T (restr n W x φ)| ≤
      (W : ℝ) ^ 3 * sq φ / (8 * κ) := by
    have e : (W : ℝ) ^ 3 * qT R m T φ - ∑ x : Site n, qT R m T (restr n W x φ) =
        ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
          m I J d * inner ℝ (φ z I) (T z d (φ (z + dsp n d) J)) *
            ((W : ℝ) ^ 3 - (((Bw W).filter fun y => y + d ∈ Bw W).card : ℝ)) := by
      rw [hq]; unfold qT
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      ring
    rw [e]
    have hb : ∀ z I J, ∀ d ∈ Bx R,
        |m I J d * inner ℝ (φ z I) (T z d (φ (z + dsp n d) J)) *
          ((W : ℝ) ^ 3 - (((Bw W).filter fun y => y + d ∈ Bw W).card : ℝ))| ≤
        κ * (3 * R * (W : ℝ) ^ 2) * (|‖φ z I‖| * |‖φ (z + dsp n d) J‖|) := by
      intro z I J d hd
      have hN1 : (((Bw W).filter fun y => y + d ∈ Bw W).card : ℝ) ≤ (W : ℝ) ^ 3 := by
        have := Finset.card_filter_le (Bw W) (fun y => y + d ∈ Bw W)
        rw [card_Bw] at this
        exact_mod_cast this
      have hN2 : (W : ℝ) ^ 3 - (((Bw W).filter fun y => y + d ∈ Bw W).card : ℝ) ≤
          3 * R * (W : ℝ) ^ 2 := by
        have h1 := Finset.card_filter_add_card_filter_not (s := Bw W) (fun y => y + d ∈ Bw W)
        have h2 := card_bad W R d hd
        rw [card_Bw] at h1
        have h3 : (((Bw W).filter fun y => y + d ∈ Bw W).card : ℝ) +
            (((Bw W).filter fun y => ¬ (y + d ∈ Bw W)).card : ℝ) = (W : ℝ) ^ 3 := by
          exact_mod_cast h1
        linarith
      rw [abs_mul, abs_mul]
      have hG : |inner ℝ (φ z I) (T z d (φ (z + dsp n d) J))| ≤
          ‖φ z I‖ * ‖φ (z + dsp n d) J‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (W : ℝ) ^ 3 -
        (((Bw W).filter fun y => y + d ∈ Bw W).card : ℝ)),
        abs_of_nonneg (norm_nonneg (φ z I)), abs_of_nonneg (norm_nonneg (φ (z + dsp n d) J))]
      have hmk := abs_m_le hm I J d
      have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      calc |m I J d| * |inner ℝ (φ z I) (T z d (φ (z + dsp n d) J))| *
            ((W : ℝ) ^ 3 - (((Bw W).filter fun y => y + d ∈ Bw W).card : ℝ))
          ≤ κ * (‖φ z I‖ * ‖φ (z + dsp n d) J‖) * (3 * R * (W : ℝ) ^ 2) := by
            apply mul_le_mul _ hN2 (by linarith) (by positivity)
            exact mul_le_mul hmk hG (abs_nonneg _) (by linarith)
        _ = _ := by ring
    have h1 : |∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
          m I J d * inner ℝ (φ z I) (T z d (φ (z + dsp n d) J)) *
            ((W : ℝ) ^ 3 - (((Bw W).filter fun y => y + d ∈ Bw W).card : ℝ))| ≤
        ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
          κ * (3 * R * (W : ℝ) ^ 2) * (|‖φ z I‖| * |‖φ (z + dsp n d) J‖|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun z _ => ?_))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun I _ => ?_))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun J _ => ?_))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun d hd => ?_))
      exact hb z I J d hd
    refine h1.trans ?_
    have h3 := pair_sum_le n R (fun z I => ‖φ z I‖)
    have e2 : ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
          κ * (3 * R * (W : ℝ) ^ 2) * (|‖φ z I‖| * |‖φ (z + dsp n d) J‖|) =
        κ * (3 * R * (W : ℝ) ^ 2) * ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
          (|‖φ z I‖| * |‖φ (z + dsp n d) J‖|) := by
      simp only [Finset.mul_sum]
    rw [e2]
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have h4 : κ * (3 * R * (W : ℝ) ^ 2) * (∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
          (|‖φ z I‖| * |‖φ (z + dsp n d) J‖|)) ≤
        κ * (3 * R * (W : ℝ) ^ 2) * (cR R * sq φ) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    refine h4.trans ?_
    -- `κ·3R·W²·c ≤ W³/(8κ)`
    have hWr : (0 : ℝ) < W := by exact_mod_cast hW1
    have h5 : κ * (3 * R * (W : ℝ) ^ 2) * cR R ≤ (W : ℝ) ^ 3 / (8 * κ) := by
      rw [le_div_iff₀ (by positivity)]
      have : 24 * κ ^ 2 * R * cR R * (W : ℝ) ^ 2 ≤ (W : ℝ) * (W : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hW (by positivity)
      nlinarith [this]
    have : κ * (3 * R * (W : ℝ) ^ 2) * (cR R * sq φ) =
        (κ * (3 * R * (W : ℝ) ^ 2) * cR R) * sq φ := by ring
    rw [this]
    calc _ ≤ ((W : ℝ) ^ 3 / (8 * κ)) * sq φ := mul_le_mul_of_nonneg_right h5 h0
      _ = _ := by ring
  rw [abs_le] at hdiff
  have hk8 : (W : ℝ) ^ 3 * sq φ / (8 * κ) = 1 / (8 * κ) * ((W : ℝ) ^ 3 * sq φ) := by ring
  rw [hk8] at hdiff
  have hk : κ⁻¹ - 1 / (8 * κ) - 1 / (8 * κ) = 3 / (4 * κ) - 0 := by field_simp; ring
  have hk' : κ + 1 / (8 * κ) + 1 / (8 * κ) = κ + 1 / (4 * κ) := by field_simp; ring
  have hlo' : 3 / (4 * κ) * ((W : ℝ) ^ 3 * sq φ) ≤ (W : ℝ) ^ 3 * qT R m T φ := by
    have := hdiff.1
    have e : 3 / (4 * κ) * ((W : ℝ) ^ 3 * sq φ) =
        (κ⁻¹ - 1 / (8 * κ)) * ((W : ℝ) ^ 3 * sq φ) - 1 / (8 * κ) * ((W : ℝ) ^ 3 * sq φ) := by
      rw [← sub_mul, sub_sub, ← two_mul]; congr 1; field_simp; ring
    rw [e]; linarith
  have hhi' : (W : ℝ) ^ 3 * qT R m T φ ≤ (κ + 1 / (4 * κ)) * ((W : ℝ) ^ 3 * sq φ) := by
    have := hdiff.2
    have e : (κ + 1 / (4 * κ)) * ((W : ℝ) ^ 3 * sq φ) =
        (κ + 1 / (8 * κ)) * ((W : ℝ) ^ 3 * sq φ) + 1 / (8 * κ) * ((W : ℝ) ^ 3 * sq φ) := by
      rw [← add_mul]; congr 1; field_simp; ring
    rw [e]; linarith
  constructor
  · have : (W : ℝ) ^ 3 * (3 / (4 * κ) * sq φ) ≤ (W : ℝ) ^ 3 * qT R m T φ := by linarith
    exact le_of_mul_le_mul_left this hWpos
  · have : (W : ℝ) ^ 3 * qT R m T φ ≤ (W : ℝ) ^ 3 * ((κ + 1 / (4 * κ)) * sq φ) := by linarith
    exact le_of_mul_le_mul_left this hWpos

end Cov
end Lat3
end UVLean
