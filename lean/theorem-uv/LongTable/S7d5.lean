/- Section 7, job D (part 5): covariant positivity (Lemma 7.6, D1).  No `sorry`. -/
import LongTable.S7d4

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cov

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- the covariant form `Σ m_IJ(d) ⟨φ(z,I), T(z,d) φ(z+d,J)⟩` -/
noncomputable def qT {n : Tor} [∀ i, NeZero (n i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (T : Site n → ZP → V ≃ₗᵢ[ℝ] V) (φ : Site n → Fin 3 → V) : ℝ :=
  ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
    m I J d * inner ℝ (φ z I) (T z d (φ (z + dsp n d) J))

open Classical in
/-- the restriction to the cube `Q_x` -/
noncomputable def restr (n : Tor) (W : ℕ) (x : Site n) (φ : Site n → Fin 3 → V) : Site n → Fin 3 → V :=
  fun z I => if inQ n W x z then φ z I else 0

theorem restr_zero (n : Tor) (W : ℕ) (x : Site n) (φ : Site n → Fin 3 → V) (z : Site n) (I : Fin 3)
    (h : ¬ inQ n W x z) : restr n W x φ z I = 0 := by
  classical
  simp [restr, h]

theorem restr_pos (n : Tor) (W : ℕ) (x : Site n) (φ : Site n → Fin 3 → V) (z : Site n) (I : Fin 3)
    (h : inQ n W x z) : restr n W x φ z I = φ z I := by
  classical
  simp [restr, h]

/-- termwise comparison -/
theorem term_cmp (n : Tor) [∀ i, NeZero (n i)] (R W : ℕ) (T : Site n → ZP → V ≃ₗᵢ[ℝ] V)
    (hx : Site n → V ≃ₗᵢ[ℝ] V) (x : Site n) (ε : ℝ)
    (hh : ∀ z d, d ∈ Bx R → inQ n W x z → inQ n W x (z + dsp n d) →
      ∀ v, ‖hx z (T z d ((hx (z + dsp n d)).symm v)) - v‖ ≤ ε * ‖v‖)
    (ψ : Site n → Fin 3 → V) (hψ : ∀ z I, ¬ inQ n W x z → ψ z I = 0)
    (z : Site n) (d : ZP) (hd : d ∈ Bx R) (I J : Fin 3) :
    |inner ℝ (ψ z I) (T z d (ψ (z + dsp n d) J)) -
        inner ℝ (hx z (ψ z I)) (hx (z + dsp n d) (ψ (z + dsp n d) J))| ≤
      ε * (‖ψ z I‖ * ‖ψ (z + dsp n d) J‖) := by
  by_cases hz : inQ n W x z
  · by_cases hzd : inQ n W x (z + dsp n d)
    · set a := ψ z I
      set b := ψ (z + dsp n d) J
      have h1 := hh z d hd hz hzd (hx (z + dsp n d) b)
      rw [LinearIsometryEquiv.symm_apply_apply] at h1
      have h2 : inner ℝ a (T z d b) = inner ℝ (hx z a) (hx z (T z d b)) :=
        ((hx z).inner_map_map a (T z d b)).symm
      have h3 : inner ℝ (hx z a) (hx z (T z d b)) - inner ℝ (hx z a) (hx (z + dsp n d) b) =
          inner ℝ (hx z a) (hx z (T z d b) - hx (z + dsp n d) b) := by rw [inner_sub_right]
      rw [h2, h3]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map] at *
      calc ‖a‖ * ‖hx z (T z d b) - hx (z + dsp n d) b‖ ≤ ‖a‖ * (ε * ‖b‖) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ε * (‖a‖ * ‖b‖) := by ring
    · have hb : ψ (z + dsp n d) J = 0 := hψ _ _ hzd
      simp [hb]
  · have ha : ψ z I = 0 := hψ _ _ hz
    simp [ha]

/-- comparison of the covariant form with the flat form in the frame `hx` -/
theorem cmp_flat (n : Tor) [∀ i, NeZero (n i)] (κ : ℝ) (R W : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (hm : KernelOK κ R m) (T : Site n → ZP → V ≃ₗᵢ[ℝ] V) (hx : Site n → V ≃ₗᵢ[ℝ] V)
    (x : Site n) (ε : ℝ) (hε : 0 ≤ ε)
    (hh : ∀ z d, d ∈ Bx R → inQ n W x z → inQ n W x (z + dsp n d) →
      ∀ v, ‖hx z (T z d ((hx (z + dsp n d)).symm v)) - v‖ ≤ ε * ‖v‖)
    (ψ : Site n → Fin 3 → V) (hψ : ∀ z I, ¬ inQ n W x z → ψ z I = 0) :
    |qT R m T ψ - qflat R m (fun z I => hx z (ψ z I))| ≤ κ * ε * cR R * sq ψ := by
  have hκ : 0 ≤ κ := by linarith [hm.one_le]
  have e : qT R m T ψ - qflat R m (fun z I => hx z (ψ z I)) =
      ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, m I J d *
        (inner ℝ (ψ z I) (T z d (ψ (z + dsp n d) J)) -
          inner ℝ (hx z (ψ z I)) (hx (z + dsp n d) (ψ (z + dsp n d) J))) := by
    unfold qT qflat
    simp only [← Finset.sum_sub_distrib, mul_sub]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ z I J, ∀ d ∈ Bx R, |m I J d * (inner ℝ (ψ z I) (T z d (ψ (z + dsp n d) J)) -
          inner ℝ (hx z (ψ z I)) (hx (z + dsp n d) (ψ (z + dsp n d) J)))| ≤
      κ * ε * (|‖ψ z I‖| * |‖ψ (z + dsp n d) J‖|) := by
    intro z I J d hd
    rw [abs_mul]
    have := term_cmp n R W T hx x ε hh ψ hψ z d hd I J
    have hm' := abs_m_le hm I J d
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    calc |m I J d| * |inner ℝ (ψ z I) (T z d (ψ (z + dsp n d) J)) -
          inner ℝ (hx z (ψ z I)) (hx (z + dsp n d) (ψ (z + dsp n d) J))|
        ≤ κ * (ε * (‖ψ z I‖ * ‖ψ (z + dsp n d) J‖)) :=
          mul_le_mul hm' this (abs_nonneg _) hκ
      _ = _ := by ring
  have h2 : ∑ z : Site n, |∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, m I J d *
        (inner ℝ (ψ z I) (T z d (ψ (z + dsp n d) J)) -
          inner ℝ (hx z (ψ z I)) (hx (z + dsp n d) (ψ (z + dsp n d) J)))| ≤
      ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
        κ * ε * (|‖ψ z I‖| * |‖ψ (z + dsp n d) J‖|) := by
    refine Finset.sum_le_sum (fun z _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum (fun I _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum (fun J _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum (fun d hd => hb z I J d hd)
  refine h2.trans ?_
  have h3 := pair_sum_le n R (fun z I => ‖ψ z I‖)
  have e2 : ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
        κ * ε * (|‖ψ z I‖| * |‖ψ (z + dsp n d) J‖|) =
      κ * ε * ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
        (|‖ψ z I‖| * |‖ψ (z + dsp n d) J‖|) := by
    simp only [Finset.mul_sum]
  rw [e2]
  have h4 : κ * ε * (∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
        (|‖ψ z I‖| * |‖ψ (z + dsp n d) J‖|)) ≤ κ * ε * (cR R * sq ψ) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hκ hε)
  have : κ * ε * (cR R * sq ψ) = κ * ε * cR R * sq ψ := by ring
  linarith

end Cov
end Lat3
end UVLean
