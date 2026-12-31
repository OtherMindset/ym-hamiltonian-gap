/- Job Eb4, part b: the shift.  `x_i = U exp(s_i θ + w_i)`, `x_i⁻¹ x_{i+1} = exp(ξ_i / S)`. -/
import LongTable.Eb4a
import LongTable.Eb3c
import LongTable.Eb2a

open Finset UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3
open scoped RealInnerProductSpace

namespace UVLean.Eb
set_option linter.unusedSectionVars false

variable {a b : ℕ} [NeZero a] [NeZero b]

section shift
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

/-- what is used about the group in 4b: inverse and size of `expo`, and the estimate 3c -/
structure Chart (C : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  expo_neg : ∀ y, Lg.expo (-y) = (Lg.expo y)⁻¹
  dist_mul : ∀ g h, Lg.dist1 (g * h) ≤ Lg.dist1 g + Lg.dist1 h
  dist_expo : ∀ y, Lg.dist1 (Lg.expo y) ≤ ‖y‖
  est : ∀ z ζ z' ζ' : Lg.𝔤, ‖z‖ ≤ 1 / 100 → ‖ζ‖ ≤ 1 / 100 → ‖z'‖ ≤ 1 / 100 → ‖ζ'‖ ≤ 1 / 100 →
    ‖Eg Lg z ζ‖ ≤ C * ‖z‖ * ‖ζ‖ ∧
    ‖Eg Lg z ζ - Eg Lg z' ζ'‖
      ≤ C * (‖ζ‖ + ‖ζ'‖) * ‖z - z'‖ + C * (‖z‖ + ‖z'‖) * ‖ζ - ζ'‖

/-- `θ_e = Log(U_e⁻¹ U′_e)` -/
noncomputable def thU (U U' : LinkS a b → G) : EE a b Lg.𝔤 :=
  WithLp.toLp 2 fun l => Lg.Log ((U l)⁻¹ * U' l)

/-- `F_p = Log hol_p(U)` -/
noncomputable def FU (U : LinkS a b → G) : FF a b Lg.𝔤 :=
  WithLp.toLp 2 fun p => Lg.Log (holS U p)

variable (U : LinkS a b → G) (S n : ℕ) (κ : ℝ) (θ : EE a b Lg.𝔤) (f : FF a b Lg.𝔤)

/-- `s_i θ + w_i` -/
noncomputable def zF (i : ℕ) : EE a b Lg.𝔤 := ((i : ℝ) / S) • θ + wU Lg U S n κ θ f i

/-- `x_i = U exp(s_i θ + w_i)` -/
noncomputable def xF (i : ℕ) : LinkS a b → G := fun l => U l * Lg.expo (zF Lg U S n κ θ f i l)

/-- `ξ_i = S · Log(x_i⁻¹ x_{i+1})` -/
noncomputable def xiF (i : ℕ) (l : LinkS a b) : Lg.𝔤 :=
  (S : ℝ) • Lg.Log ((xF Lg U S n κ θ f i l)⁻¹ * xF Lg U S n κ θ f (i + 1) l)

/-- `z_{i+1} − z_i` -/
noncomputable def zetaF (i : ℕ) (l : LinkS a b) : Lg.𝔤 :=
  zF Lg U S n κ θ f (i + 1) l - zF Lg U S n κ θ f i l

theorem zF_ends (hS : 0 < S) : zF Lg U S n κ θ f 0 = 0 ∧ zF Lg U S n κ θ f S = θ := by
  have h := wG_ends (curlU Lg U) S n κ θ f
  have hSr : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  unfold zF wU
  rw [h.1, h.2]
  simp [div_self hSr]

theorem xF_zero (hS : 0 < S) (l : LinkS a b) : xF Lg U S n κ θ f 0 l = U l := by
  unfold xF
  rw [(zF_ends Lg U S n κ θ f hS).1]
  simp [Lg.expo_zero]

/-- `x_S = U′` -/
theorem xF_last (hS : 0 < S) (U' : LinkS a b → G) (l : LinkS a b)
    (h : Lg.dist1 ((U l)⁻¹ * U' l) < 1 / 4) :
    xF Lg U S n κ (thU Lg U U') f S l = U' l := by
  unfold xF
  rw [(zF_ends Lg U S n κ _ f hS).2]
  show U l * Lg.expo (Lg.Log ((U l)⁻¹ * U' l)) = U' l
  rw [Lg.expo_Log _ h, mul_inv_cancel_left]

variable {C : ℝ} (hC : Chart Lg C)
include hC

theorem step_eq (i : ℕ) (l : LinkS a b) :
    (xF Lg U S n κ θ f i l)⁻¹ * xF Lg U S n κ θ f (i + 1) l
      = Lg.expo (-(zF Lg U S n κ θ f i l))
        * Lg.expo (zF Lg U S n κ θ f i l + zetaF Lg U S n κ θ f i l) := by
  unfold xF zetaF
  rw [add_sub_cancel, hC.expo_neg, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- `ξ_i = S(ζ_i + 𝖤(z_i, ζ_i))`, exactly -/
theorem xi_eq (i : ℕ) (l : LinkS a b) :
    xiF Lg U S n κ θ f i l = (S : ℝ) • (zetaF Lg U S n κ θ f i l
      + Eg Lg (zF Lg U S n κ θ f i l) (zetaF Lg U S n κ θ f i l)) := by
  unfold xiF Eg
  rw [step_eq Lg U S n κ θ f hC]
  congr 1
  abel

section bounds
variable {e : LinkS a b} {m : ℕ} {M : ℝ} (hS : 0 < S) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16)
  (hM : 0 ≤ M) (hM1 : M ≤ 1 / 300) (hsm : Small Lg θ f e (m + 1) M)
include hS hκ0 hκ1 hM hsm

omit hC hM1 in
theorem z_le (i : ℕ) (hi : i ≤ S) : ‖zF Lg U S (m + 1) κ θ f i e‖ ≤ (5 / 4) * M := by
  have h0 : e ∈ Ball e 0 := by simp [Ball]
  have hθ := (hsm e (ball_mono e (Nat.zero_le _) h0)).1
  have hw := w_sup Lg U S κ θ f hS hκ0 hκ1 hM hsm (m + 1) 0 (by omega) e h0 i hi
  have s1 : ((i : ℝ) / S) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi) (Nat.cast_nonneg _)
  have s2 : ‖((i : ℝ) / S) • θ e‖ ≤ M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * ‖θ e‖ := mul_le_mul_of_nonneg_right s1 (norm_nonneg _)
      _ ≤ M := by rw [one_mul]; exact hθ
  have : κ * M ≤ 1 / 16 * M := mul_le_mul_of_nonneg_right hκ1 hM
  show ‖((i : ℝ) / S) • θ e + wU Lg U S (m + 1) κ θ f i e‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  linarith

omit hC hsm hM hκ0 hκ1 in
/-- `Sζ_i = θ + w′_i` -/
theorem S_zeta (i : ℕ) (l : LinkS a b) :
    (S : ℝ) • zetaF Lg U S (m + 1) κ θ f i l
      = θ l + (S : ℝ) • (wU Lg U S (m + 1) κ θ f (i + 1) l - wU Lg U S (m + 1) κ θ f i l) := by
  have hSr : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  show (S : ℝ) • ((((i + 1 : ℕ) : ℝ) / S) • θ l + wU Lg U S (m + 1) κ θ f (i + 1) l
    - (((i : ℝ) / S) • θ l + wU Lg U S (m + 1) κ θ f i l)) = _
  have e1 : ((i + 1 : ℕ) : ℝ) / S = (i : ℝ) / S + 1 / S := by push_cast; ring
  rw [e1, add_smul]
  have e2 : ((i : ℝ) / S) • θ l + (1 / (S : ℝ)) • θ l + wU Lg U S (m + 1) κ θ f (i + 1) l
      - (((i : ℝ) / S) • θ l + wU Lg U S (m + 1) κ θ f i l)
      = (1 / (S : ℝ)) • θ l
        + (wU Lg U S (m + 1) κ θ f (i + 1) l - wU Lg U S (m + 1) κ θ f i l) := by abel
  rw [e2, smul_add, smul_smul, mul_one_div, div_self hSr, one_smul]

omit hC hM1 in
theorem S_zeta_le (i : ℕ) (hi : i + 1 ≤ S) :
    ‖(S : ℝ) • zetaF Lg U S (m + 1) κ θ f i e‖ ≤ (5 / 2) * M := by
  have h0 : e ∈ Ball e 0 := by simp [Ball]
  have hθ := (hsm e (ball_mono e (Nat.zero_le _) h0)).1
  rw [S_zeta Lg U S κ θ f hS]
  have h := w_one Lg U S κ θ f hS hκ0 hκ1 hM hsm m le_rfl i hi
  have : κ * M ≤ 1 / 16 * M := mul_le_mul_of_nonneg_right hκ1 hM
  refine (norm_add_le _ _).trans ?_
  linarith

omit hC hM1 in
theorem zeta_le (i : ℕ) (hi : i + 1 ≤ S) :
    ‖zetaF Lg U S (m + 1) κ θ f i e‖ ≤ (5 / 2) * M / S := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have h := S_zeta_le Lg U S κ θ f hS hκ0 hκ1 hM hsm i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hSr] at h
  rw [le_div_iff₀ hSr]; linarith

include hM1

omit hC in
theorem small_z (i : ℕ) (hi : i + 1 ≤ S) :
    ‖zF Lg U S (m + 1) κ θ f i e‖ ≤ 1 / 100 ∧ ‖zetaF Lg U S (m + 1) κ θ f i e‖ ≤ 1 / 100 := by
  have h1 := z_le Lg U S κ θ f hS hκ0 hκ1 hM hsm i (by omega)
  have h2 := zeta_le Lg U S κ θ f hS hκ0 hκ1 hM hsm i hi
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have h3 : (5 / 2) * M / S ≤ (5 / 2) * M := div_le_self (by positivity) hS1
  exact ⟨by linarith, by linarith⟩

/-- the link variables of consecutive steps are close: `expo(ξ_i/S) = x_i⁻¹ x_{i+1}` -/
theorem expo_xi (i : ℕ) (hi : i + 1 ≤ S) :
    Lg.expo ((1 / (S : ℝ)) • xiF Lg U S (m + 1) κ θ f i e)
      = (xF Lg U S (m + 1) κ θ f i e)⁻¹ * xF Lg U S (m + 1) κ θ f (i + 1) e := by
  have hSr : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hs := small_z Lg U S κ θ f hS hκ0 hκ1 hM hM1 hsm i hi
  unfold xiF
  rw [smul_smul, one_div, inv_mul_cancel₀ hSr, one_smul, Lg.expo_Log]
  rw [step_eq Lg U S (m + 1) κ θ f hC]
  refine lt_of_le_of_lt (hC.dist_mul _ _) ?_
  have d1 := hC.dist_expo (-(zF Lg U S (m + 1) κ θ f i e))
  have d2 := hC.dist_expo (zF Lg U S (m + 1) κ θ f i e + zetaF Lg U S (m + 1) κ θ f i e)
  rw [norm_neg] at d1
  have := norm_add_le (zF Lg U S (m + 1) κ θ f i e) (zetaF Lg U S (m + 1) κ θ f i e)
  linarith [hs.1, hs.2]

/-- **4b, first bound:** `|ξ_i − θ − w′_i| ≤ 4C M²` -/
theorem shift_one (i : ℕ) (hi : i + 1 ≤ S) :
    ‖xiF Lg U S (m + 1) κ θ f i e - θ e
        - (S : ℝ) • (wU Lg U S (m + 1) κ θ f (i + 1) e - wU Lg U S (m + 1) κ θ f i e)‖
      ≤ 4 * C * M ^ 2 := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hs := small_z Lg U S κ θ f hS hκ0 hκ1 hM hM1 hsm i hi
  have e1 : xiF Lg U S (m + 1) κ θ f i e - θ e
        - (S : ℝ) • (wU Lg U S (m + 1) κ θ f (i + 1) e - wU Lg U S (m + 1) κ θ f i e)
      = (S : ℝ) • Eg Lg (zF Lg U S (m + 1) κ θ f i e) (zetaF Lg U S (m + 1) κ θ f i e) := by
    rw [sub_sub, ← S_zeta Lg U S κ θ f hS, xi_eq Lg U S (m + 1) κ θ f hC, smul_add,
      add_sub_cancel_left]
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hSr]
  have h := (hC.est _ _ 0 0 hs.1 hs.2 (by simp) (by simp)).1
  have z := z_le Lg U S κ θ f hS hκ0 hκ1 hM hsm i (by omega)
  have zz := S_zeta_le Lg U S κ θ f hS hκ0 hκ1 hM hsm i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hSr] at zz
  have C0 := hC.C_nonneg
  calc (S : ℝ) * ‖Eg Lg (zF Lg U S (m + 1) κ θ f i e) (zetaF Lg U S (m + 1) κ θ f i e)‖
      ≤ S * (C * ‖zF Lg U S (m + 1) κ θ f i e‖ * ‖zetaF Lg U S (m + 1) κ θ f i e‖) :=
        mul_le_mul_of_nonneg_left h hSr.le
    _ = C * ‖zF Lg U S (m + 1) κ θ f i e‖ * (S * ‖zetaF Lg U S (m + 1) κ θ f i e‖) := by ring
    _ ≤ C * ((5 / 4) * M) * ((5 / 2) * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left z C0) zz (by positivity) (by positivity)
    _ ≤ 4 * C * M ^ 2 := by nlinarith [mul_nonneg C0 (sq_nonneg M)]

/-- **4b, second bound:** `|ξ_i − ξ_{i−1} − w″_i/S| ≤ 17 C M²/S` -/
theorem shift_two (i : ℕ) (hi : 1 ≤ i) (hi' : i + 1 ≤ S) :
    ‖xiF Lg U S (m + 1) κ θ f i e - xiF Lg U S (m + 1) κ θ f (i - 1) e
        - (1 / (S : ℝ)) • (((S : ℝ) ^ 2) • (wU Lg U S (m + 1) κ θ f (i + 1) e
          - (2 : ℝ) • wU Lg U S (m + 1) κ θ f i e + wU Lg U S (m + 1) κ θ f (i - 1) e))‖
      ≤ 17 * C * M ^ 2 / S := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set W := fun j => wU Lg U S (m + 1) κ θ f j e with hW
  set Z := fun j => zF Lg U S (m + 1) κ θ f j e with hZ
  set z := fun j => zetaF Lg U S (m + 1) κ θ f j e with hz
  have Sz : ∀ j, (S : ℝ) • z j = θ e + (S : ℝ) • (W (j + 1) - W j) :=
    fun j => S_zeta Lg U S κ θ f hS j e
  have dz : (S : ℝ) ^ 2 • (z (k + 1) - z k)
      = (S : ℝ) ^ 2 • (W (k + 1 + 1) - (2 : ℝ) • W (k + 1) + W k) := by
    have h : (S : ℝ) • (z (k + 1) - z k)
        = (S : ℝ) • (W (k + 1 + 1) - (2 : ℝ) • W (k + 1) + W k) := by
      rw [smul_sub, Sz, Sz]; module
    rw [pow_two, mul_smul, mul_smul, h]
  have e1 : xiF Lg U S (m + 1) κ θ f (k + 1) e - xiF Lg U S (m + 1) κ θ f k e
        - (1 / (S : ℝ)) • (((S : ℝ) ^ 2) • (W (k + 1 + 1) - (2 : ℝ) • W (k + 1) + W k))
      = (S : ℝ) • (Eg Lg (Z (k + 1)) (z (k + 1)) - Eg Lg (Z k) (z k)) := by
    rw [xi_eq Lg U S (m + 1) κ θ f hC, xi_eq Lg U S (m + 1) κ θ f hC, ← dz, smul_smul]
    have c : (1 / (S : ℝ)) * (S : ℝ) ^ 2 = S := by field_simp
    rw [c]
    show (S : ℝ) • (z (k + 1) + Eg Lg (Z (k + 1)) (z (k + 1)))
      - (S : ℝ) • (z k + Eg Lg (Z k) (z k)) - (S : ℝ) • (z (k + 1) - z k) = _
    module
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hSr]
  have s1 := small_z Lg U S κ θ f hS hκ0 hκ1 hM hM1 hsm (k + 1) hi'
  have s0 := small_z Lg U S κ θ f hS hκ0 hκ1 hM hM1 hsm k (by omega)
  have h := (hC.est _ _ _ _ s1.1 s1.2 s0.1 s0.2).2
  have z1 : ‖z (k + 1)‖ ≤ (5 / 2) * M / S := zeta_le Lg U S κ θ f hS hκ0 hκ1 hM hsm _ hi'
  have z0 : ‖z k‖ ≤ (5 / 2) * M / S := zeta_le Lg U S κ θ f hS hκ0 hκ1 hM hsm _ (by omega)
  have Z1 : ‖Z (k + 1)‖ ≤ (5 / 4) * M := z_le Lg U S κ θ f hS hκ0 hκ1 hM hsm _ (by omega)
  have Z0 : ‖Z k‖ ≤ (5 / 4) * M := z_le Lg U S κ θ f hS hκ0 hκ1 hM hsm _ (by omega)
  have dZ : ‖Z (k + 1) - Z k‖ ≤ (5 / 2) * M / S := z0
  have ddz : ‖z (k + 1) - z k‖ ≤ (3 / 2) * M / S ^ 2 := by
    have w2 := w_two Lg U S κ θ f hS hκ0 hκ1 hM hsm m le_rfl (k + 1) hi hi'
    rw [Nat.add_sub_cancel] at w2
    change ‖(S : ℝ) ^ 2 • (W (k + 1 + 1) - (2 : ℝ) • W (k + 1) + W k)‖ ≤ 24 * κ * M at w2
    rw [← dz, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at w2
    have : κ * M ≤ 1 / 16 * M := mul_le_mul_of_nonneg_right hκ1 hM
    rw [le_div_iff₀ (by positivity)]
    linarith
  have C0 := hC.C_nonneg
  have t1 : C * (‖z (k + 1)‖ + ‖z k‖) * ‖Z (k + 1) - Z k‖
      ≤ C * (5 * M / S) * ((5 / 2) * M / S) := by
    have h5 : ‖z (k + 1)‖ + ‖z k‖ ≤ 5 * M / S := by
      have : (5 / 2) * M / S + (5 / 2) * M / S = 5 * M / S := by ring
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left h5 C0) dZ (norm_nonneg _) (by positivity)
  have t2 : C * (‖Z (k + 1)‖ + ‖Z k‖) * ‖z (k + 1) - z k‖
      ≤ C * ((5 / 2) * M) * ((3 / 2) * M / S ^ 2) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) C0) ddz (norm_nonneg _)
      (by positivity)
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add t1 t2)) hSr.le).trans ?_
  have e2 : (S : ℝ) * (C * (5 * M / S) * ((5 / 2) * M / S) + C * ((5 / 2) * M) * ((3 / 2) * M / S ^ 2))
      = C * M ^ 2 * ((25 / 2) / S + (15 / 4) / S) := by field_simp; ring
  rw [e2]
  have e3 : C * M ^ 2 * ((25 / 2) / (S : ℝ) + (15 / 4) / S) = C * M ^ 2 * (65 / 4) / S := by ring
  rw [e3]
  refine (div_le_div_iff_of_pos_right hSr).2 ?_
  nlinarith [mul_nonneg C0 (sq_nonneg M)]

end bounds

end shift

/-! ### the two groups -/

theorem chart_SU2 : ∃ C : ℝ, Chart lieSU2 C := by
  obtain ⟨C, C0, h⟩ := three_c_SU2
  refine ⟨C, C0, fun y => ex_neg y, ?_, ?_, h⟩
  · intro g h
    change ‖S3.val (g * h) - 1‖ ≤ ‖S3.val g - 1‖ + ‖S3.val h - 1‖
    have e : S3.val (g * h) - 1 = S3.val g * (S3.val h - 1) + (S3.val g - 1) := by
      rw [show S3.val (g * h) = S3.val g * S3.val h from rfl, mul_sub, mul_one]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, S3.norm_val, one_mul, add_comm]
  · intro y
    exact (su2_chord_le_dist _).trans (su2_dist_expo_le y)

theorem chart_U1 : Chart lieU1 0 := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · intro y
    change ℝ at y
    exact Circle.exp_neg y
  · intro g h
    show ‖((g * h : Circle) : ℂ) - 1‖ ≤ ‖(g : ℂ) - 1‖ + ‖(h : ℂ) - 1‖
    have e : ((g * h : Circle) : ℂ) - 1 = (g : ℂ) * ((h : ℂ) - 1) + ((g : ℂ) - 1) := by
      rw [Circle.coe_mul]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Circle.norm_coe, one_mul, add_comm]
  · intro y
    exact (u1_chord_le_dist _).trans (u1_dist_expo_le y)
  · intro z ζ z' ζ' h1 h2 h3 h4
    rw [(three_abc_U1 z ζ h1 h2).2, (three_abc_U1 z' ζ' h3 h4).2]
    simp only [norm_zero, sub_zero, zero_mul, add_zero, le_refl, and_self]

end UVLean.Eb
