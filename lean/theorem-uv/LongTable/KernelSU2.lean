/- `KernelFacts SU2` except positivity (`pos`), by an elementary route. -/
import LongTable.SU2Bounds

open MeasureTheory TopologicalSpace Set Filter Topology Polynomial.Chebyshev

namespace UVLean
namespace SU2k

/-- Coefficient of `χ_{n+1}` in the heat kernel. -/
noncomputable def acoef (t : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) * Real.exp (-t * (((n : ℝ) + 1) ^ 2 - 1) / 8)

/-- Majorant. -/
noncomputable def umaj (t : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2 * Real.exp (-t * (((n : ℝ) + 1) ^ 2 - 1) / 8)

theorem SU2_p_eq (t : ℝ) (g : S3) : SU2.p t g = ∑' n : ℕ, acoef t n * chi n g := rfl

theorem acoef_pos (t : ℝ) (n : ℕ) : 0 < acoef t n := by unfold acoef; positivity

theorem umaj_pos (t : ℝ) (n : ℕ) : 0 < umaj t n := by unfold umaj; positivity

theorem summable_umaj {t : ℝ} (ht : 0 < t) : Summable (umaj t) := by
  have hc : 0 < t / 8 := by positivity
  have h1 := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 2 hc)
  refine Summable.of_nonneg_of_le (fun n => (umaj_pos t n).le) (fun n => ?_) (h1.mul_left (Real.exp (t / 8)))
  unfold umaj
  push_cast
  have hm : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have : Real.exp (-t * (((n : ℝ) + 1) ^ 2 - 1) / 8) ≤ Real.exp (t / 8) * Real.exp (-(t / 8) * ((n : ℝ) + 1)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (n + 1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  calc ((n : ℝ) + 1) ^ 2 * Real.exp (-t * (((n : ℝ) + 1) ^ 2 - 1) / 8)
      ≤ ((n : ℝ) + 1) ^ 2 * (Real.exp (t / 8) * Real.exp (-(t / 8) * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = Real.exp (t / 8) * (((n : ℝ) + 1) ^ 2 * Real.exp (-(t / 8) * ((n : ℝ) + 1))) := by ring

theorem umaj_mono {t t' : ℝ} (h : t ≤ t') (n : ℕ) : umaj t' n ≤ umaj t n := by
  unfold umaj
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  have : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    nlinarith
  nlinarith

theorem abs_term_le (t : ℝ) (n : ℕ) (g : S3) : |acoef t n * chi n g| ≤ umaj t n := by
  rw [abs_mul, abs_of_pos (acoef_pos t n)]
  unfold acoef umaj
  calc ((n : ℝ) + 1) * Real.exp (-t * (((n : ℝ) + 1) ^ 2 - 1) / 8) * |chi n g|
      ≤ ((n : ℝ) + 1) * Real.exp (-t * (((n : ℝ) + 1) ^ 2 - 1) / 8) * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (abs_chi_le n g) (by positivity)
    _ = _ := by ring

theorem cont_term (t : ℝ) (n : ℕ) : Continuous (fun g : S3 => acoef t n * chi n g) :=
  continuous_const.mul (cont_chi n)

theorem cont_pt {t : ℝ} (ht : 0 < t) : Continuous (SU2.p t) := by
  have : Continuous (fun g : S3 => ∑' n : ℕ, acoef t n * chi n g) :=
    continuous_tsum (fun n => cont_term t n) (summable_umaj ht) (fun n g => by
      rw [Real.norm_eq_abs]; exact abs_term_le t n g)
  exact this

theorem cont_p : ContinuousOn (fun q : ℝ × S3 => SU2.p q.1 q.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨t, z⟩ ⟨ht, -⟩
  have ht' : (0 : ℝ) < t := ht
  have ht0 : (0 : ℝ) < t / 2 := by positivity
  have hS : ContinuousOn (fun q : ℝ × S3 => ∑' n : ℕ, acoef q.1 n * chi n q.2) (Ici (t / 2) ×ˢ univ) := by
    refine continuousOn_tsum (u := umaj (t / 2)) (fun n => ?_) (summable_umaj ht0) ?_
    · have : Continuous (fun q : ℝ × S3 => acoef q.1 n * chi n q.2) := by
        unfold acoef
        exact ((continuous_const.add continuous_const).mul
          (Real.continuous_exp.comp ((continuous_neg.comp continuous_fst).mul continuous_const |>.div_const 8))).mul
          ((cont_chi n).comp continuous_snd)
      exact this.continuousOn
    · rintro n ⟨t', z'⟩ ⟨h1, -⟩
      have h1' : t / 2 ≤ t' := h1
      exact (abs_term_le t' n z').trans (umaj_mono h1' n)
  have hnhds : Ici (t / 2) ×ˢ (univ : Set S3) ∈ 𝓝 (t, z) :=
    prod_mem_nhds (Ici_mem_nhds (by linarith)) univ_mem
  exact (hS.continuousAt hnhds).continuousWithinAt

theorem symm (t : ℝ) (g : S3) : SU2.p t g⁻¹ = SU2.p t g := by
  rw [SU2_p_eq, SU2_p_eq]
  refine tsum_congr fun n => ?_
  unfold chi; rw [re_inv]

theorem conj (t : ℝ) (g h : S3) : SU2.p t (h * g * h⁻¹) = SU2.p t g := by
  rw [SU2_p_eq, SU2_p_eq]
  refine tsum_congr fun n => ?_
  unfold chi; rw [re_conj_self]

theorem int_tsum {F : ℕ → S3 → ℝ} (hc : ∀ i, Continuous (F i)) {u : ℕ → ℝ} (hu : Summable u)
    (hb : ∀ i z, |F i z| ≤ u i) :
    ∫ z, ∑' i, F i z ∂(haarP S3) = ∑' i, ∫ z, F i z ∂(haarP S3) := by
  have hint : ∀ i, Integrable (F i) (haarP S3) := fun i =>
    (hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Eq.symm (integral_tsum_of_summable_integral_norm hint ?_)
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun z => norm_nonneg _) (fun i => ?_) hu
  calc ∫ z, ‖F i z‖ ∂(haarP S3) ≤ ∫ z, u i ∂(haarP S3) :=
        integral_mono (hint i).norm (integrable_const _) (fun z => by rw [Real.norm_eq_abs]; exact hb i z)
    _ = u i := by simp

theorem mass {t : ℝ} (ht : 0 < t) : ∫ g, SU2.p t g ∂(haarP S3) = 1 := by
  simp_rw [SU2_p_eq]
  rw [int_tsum (fun n => cont_term t n) (summable_umaj ht) (fun n g => abs_term_le t n g)]
  have : ∀ n : ℕ, ∫ g, acoef t n * chi n g ∂(haarP S3) = if n = 0 then 1 else 0 := by
    intro n
    rw [integral_const_mul]
    by_cases hn : n = 0
    · subst hn; simp [I_zero, acoef]
    · simp [hn, I_pos n (by omega)]
  simp_rw [this]
  simp


theorem summable_acoef_mul {s t : ℝ} (hs : 0 < s) :
    Summable (fun m : ℕ => acoef s m * (((m : ℝ) + 1) * ∑' n, umaj t n)) := by
  have e : ∀ m : ℕ, acoef s m * (((m : ℝ) + 1) * ∑' n, umaj t n) = umaj s m * ∑' n, umaj t n := fun m => by
    unfold acoef umaj; ring
  simp_rw [e]
  exact (summable_umaj hs).mul_right _

theorem step_conv {t : ℝ} (ht : 0 < t) (m : ℕ) (g : S3) :
    ∫ h, chi m h * SU2.p t (h⁻¹ * g) ∂(haarP S3) = acoef t m * (chi m g / ((m : ℝ) + 1)) := by
  have e : ∀ h : S3, chi m h * SU2.p t (h⁻¹ * g) = ∑' n : ℕ, chi m h * (acoef t n * chi n (h⁻¹ * g)) := by
    intro h; rw [SU2_p_eq, tsum_mul_left]
  simp_rw [e]
  have hc : ∀ n : ℕ, Continuous (fun h : S3 => chi m h * (acoef t n * chi n (h⁻¹ * g))) := fun n =>
    (cont_chi m).mul (continuous_const.mul ((cont_chi n).comp (continuous_inv.mul continuous_const)))
  rw [int_tsum hc (u := fun n => ((m : ℝ) + 1) * umaj t n) ((summable_umaj ht).mul_left _) (fun n h => by
    rw [abs_mul]
    exact mul_le_mul (abs_chi_le m h) (abs_term_le t n _) (abs_nonneg _) (by positivity))]
  have : ∀ n : ℕ, ∫ h, chi m h * (acoef t n * chi n (h⁻¹ * g)) ∂(haarP S3) =
      acoef t n * (if m = n then chi n g / ((n : ℝ) + 1) else 0) := by
    intro n
    rw [← conv m n g, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only []; ring
  simp_rw [this]
  rw [tsum_eq_single m]
  · simp
  · intro n hn; simp [Ne.symm hn]

theorem semigroup {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (g : S3) :
    ∫ h, SU2.p s h * SU2.p t (h⁻¹ * g) ∂(haarP S3) = SU2.p (s + t) g := by
  have e : ∀ h : S3, SU2.p s h * SU2.p t (h⁻¹ * g) =
      ∑' m : ℕ, acoef s m * (chi m h * SU2.p t (h⁻¹ * g)) := by
    intro h; rw [SU2_p_eq s h, ← tsum_mul_right]
    refine tsum_congr fun m => ?_; ring
  simp_rw [e]
  -- a bound for `p t`
  have hB : ∀ x : S3, |SU2.p t x| ≤ ∑' n, umaj t n := by
    intro x
    rw [SU2_p_eq]
    have := tsum_of_norm_bounded (summable_umaj ht).hasSum (f := fun n => acoef t n * chi n x)
      (fun n => by rw [Real.norm_eq_abs]; exact abs_term_le t n x)
    exact this
  have hc : ∀ m : ℕ, Continuous (fun h : S3 => acoef s m * (chi m h * SU2.p t (h⁻¹ * g))) := fun m =>
    continuous_const.mul ((cont_chi m).mul ((cont_pt ht).comp (continuous_inv.mul continuous_const)))
  rw [int_tsum hc (u := fun m => acoef s m * (((m : ℝ) + 1) * ∑' n, umaj t n))
    ((summable_acoef_mul hs)) (fun m h => by
      rw [abs_mul, abs_of_pos (acoef_pos s m), abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_chi_le m h) (hB _) (abs_nonneg _) (by positivity))
        (acoef_pos s m).le)]
  have : ∀ m : ℕ, ∫ h, acoef s m * (chi m h * SU2.p t (h⁻¹ * g)) ∂(haarP S3) =
      acoef (s + t) m * chi m g := by
    intro m
    rw [integral_const_mul, step_conv ht]
    unfold acoef
    have : Real.exp (-(s + t) * (((m : ℝ) + 1) ^ 2 - 1) / 8) =
        Real.exp (-s * (((m : ℝ) + 1) ^ 2 - 1) / 8) * Real.exp (-t * (((m : ℝ) + 1) ^ 2 - 1) / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  simp_rw [this]
  rw [SU2_p_eq]


/-- Everything in `KernelFacts SU2` except positivity. -/
theorem kernelFacts_SU2_of_pos (hpos : ∀ t : ℝ, 0 < t → ∀ g : S3, 0 < SU2.p t g) : KernelFacts SU2 where
  cont := cont_p
  symm := symm
  conj := conj
  pos := hpos
  mass := fun _ ht => mass ht
  semigroup := fun _ _ hs ht g => semigroup hs ht g

end SU2k
end UVLean

#print axioms UVLean.SU2k.kernelFacts_SU2_of_pos
