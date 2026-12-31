/- Job Eb5: 5c. -/
import LongTable.Eb5f

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 UVLean.Chain MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G} {d : G → ℝ} {D0 : ℕ}

open Step

set_option maxHeartbeats 1600000 in
-- the elaborator's time limit only; the kernel is unaffected
theorem s5c (hK : KernelFacts D) (hH : HeatFacts D d D0)
    (hdist : ∀ g, Lg.dist1 g < 1 / 4 → d g = ‖Lg.Log g‖) (hde : ∀ y, d (Lg.expo y) ≤ ‖y‖)
    (h3b : ∃ C : ℝ, 0 ≤ C ∧ ∀ α y : Lg.𝔤, ‖α‖ ≤ 1 / 100 → ‖y‖ ≤ 1 / 100 →
      ‖Dg Lg α y‖ ≤ C * ‖α‖ * ‖y‖)
    (h3a : ∃ C : ℝ, 0 ≤ C ∧ ∀ α y : Lg.𝔤, ‖α‖ ≤ 1 / 100 → ‖y‖ ≤ 1 / 100 →
      ‖Dg Lg α y + Dg Lg (-α) y‖ ≤ C * ‖α‖ ^ 2)
    (hchart : ∃ C : ℝ, Chart Lg C) : S5c D Lg := by
  obtain ⟨C3, hC3, h3⟩ := h3b
  obtain ⟨Ce, hCe, he'⟩ := h3a
  obtain ⟨Cr, hCr, hrat⟩ := step_ratio hH hchart hdist hde hC3 h3
  obtain ⟨Cc, hC⟩ := hchart
  have hCc := hC.C_nonneg
  have hρ := Lg.ρ_pos
  set C : ℝ := 3 * Cr + 2 + (3 / 2) * Ce + 17 * Cc with hCd
  have hC0 : 0 < C := by positivity
  refine ⟨C, Lg.ρ / 4, hC0, by positivity, ?_⟩
  intro K p0 hp c hc hc1
  obtain ⟨a0, ha0, hnum⟩ := num_exists (Lg := Lg) Cc hCc K p0 hp c hc hc1
  refine ⟨a0, ha0, ?_⟩
  intro a ha haa L _ hL s hsc hAt p hSF e he Λ hΛ hΛτ u hGood
  obtain ⟨k, N⟩ := hnum a ha haa L s hsc hAt
  set τ := s.τ with hτd
  set δ := s.δ with hδd
  set M : ℝ := p0 a * Real.sqrt τ with hMd
  have hτ : 0 < τ := N.hτ
  have hp1 : 1 ≤ p0 a := N.hp1
  have hS0 : 0 < s.S := by unfold Step.S; omega
  set n : ℕ := s.S with hnd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hS0
  have hδ : 0 < δ := by rw [hδd]; unfold Step.δ; exact div_pos hτ (by positivity)
  have hτn : τ = n * δ := by
    have : δ = τ / (n : ℝ) := rfl
    rw [this]; field_simp
  have hδτ : δ ≤ τ := by
    rw [hτn]; exact le_mul_of_one_le_left hδ.le (by exact_mod_cast hS0)
  have hsτ0 : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hsδ0 : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hM0 : 0 < M := by rw [hMd]; exact mul_pos (lt_of_lt_of_le one_pos hp1) hsτ0
  have hM1 : M ≤ 1 / 300 := N.hM1
  have hM2 : 8 * Cc * M ≤ 1 := N.hM2
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  set r : ℝ := Λ * Real.sqrt δ with hr
  set R : ℝ := Λ * Real.sqrt τ with hR
  have hr0 : 0 < r := mul_pos hΛ0 hsδ0
  have hR0 : 0 < R := mul_pos hΛ0 hsτ0
  have hrR : r ≤ R := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδτ) hΛ0.le
  have hR1 : R ≤ 1 / 100 := hΛτ
  have hr1 : r ≤ 1 / 100 := hrR.trans hR1
  have hsm := small_of_SF s hSF e he
  have hxi : ∀ i, i + 1 ≤ n → ‖s.ξ Lg i e‖ ≤ 3 * M :=
    fun i hi => xi_le hC s N.hκ0 N.hκ1 hM0.le hM1 hM2 e hsm i hi
  obtain ⟨hg, hy, hMf, hMb⟩ := hGood
  -- names along the link
  set α : ℕ → Lg.𝔤 := fun i => s.α Lg u i e with hα
  set y : ℕ → Lg.𝔤 := fun i => yF Lg u i e with hyd
  set ξ : ℕ → Lg.𝔤 := fun i => s.ξ Lg i e with hξ
  set g : ℕ → G := fun i => uext u (i + 1) e * (uext u i e)⁻¹ with hgd
  have hgα : ∀ i, α i = Lg.Log (g i) := fun i => rfl
  have hyu : ∀ i, y i = Lg.Log (uext u i e) := fun i => rfl
  have hαr : ∀ i < n, ‖α i‖ ≤ r := fun i hi => (hg i hi).2
  have hyR : ∀ i ≤ n, ‖y i‖ ≤ R := fun i hi => (hy i hi).2
  set b : ℕ → Lg.𝔤 := fun i => (1 / (n : ℝ)) • ξ i with hb
  have hbn : ∀ i < n, ‖b i‖ ≤ 3 * M / n := by
    intro i hi
    rw [hb]; simp only []
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    have := mul_le_mul_of_nonneg_left (hxi i hi) (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    exact this.trans (le_of_eq (by ring))
  have hbδ : ∀ i < n, ‖b i‖ ≤ Real.sqrt δ := by
    intro i hi
    refine (hbn i hi).trans ?_
    rw [div_le_iff₀ hn0]
    have h9 : 9 * p0 a ^ 2 ≤ (n : ℝ) := N.hS
    have h1 : (3 * M) ^ 2 ≤ (Real.sqrt δ * n) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt hδ.le]
      have : 9 * p0 a ^ 2 * τ ≤ n * τ := mul_le_mul_of_nonneg_right h9 hτ.le
      have e2 : δ * (n : ℝ) ^ 2 = n * τ := by rw [hτn]; ring
      rw [e2]; linarith
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  have hb1 : ∀ i < n, ‖b i‖ ≤ 1 / 100 := by
    intro i hi
    refine (hbn i hi).trans ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hS0
    exact (div_le_self (by positivity) hn1).trans (by linarith)
  -- the ratios of heat kernels
  have hratio : ∀ i < n,
      |Real.log (D.p δ (Lg.expo (b i) * g i)) - Real.log (D.p δ (g i))
        + (2 * ⟪α i, b i⟫ + ‖b i‖ ^ 2) / (2 * δ)| ≤ Cr * Λ ^ 2 * (3 * M / n) := by
    intro i hi
    have h := hrat δ Λ (g i) (b i) hδ (le_trans hδτ N.hτ4) hΛ hr1 (hbδ i hi) (hb1 i hi)
      (hg i hi).1 (hαr i hi)
    exact h.trans (mul_le_mul_of_nonneg_left (hbn i hi) (by positivity))
  set E : ℕ → ℝ := fun i => Real.log (D.p δ (Lg.expo (b i) * g i)) - Real.log (D.p δ (g i))
        + (2 * ⟪α i, b i⟫ + ‖b i‖ ^ 2) / (2 * δ) with hE
  have hEsum : |∑ i ∈ range n, E i| ≤ 3 * Cr * Λ ^ 2 * M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i hi => hratio i (mem_range.1 hi)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  -- the value of `log 𝒜`
  have hApos : 0 < s.A D Lg u e := A_pos hK s hτ u e
  have hlogA : Real.log (s.A D Lg u e)
      = ∑ i ∈ range n, E i - 1 / τ * ∑ i ∈ range n, ⟪α i, ξ i⟫
        - LamE Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.τ u e := by
    have hn : s.j + 1 = n := rfl
    have hAeq : s.A D Lg u e
        = (∏ i ∈ range n, D.p δ (Lg.expo (b i) * g i) / D.p δ (g i))
          * Real.exp (1 / (2 * τ) * (1 / (n : ℝ) * ∑ i ∈ range n, ‖ξ i‖ ^ 2)
            - LamE Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.τ u e) := rfl
    rw [hAeq, Real.log_mul (prod_ne_zero_iff.2 fun i _ => (div_pos (hK.pos _ hδ _)
      (hK.pos _ hδ _)).ne') (Real.exp_pos _).ne', Real.log_exp,
      Real.log_prod fun i _ => (div_pos (hK.pos _ hδ _) (hK.pos _ hδ _)).ne']
    have term : ∀ i ∈ range n, Real.log (D.p δ (Lg.expo (b i) * g i) / D.p δ (g i))
        = E i - 1 / τ * ⟪α i, ξ i⟫ - 1 / (2 * τ) * (1 / (n : ℝ) * ‖ξ i‖ ^ 2) := by
      intro i _
      rw [Real.log_div (hK.pos _ hδ _).ne' (hK.pos _ hδ _).ne', hE]
      simp only []
      have e1 : ⟪α i, b i⟫ = 1 / (n : ℝ) * ⟪α i, ξ i⟫ := by rw [hb]; exact real_inner_smul_right _ _ _
      have e2 : ‖b i‖ ^ 2 = (1 / (n : ℝ)) ^ 2 * ‖ξ i‖ ^ 2 := by
        rw [hb]; simp only []
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [e1, e2, hτn]
      field_simp
      ring
    rw [sum_congr rfl term, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    ring
  -- the walk
  have hu : ∀ i ≤ n, Lg.expo (y i) = uext u i e :=
    fun i hi => Lg.expo_Log _ (hy i hi).1
  have hstep : ∀ i < n, g i * uext u i e = uext u (i + 1) e := by
    intro i _; rw [hgd]; simp only []; rw [inv_mul_cancel_right]
  have hfwd : ∀ i < n, α i = y (i + 1) - y i - Dg Lg (α i) (y i) := by
    intro i hi
    have hex : Lg.expo (α i) * Lg.expo (y i) = uext u (i + 1) e := by
      rw [hu i hi.le, hgα, Lg.expo_Log _ (hg i hi).1, hstep i hi]
    have : Dg Lg (α i) (y i) = y (i + 1) - α i - y i := by
      unfold Dg; rw [hex]; rfl
    rw [this]; abel
  have hbwd : ∀ i < n, α i = y (i + 1) - y i + Dg Lg (-α i) (y (i + 1)) := by
    intro i hi
    have hex : Lg.expo (-α i) * Lg.expo (y (i + 1)) = uext u i e := by
      rw [hC.expo_neg, hu (i + 1) hi, hgα, Lg.expo_Log _ (hg i hi).1]
      exact inv_mul_eq_of_eq_mul (hstep i hi).symm
    have : Dg Lg (-α i) (y (i + 1)) = y i - (-α i) - y (i + 1) := by
      unfold Dg; rw [hex]; rfl
    rw [this]; abel
  -- odd and even parts
  set Ev : Lg.𝔤 → Lg.𝔤 → Lg.𝔤 := fun a z => (1 / 2 : ℝ) • (Dg Lg a z + Dg Lg (-a) z) with hEv
  have split1 : ∀ a z, Dg Lg a z = Step.Dodd Lg a z + Ev a z := by
    intro a z; rw [hEv]; unfold Step.Dodd; simp only []; module
  have split2 : ∀ a z, Dg Lg (-a) z = Step.Dodd Lg (-a) z + Ev a z := by
    intro a z; rw [hEv]; unfold Step.Dodd; rw [neg_neg]; simp only []; module
  have hEvle : ∀ i < n, ∀ z : Lg.𝔤, ‖z‖ ≤ 1 / 100 → ‖Ev (α i) z‖ ≤ Ce / 2 * r ^ 2 := by
    intro i hi z hz
    rw [hEv]; simp only []
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := he' (α i) z ((hαr i hi).trans hr1) hz
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hαr i hi) 2
    nlinarith
  have half : n / 2 = k + 1 := by
    have hj : s.j = k + 1 + k := N.hj
    rw [hnd]; unfold Step.S; omega
  have hnk : n / 2 ≤ n := Nat.div_le_self _ _
  have hMfv : s.Mf Lg Λ u e = 1 / τ * ∑ i ∈ range (n / 2), ⟪Step.Dodd Lg (α i) (y i), ξ i⟫ := by
    unfold Step.Mf
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hin : i < n := lt_of_lt_of_le (mem_range.1 hi) hnk
    rw [if_pos ⟨hαr i hin, hyR i hin.le⟩]
  have hMbv : s.Mb Lg Λ u e
      = 1 / τ * ∑ i ∈ Ico (n / 2) n, ⟪Step.Dodd Lg (-α i) (y (i + 1)), ξ i⟫ := by
    unfold Step.Mb
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hin : i < n := (mem_Ico.1 hi).2
    rw [if_pos ⟨hαr i hin, hyR (i + 1) hin⟩]
  set W : ℕ → ℝ := fun i => if i < n / 2 then ⟪Ev (α i) (y i), ξ i⟫
    else -⟪Ev (α i) (y (i + 1)), ξ i⟫ with hW
  have hWsum : |∑ i ∈ range n, W i| ≤ n * (Ce / 2 * r ^ 2 * (3 * M)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ range n, |W i| ≤ Ce / 2 * r ^ 2 * (3 * M) := by
      intro i hi
      have hin := mem_range.1 hi
      have one : ∀ z : Lg.𝔤, ‖z‖ ≤ 1 / 100 → |⟪Ev (α i) z, ξ i⟫| ≤ Ce / 2 * r ^ 2 * (3 * M) :=
        fun z hz => (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hEvle i hin z hz) (hxi i hin) (norm_nonneg _) (by positivity))
      rw [hW]; simp only []
      split
      · exact one _ ((hyR i hin.le).trans hR1)
      · rw [abs_neg]; exact one _ ((hyR (i + 1) hin).trans hR1)
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have hαξ : ∑ i ∈ range n, ⟪α i, ξ i⟫
      = ∑ i ∈ range n, ⟪y (i + 1) - y i, ξ i⟫
        - τ * s.Mf Lg Λ u e + τ * s.Mb Lg Λ u e - ∑ i ∈ range n, W i := by
    have t1 : τ * s.Mf Lg Λ u e = ∑ i ∈ range (n / 2), ⟪Step.Dodd Lg (α i) (y i), ξ i⟫ := by
      rw [hMfv]; field_simp
    have t2 : τ * s.Mb Lg Λ u e
        = ∑ i ∈ Ico (n / 2) n, ⟪Step.Dodd Lg (-α i) (y (i + 1)), ξ i⟫ := by
      rw [hMbv]; field_simp
    rw [t1, t2, ← sum_range_add_sum_Ico (fun i => ⟪α i, ξ i⟫) hnk,
      ← sum_range_add_sum_Ico (fun i => ⟪y (i + 1) - y i, ξ i⟫) hnk,
      ← sum_range_add_sum_Ico W hnk]
    have f1 : ∑ i ∈ range (n / 2), ⟪α i, ξ i⟫
        = ∑ i ∈ range (n / 2), ⟪y (i + 1) - y i, ξ i⟫
          - ∑ i ∈ range (n / 2), ⟪Step.Dodd Lg (α i) (y i), ξ i⟫
          - ∑ i ∈ range (n / 2), W i := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi2 := mem_range.1 hi
      have hin : i < n := lt_of_lt_of_le hi2 hnk
      have hWi : W i = ⟪Ev (α i) (y i), ξ i⟫ := by rw [hW]; simp only [if_pos hi2]
      rw [hWi]
      conv_lhs => rw [hfwd i hin]
      rw [split1 (α i) (y i), inner_sub_left, inner_add_left]; ring
    have f2 : ∑ i ∈ Ico (n / 2) n, ⟪α i, ξ i⟫
        = ∑ i ∈ Ico (n / 2) n, ⟪y (i + 1) - y i, ξ i⟫
          + ∑ i ∈ Ico (n / 2) n, ⟪Step.Dodd Lg (-α i) (y (i + 1)), ξ i⟫
          - ∑ i ∈ Ico (n / 2) n, W i := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hin⟩ := mem_Ico.1 hi
      have hWi : W i = -⟪Ev (α i) (y (i + 1)), ξ i⟫ := by
        rw [hW]; simp only [if_neg (not_lt.2 hi1)]
      rw [hWi]
      conv_lhs => rw [hbwd i hin]
      rw [split2 (α i) (y (i + 1)), inner_add_left, inner_add_left]; ring
    rw [f1, f2]; ring
  -- summation by parts and `Λ_e`
  have hy0 : y 0 = 0 := by rw [hyu]; exact Lg.Log_one
  have hyn : y n = 0 := by
    have : uext u n = 1 := by
      have hn : n = s.j + 1 := rfl
      rw [hn]; simp [uext]
    rw [hyu, this]; exact Lg.Log_one
  set w : ℕ → Lg.𝔤 := fun i =>
    wU Lg s.U n (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i e with hw
  have hAbel : ∑ i ∈ range n, ⟪y (i + 1) - y i, ξ i⟫ = -∑ i ∈ Ioo 0 n, ⟪ξ i - ξ (i - 1), y i⟫ := by
    have hn : n = s.j + 1 := rfl
    have := abel y ξ s.j hy0 (hn ▸ hyn)
    exact this
  have hLam : LamE Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.τ u e
      = 1 / τ * ∑ i ∈ Ioo 0 n,
          ⟪(1 / (n : ℝ)) • (((n : ℝ) ^ 2) • (w (i + 1) - (2 : ℝ) • w i + w (i - 1))), y i⟫ := by
    have h0 : LamE Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.τ u e
        = 1 / (τ * n) * ∑ i ∈ Ioo 0 n,
          ⟪((n : ℝ) ^ 2) • (w (i + 1) - (2 : ℝ) • w i + w (i - 1)), y i⟫ := rfl
    rw [h0, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left _ (y i) (1 / (n : ℝ))]
    ring
  have hrest : |∑ i ∈ Ioo 0 n, ⟪ξ i - ξ (i - 1), y i⟫
      - ∑ i ∈ Ioo 0 n,
          ⟪(1 / (n : ℝ)) • (((n : ℝ) ^ 2) • (w (i + 1) - (2 : ℝ) • w i + w (i - 1))), y i⟫|
      ≤ 17 * Cc * M ^ 2 * R := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Ioo 0 n, |⟪ξ i - ξ (i - 1), y i⟫
        - ⟪(1 / (n : ℝ)) • (((n : ℝ) ^ 2) • (w (i + 1) - (2 : ℝ) • w i + w (i - 1))), y i⟫|
        ≤ 17 * Cc * M ^ 2 / n * R := by
      intro i hi
      obtain ⟨hi0, hin⟩ := mem_Ioo.1 hi
      rw [← inner_sub_left]
      refine (abs_real_inner_le_norm _ _).trans
        (mul_le_mul ?_ (hyR i hin.le) (norm_nonneg _) (by positivity))
      exact shift_two Lg s.U n (s.κ Lg) (s.θ Lg) (s.F Lg) hC hS0 N.hκ0 N.hκ1 hM0.le hM1 hsm i hi0 hin
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard : ((Ioo 0 n).card : ℝ) ≤ n := by exact_mod_cast (show (Ioo 0 n).card ≤ n by simp)
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
    field_simp
  -- assemble
  refine ⟨hApos, ?_⟩
  set X := ∑ i ∈ Ioo 0 n, ⟪ξ i - ξ (i - 1), y i⟫ with hX
  set Y := ∑ i ∈ Ioo 0 n,
    ⟪(1 / (n : ℝ)) • (((n : ℝ) ^ 2) • (w (i + 1) - (2 : ℝ) • w i + w (i - 1))), y i⟫ with hY
  have hfinal : Real.log (s.A D Lg u e)
      = ∑ i ∈ range n, E i + 1 / τ * (X - Y) + s.Mf Lg Λ u e - s.Mb Lg Λ u e
        + 1 / τ * ∑ i ∈ range n, W i := by
    rw [hlogA, hαξ, hAbel, hLam]
    field_simp
    ring
  rw [hfinal]
  have hr2 : r ^ 2 = Λ ^ 2 * δ := by rw [hr, mul_pow, Real.sq_sqrt hδ.le]
  have a1 : |1 / τ * (X - Y)| ≤ 17 * Cc * Λ * p0 a ^ 2 * Real.sqrt τ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / τ)]
    refine (mul_le_mul_of_nonneg_left hrest (by positivity)).trans (le_of_eq ?_)
    rw [hMd, hR, mul_pow, Real.sq_sqrt hτ.le]
    field_simp
  have a2 : |1 / τ * ∑ i ∈ range n, W i| ≤ (3 / 2) * Ce * Λ ^ 2 * M := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / τ)]
    refine (mul_le_mul_of_nonneg_left hWsum (by positivity)).trans (le_of_eq ?_)
    rw [hr2, hτn]
    field_simp
  have m1 : |s.Mf Lg Λ u e| ≤ Λ ^ 3 * M := hMf
  have m2 : |s.Mb Lg Λ u e| ≤ Λ ^ 3 * M := hMb
  have tri : |∑ i ∈ range n, E i + 1 / τ * (X - Y) + s.Mf Lg Λ u e - s.Mb Lg Λ u e
        + 1 / τ * ∑ i ∈ range n, W i|
      ≤ 3 * Cr * Λ ^ 2 * M + 17 * Cc * Λ * p0 a ^ 2 * Real.sqrt τ + Λ ^ 3 * M + Λ ^ 3 * M
        + (3 / 2) * Ce * Λ ^ 2 * M := by
    refine (abs_add_le _ _).trans (add_le_add ?_ a2)
    refine (abs_sub _ _).trans (add_le_add ?_ m2)
    refine (abs_add_le _ _).trans (add_le_add ?_ m1)
    exact (abs_add_le _ _).trans (add_le_add hEsum a1)
  refine tri.trans ?_
  have l23 : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ (by norm_num)
  have l13 : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ (by norm_num)
  have pp : p0 a ≤ p0 a ^ 2 := le_self_pow₀ hp1 (by norm_num)
  set Z := Λ ^ 3 * p0 a ^ 2 * Real.sqrt τ with hZ
  have z0 : Λ ^ 2 * M ≤ Z := by
    rw [hZ, hMd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul l23 pp (by linarith) (by positivity)) hsτ0.le
  have z1 : Λ ^ 3 * M ≤ Z := by
    rw [hZ, hMd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pp (by positivity)) hsτ0.le
  have z2 : Λ * p0 a ^ 2 * Real.sqrt τ ≤ Z := by
    rw [hZ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l13 (sq_nonneg _)) hsτ0.le
  have e : C * Λ ^ 3 * p0 a ^ 2 * Real.sqrt τ = C * Z := by rw [hZ]; ring
  rw [e, hCd]
  have q1 := mul_le_mul_of_nonneg_left z0 (show 0 ≤ 3 * Cr by positivity)
  have q2 := mul_le_mul_of_nonneg_left z2 (show 0 ≤ 17 * Cc by positivity)
  have q3 := mul_le_mul_of_nonneg_left z0 (show 0 ≤ (3 / 2) * Ce by positivity)
  nlinarith

end

end UVLean.Eb
